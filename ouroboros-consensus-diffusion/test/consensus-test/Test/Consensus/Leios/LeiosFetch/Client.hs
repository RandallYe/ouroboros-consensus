{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}

-- | Tests of the node's pipelined LeiosFetch client, against a scripted server,
-- in simulated time.
module Test.Consensus.Leios.LeiosFetch.Client (tests) where

import Control.Concurrent.Class.MonadSTM.Strict
import Control.Monad (when)
import Control.Monad.Class.MonadAsync (withAsync)
import Control.Monad.Class.MonadTime.SI (DiffTime, Time (..), getMonotonicTime)
import Control.Monad.Class.MonadTimer.SI (threadDelay)
import Control.Monad.IOSim (IOSim, runSimOrThrow)
import Control.Tracer (mkTracer)
import qualified Data.Vector.Strict as V
import Network.TypedProtocol.Codec (AnyMessage (..), PeerRole (..))
import Network.TypedProtocol.Core (IsPipelined (..), ReflRelativeAgency (..))
import Network.TypedProtocol.Peer (Peer (..))
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Client
  ( SomeLeiosFetchJob (..)
  , leiosFetchClientPeerPipelined
  , toLeiosFetchClientPeerPipelined
  )
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Type
  ( LeiosFetch (..)
  , Message (..)
  , codecLeiosFetchId
  )
import Ouroboros.Network.Channel (createConnectedBufferedChannels)
import Ouroboros.Network.Driver.Simple
  ( Role (..)
  , TraceSendRecv (..)
  , runConnectedPeersPipelined
  )
import Ouroboros.Network.Util.ShowProxy (ShowProxy (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase, (@?=))

tests :: TestTree
tests =
  testGroup
    "pipelined client"
    [ testCase "the client sends a request as soon as it has one, even while a reply is outstanding" $
        sentRequests (runSimOrThrow (runClient 10 (\i -> if i == 1 then 10 else 0) sendSecondLater))
          @?= [(Time 0, 1), (Time 1, 2)]
    , testCase "the client keeps at most its depth of requests outstanding" $
        sentRequests (runSimOrThrow (runClient 2 (const 10) sendThree))
          @?= [(Time 0, 1), (Time 0, 2), (Time 10, 3)]
    , testCase
        "the client, once told to stop, ignores the replies still outstanding, then sends MsgDone"
        $ let run = runSimOrThrow (runClient 10 (const 10) stopWhileTwoOutstanding)
           in (sentRequests run, handled run, sentDone run)
                @?= ([(Time 0, 1), (Time 0, 2)], [], [Time 20])
    , testGroup
        "Repro F3 stop priority"
        [ test_stopAtFullDepth
        , test_stopAfterDequeue
        ]
    ]
 where
  sendSecondLater queue stop = do
    atomically $ writeTVar queue [1]
    threadDelay 1
    atomically $ modifyTVar queue (<> [2])
    threadDelay 29
    atomically $ writeTVar stop True
  sendThree queue stop = do
    atomically $ writeTVar queue [1, 2, 3]
    threadDelay 100
    atomically $ writeTVar stop True
  stopWhileTwoOutstanding queue stop = do
    atomically $ writeTVar queue [1, 2]
    threadDelay 5
    atomically $ writeTVar stop True

-- | F3: stopping at full depth drains both replies without handling either or
-- sending the third request.
test_stopAtFullDepth :: TestTree
test_stopAtFullDepth = testCase "stop takes priority at full depth" $ do
  let run = runSimOrThrow (runClient 2 (const 10) script)
  assertEqual
    "request sends, handled replies, and MsgDone times"
    ([(Time 0, 1), (Time 0, 2)], [], [Time 20])
    (sentRequests run, handled run, sentDone run)
 where
  script queue stop = do
    atomically $ writeTVar queue [1, 2, 3]
    threadDelay 5
    atomically $ writeTVar stop True

-- | F3: below full depth, a stop after dequeuing the second job takes priority
-- over sending it while the first reply is still outstanding.
test_stopAfterDequeue :: TestTree
test_stopAfterDequeue = testCase "stop takes priority after dequeue below full depth" $ do
  let run = runSimOrThrow (runClientWithDequeueStop (Just 2) 2 (const 10) script)
  assertEqual "request sends after stop at time 1" [(Time 0, 1)] (sentRequests run)
 where
  script queue _stop = do
    atomically $ writeTVar queue [1]
    threadDelay 1
    atomically $ modifyTVar queue (<> [2])

-- | F3: run a hook after each sender effect, before interpreting its next peer
-- action, so the test can stop the client between dequeue and send.
afterSenderEffect ::
  IOSim s () ->
  Peer (LeiosFetch N N N) AsClient (Pipelined n c) st (IOSim s) a ->
  Peer (LeiosFetch N N N) AsClient (Pipelined n c) st (IOSim s) a
afterSenderEffect after = \case
  Effect step -> Effect $ do
    next <- step
    after
    pure (afterSenderEffect after next)
  Collect fallback k -> Collect (fmap (afterSenderEffect after) fallback) (afterSenderEffect after . k)
  YieldPipelined agency msg recv k -> YieldPipelined agency msg recv (afterSenderEffect after k)
  Yield agency msg k -> Yield agency msg (afterSenderEffect after k)
  Await agency k -> Await agency (\msg -> afterSenderEffect after (k msg))
  Done agency x -> Done agency x

-- | What the protocol carries in these tests: the number of a request, which
-- its reply echoes.
newtype N = N Int
  deriving (Eq, Show)

instance ShowProxy N where showProxy _ = "N"

-- | What the client did over a run.
data Run = MkRun
  { sentRequests :: [(Time, Int)]
  -- ^ when it sent each block request
  , sentDone :: [Time]
  -- ^ when it sent 'MsgDone'
  , handled :: [Int]
  -- ^ the replies it handed to their jobs
  }

-- | Run the client, leaving at most this many requests outstanding, against a
-- server that delays its reply to each block request by the given time, while
-- the script feeds the client's request queue and finally tells it to stop.
runClient ::
  Int ->
  (Int -> DiffTime) ->
  (StrictTVar (IOSim s) [Int] -> StrictTVar (IOSim s) Bool -> IOSim s ()) ->
  IOSim s Run
runClient = runClientWithDequeueStop Nothing

-- | F3: optionally stop immediately after the sender commits a particular
-- dequeue, using a separate STM transaction for the stop signal.
runClientWithDequeueStop ::
  Maybe Int ->
  Int ->
  (Int -> DiffTime) ->
  (StrictTVar (IOSim s) [Int] -> StrictTVar (IOSim s) Bool -> IOSim s ()) ->
  IOSim s Run
runClientWithDequeueStop stopAfterDequeue depth delayFor script = do
  queue <- newTVarIO []
  stop <- newTVarIO False
  dequeued <- newTVarIO False
  handledVar <- newTVarIO []
  events <- newTVarIO []
  let tracer = mkTracer $ \(role, event) -> do
        now <- getMonotonicTime
        atomically $ modifyTVar events ((now, role, event) :)
      job i =
        MkSomeLeiosFetchJob
          (MsgLeiosBlockRequest (N i))
          (\(MsgLeiosBlock (N j)) -> atomically $ modifyTVar handledVar (j :))
      awaitStop = readTVar stop >>= check
      awaitJob =
        readTVar queue >>= \case
          [] -> retry
          i : is -> do
            writeTVar queue is
            when (stopAfterDequeue == Just i) $ writeTVar dequeued True
            pure (job i)
      stopIfDequeued = atomically $ do
        shouldStop <- readTVar dequeued
        when shouldStop $ writeTVar stop True
      client = leiosFetchClientPeerPipelined depth awaitStop awaitJob
      instrumentedClient = case stopAfterDequeue of
        Nothing -> client
        Just _ -> afterSenderEffect stopIfDequeued client
  _ <-
    withAsync (script queue stop) $ \_ ->
      runConnectedPeersPipelined
        (createConnectedBufferedChannels 100)
        tracer
        codecLeiosFetchId
        (toLeiosFetchClientPeerPipelined instrumentedClient)
        (server delayFor)
  traced <- reverse <$> readTVarIO events
  replies <- reverse <$> readTVarIO handledVar
  pure
    MkRun
      { sentRequests =
          [(t, i) | (t, Client, TraceSendMsg (AnyMessage (MsgLeiosBlockRequest (N i)))) <- traced]
      , sentDone = [t | (t, Client, TraceSendMsg (AnyMessage MsgDone)) <- traced]
      , handled = replies
      }

-- | Replies to each block request after the given delay, one at a time.
server :: (Int -> DiffTime) -> Peer (LeiosFetch N N N) AsServer NonPipelined StIdle (IOSim s) ()
server delayFor = Await ReflClientAgency $ \case
  MsgLeiosBlockRequest (N i) -> Effect $ do
    threadDelay (delayFor i)
    pure $ Yield ReflServerAgency (MsgLeiosBlock (N i)) (server delayFor)
  MsgLeiosBlockTxsRequest _point _txsBitmap ->
    Yield ReflServerAgency (MsgLeiosBlockTxs V.empty) (server delayFor)
  MsgDone -> Done ReflNobodyAgency ()
