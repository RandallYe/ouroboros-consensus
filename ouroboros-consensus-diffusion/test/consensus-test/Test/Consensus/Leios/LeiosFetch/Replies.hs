{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Tests of how the node's LeiosFetch client takes in replies, against an
-- in-memory LeiosDB.
module Test.Consensus.Leios.LeiosFetch.Replies (tests) where

import Cardano.Crypto.Hash (Hash (UnsafeHash))
import Cardano.Ledger.Keys (KeyHash (..), KeyRole (BlockIssuer))
import Cardano.Slotting.Slot (SlotNo (..))
import Control.Concurrent.Class.MonadSTM.Strict
  ( StrictTVar
  , atomically
  , check
  , modifyTVar
  , newEmptyTMVarIO
  , newTQueueIO
  , newTVarIO
  , putTMVar
  , readTMVar
  , readTQueue
  , readTVar
  , readTVarIO
  , retry
  , writeTQueue
  )
import Control.Exception (try)
import Control.Concurrent (threadDelay)
import Control.Monad (forM_, forever)
import Control.Monad.Class.MonadAsync (async, cancel, link, wait, withAsync)
import Control.Monad.Class.MonadTest (MonadTest (..))
import Control.Monad.IOSim (IOSim, exploreSimTrace, traceResult)
import Control.Tracer (mkTracer, nullTracer)
import qualified Data.ByteString.Char8 as BS8
import qualified Data.ByteString.Lazy.Char8 as BSL8
import qualified Data.ByteString.Short as SBS
import Data.Foldable (toList)
import qualified Data.IntMap.NonEmpty as NEIntMap
import qualified Data.IntSet as IntSet
import qualified Data.IntSet.NonEmpty as NEIntSet
import Data.List (sortOn)
import Data.List.NonEmpty (NonEmpty ((:|)))
import qualified Data.Map.Strict as Map
import Data.Maybe.Strict (StrictMaybe (..))
import qualified Data.Sequence as Seq
import qualified Data.Sequence.NonEmpty as NESeq
import qualified Data.Vector.Strict as V
import Network.TypedProtocol.Codec (AnyMessage (..), PeerRole (..))
import Network.TypedProtocol.Core (IsPipelined (..), ReflRelativeAgency (..))
import Network.TypedProtocol.Peer (Peer (..))
import Ouroboros.Consensus.BlockchainTime.WallClock.Types
  ( RelativeTime (..)
  , SystemTime (..)
  )
import Ouroboros.Consensus.Leios.Acquisitions (LeiosAcquisition (..))
import Ouroboros.Consensus.Leios.TxCache
  ( LeiosTxCache (..)
  , TxState (..)
  , defaultLeiosTxCacheShift
  , evictOlderThan
  , newPureLeiosTxCache
  )
import Ouroboros.Consensus.Leios.Types
  ( BytesSize
  , ElectionId (..)
  , EndorserBlock
  , ForgedEndorserBlock
  , LeiosEbByteSizes (..)
  , LeiosMempoolTxs (..)
  , LeiosPoint (..)
  , LeiosTx (..)
  , Serialised (..)
  , encodeEndorserBlockSize
  , endorserBlockFromTxBytes
  , endorserBlockHash
  , forgeLeiosEb
  , hashLeiosTx
  , hashSerialisedEndorserBlock
  , idLeiosEbByteSizesLimit
  , mkEndorserBlock
  , serialiseEndorserBlock
  )
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Client
  ( leiosFetchClientPeerPipelined
  , toLeiosFetchClientPeerPipelined
  )
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Client.Replies
  ( ExnLeiosFetchInvalidReply (..)
  , JobMismatch (..)
  , LeiosFetchClientContext (..)
  , acquireForgedEb
  , nextLeiosFetchJob
  , noMempoolTxsAndVersion0
  , processLeiosBlock
  , processLeiosBlockTxs
  )
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Decision
  ( EbFetchState (..)
  , EbState (..)
  , LeiosBlockRequest (..)
  , LeiosBlockTxsRequest (..)
  , LeiosFetchRequest (..)
  , LeiosOutstanding (..)
  , OfferedHalves (..)
  , PeerOffer (..)
  , defaultLeiosFetchStaticEnv
  , emptyLeiosOutstanding
  , focusCertifiedEb
  , focusElectionIfUnfocused
  , isFocusedPoint
  , leiosFetchLogicIteration
  , pruneOutstandingToImmTip
  , recordReferencedPoint
  )
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Jobs (LeiosJob (..), nullJobPool)
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Trace
  ( FetchArrivalBytes
  , TraceLeiosFetchClientEvent (..)
  , fetchArrivalEvicted
  , fetchArrivalExtra
  , fetchArrivalGood
  )
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Type
  ( LeiosFetch (..)
  , Message (..)
  , codecLeiosFetchId
  , txsBitmapToTxIndices
  )
import Ouroboros.Consensus.Storage.LeiosDB
  ( LeiosDbHandle (..)
  , newLeiosDBInMemory
  )
import Ouroboros.Consensus.Storage.LeiosDB.API
  ( LeiosDbWriter (..)
  , Promise (..)
  )
import Ouroboros.Consensus.Util.IOLike (modifyMVar, modifyMVar_, putMVar, readMVar, takeMVar)
import qualified Ouroboros.Consensus.Util.IOLike as IOLike
import Ouroboros.Consensus.Util.NormalForm.StrictMVar (uncheckedNewEmptyMVar, uncheckedNewMVar)
import Ouroboros.Consensus.Util.NormalForm.StrictTVar (uncheckedNewTVarM)
import Ouroboros.Network.Channel (createConnectedBufferedChannels)
import Ouroboros.Network.Driver.Simple (Role (..), TraceSendRecv (..), runConnectedPeersPipelined)
import System.Random (mkStdGen)
import qualified System.Timeout as Timeout
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (Property, counterexample, once, testProperty, (===))
import Test.Util.Orphans.IOLike ()

tests :: TestTree
tests =
  testGroup
    "replies"
    [ testCase "the client emits a body's acquisition, then its closure's, once each is durable" $
        test_acquisitions
    , testCase
        "the client writes a body with the transactions the mempool holds, records them as validated, and acquires the closure if it holds them all"
        test_closureFromMempool
    , testCase
        "the client fetches only the transactions of a body that the mempool does not hold"
        test_partFromMempool
    , testCase "the client disconnects a peer whose body has another hash" $
        test_wrongHash
    , testCase
        "the client acquires a body only at its own point, even if the endorser block was announced at a newer point while it was being written"
        test_announcedAgainWhileWriting
    , testCase
        "the client acquires nothing for a body whose point was pruned while it was being written, and fetches the endorser block again at a newer point"
        test_prunedWhileWriting
    , testGroup
        "Repro F5 stale body requests"
        [ testCase "the client skips a queued body request whose point was pruned" $
            test_staleBody Pruned
        , testCase "the client skips a queued body request whose point lost its focus" $
            test_staleBody Refocused
        , testCase
            "the client skips a body request it took off the queue, with another request outstanding, whose point was pruned before it was sent"
            test_staleBodyAfterTaken
        , testCase "control: the client sends queued body requests in order when none is stale" $
            test_freshBodySent
        ]
    , testCase
        "the client disconnects a peer whose transactions are not the sizes the endorser block declares, even if they add up to their job's size, without writing them"
        test_wrongSizedTxs
    , testCase
        "the client takes a body of the right hash but not the offered size, emits its acquisition, and then disconnects the peer"
        test_wrongOfferedSize
    , testGroup
        "Repro F10 CertRB declared size"
        [ testCase
            "the client keeps a peer that serves the right body for a CertRB offer that declared size zero"
            $ test_certRbDeclaredSize (const 0)
        , testCase
            "the client keeps a peer that serves the right body for a CertRB offer that declared one byte more"
            $ test_certRbDeclaredSize (+ 1)
        , testCase "control: the client takes the right body for a CertRB offer that declared its size" $
            test_certRbDeclaredSize id
        ]
    , testCase
        "the client disconnects a peer whose body is bigger than its point allows, without writing it, even if the peer also misreported its size"
        test_bodyTooBig
    , testCase
        "the client disconnects a peer whose body references more transaction bytes than its point allows, without writing it"
        test_closureTooBig
    , testCase
        "the client disconnects a peer whose body has the requested hash but does not decode, without writing it"
        test_undecodable
    , testCase "the client disconnects a peer that sends fewer transactions than requested" $
        test_wrongTxCount
    , testCase
        "the client disconnects a peer whose transactions for a job do not add up to that job's size"
        test_jobBytesSizeMismatch
    , testCase
        "the client disconnects a peer whose transactions for a job do not hash to that job's commitment"
        test_jobCommitmentMismatch
    , testCase
        "of two replies with a body whose writes overlap, the client counts the bytes as needed only for the one that settles first"
        test_overlappingReplies
    , testCase "the client counts a body that arrives once its point holds it as redundant" $
        test_replyAfterSettle
    , testGroup
        "Repro F1 cancelled settle"
        [ testProperty
            "the client emits a body's and its closure's acquisitions once, though the settle that emitted them was cancelled and another peer's reply arrives after"
            prop_cancelledDuringSettle
        ]
    , testCase
        "of two replies with a closure's transactions whose writes overlap, the client counts the bytes as needed only for the one that settles first"
        test_overlappingTxsReplies
    , testGroup
        "Repro F8b completed transaction jobs"
        [ testCase
            "the client skips a queued transaction batch whose job another peer's reply completed"
            test_completedBatchStillQueued
        , testCase
            "the client sends a queued transaction batch trimmed to the jobs still pending, once another peer's reply completed the others"
            test_partlyCompletedBatchStillQueued
        ]
    , testCase "the client counts transactions for a point pruned meanwhile as evicted" $
        test_txsForPrunedPoint
    , testCase
        "the client copies into a body's write the transactions another point holds, and fetches only the rest"
        test_fillsFromAnotherPoint
    , testCase
        "the client fetches all of a body's transactions once the point holding some of them leaves the LeiosTxCache"
        test_noFillsFromPrunedPoint
    , testCase
        "the client acquires the closure of an endorser block the node forged at a point whose body it already held, without acquiring the body again"
        test_forgedAfterBody
    , testCase
        "the client emits nothing more for an endorser block the node forged again at a point whose closure it already acquired"
        test_forgedAgain
    , testCase
        "the client counts transactions a peer sends after the node's own forge acquired them as redundant, and acquires nothing more"
        test_txsAfterForged
    ]

-- | What a notification says, comparably.
data Acquired = AcquiredBody LeiosPoint | AcquiredClosure LeiosPoint
  deriving (Eq, Show)

-- | An endorser block of two transactions, announced in slot 5.
fixture :: (LeiosPoint, EndorserBlock, [LeiosTx])
fixture = (MkLeiosPoint (SlotNo 5) (endorserBlockHash eb), eb, toList fixtureTxs)
 where
  eb = endorserBlockFromTxBytes (fmap leiosTxBytes fixtureTxs)

-- | The 'fixture''s transactions.
fixtureTxs :: NonEmpty LeiosTx
fixtureTxs = MkLeiosTx (BS8.pack "tx zero") :| [MkLeiosTx (BS8.pack "tx one")]

peer :: Int
peer = 0

otherPeer :: Int
otherPeer = 1

-- | Whom every election in these tests elects.
electee :: KeyHash BlockIssuer
electee = KeyHash (UnsafeHash (SBS.pack (replicate 28 0)))

-- | A client context over an in-memory LeiosDB and fresh state that is
-- fetching the 'fixture', with its notifications collected, newest first. In
-- any 'IOLike.IOLike' monad: IO, or IOSim where a test needs its schedule.
newContext :: IOLike.IOLike m => m (LeiosFetchClientContext m Int, StrictTVar m [Acquired])
newContext = newContextHolding (pure ())

-- | 'newContext', whose body writes are not done until this returns.
newContextHolding ::
  IOLike.IOLike m => m () -> m (LeiosFetchClientContext m Int, StrictTVar m [Acquired])
newContextHolding = let (point, _eb, _txs) = fixture in newContextAt point

-- | 'newContextHolding', fetching the endorser block at this point instead.
newContextAt ::
  IOLike.IOLike m => LeiosPoint -> m () -> m (LeiosFetchClientContext m Int, StrictTVar m [Acquired])
newContextAt point release = newContextGated point (pure release)

-- | 'newContextAt', each of whose body writes is not done until what this
-- gives at that write returns.
newContextGated ::
  IOLike.IOLike m =>
  LeiosPoint -> m (m ()) -> m (LeiosFetchClientContext m Int, StrictTVar m [Acquired])
newContextGated point gate = do
  let MkLeiosPoint slot ebHash = point
  db <- newLeiosDBInMemory
  writer <- holdingBodies <$> openWriter db
  txCache <- newPureLeiosTxCache defaultLeiosTxCacheShift
  outstanding <-
    uncheckedNewMVar $
      focusElectionIfUnfocused (ElectionId slot electee) ebHash $
        recordReferencedPoint point SNothing $
          emptyLeiosOutstanding (mkStdGen 0) (SlotNo 0)
  ready <- uncheckedNewEmptyMVar
  notes <- newTVarIO []
  let note = \case
        AcquiredEb p _bodySize -> AcquiredBody p
        AcquiredEbTxs p -> AcquiredClosure p
  pure
    ( MkLeiosFetchClientContext
        { lfcStaticEnv = defaultLeiosFetchStaticEnv maxBound
        , lfcOutstanding = outstanding
        , lfcReady = ready
        , lfcTxCache = txCache
        , lfcWriter = writer
        , lfcNotify = modifyTVar notes . (:) . note
        , lfcSystemTime = SystemTime (pure (RelativeTime 0)) (pure ())
        , lfcMempoolTxs = noMempoolTxsAndVersion0
        , lfcTracer = nullTracer
        }
    , notes
    )
 where
  holdingBodies writer =
    writer
      { writeEbBody = \p eb fills txs -> do
          release <- gate
          written <- writeEbBody writer p eb fills txs
          pure $ Promise $ release >> await written
      }

-- | Writes that hold until released: what to run in a held write, waiting
-- until this many writers are held, and releasing them all.
newWriteHold :: IO (IO (), Int -> IO (), IO ())
newWriteHold = do
  written <- newEmptyTMVarIO
  held <- newTVarIO (0 :: Int)
  pure
    ( atomically (modifyTVar held (+ 1)) >> atomically (readTMVar written)
    , \n -> atomically $ readTVar held >>= check . (>= n)
    , atomically $ putTMVar written ()
    )

-- | Wait until this many notifications have arrived, and return them, oldest
-- first.
awaitNotes :: StrictTVar IO [Acquired] -> Int -> IO [Acquired]
awaitNotes notes n =
  Timeout.timeout
    5000000
    (atomically $ readTVar notes >>= \ns -> reverse ns <$ check (length ns >= n))
    >>= maybe (assertFailure "timed out waiting for notifications") pure

test_acquisitions :: Assertion
test_acquisitions = do
  let (point, eb, txs) = fixture
  (ctx, notes) <- newContext
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  closureRequest ctx point >>= \req -> processLeiosBlockTxs ctx peer req (V.fromList txs)
  awaitNotes notes 2 >>= (@?= [AcquiredBody point, AcquiredClosure point])

-- | The context, but with a mempool that holds these transactions, validated
-- under the least major protocol version.
withMempool :: Applicative m => [LeiosTx] -> LeiosFetchClientContext m Int -> LeiosFetchClientContext m Int
withMempool held ctx =
  ctx
    { lfcMempoolTxs = \hashes -> pure (MkLeiosMempoolTxs (Map.restrictKeys inMempool hashes) minBound)
    }
 where
  inMempool = Map.fromList [(hashLeiosTx tx, leiosTxBytes tx) | tx <- held]

test_closureFromMempool :: Assertion
test_closureFromMempool = do
  let (point, eb, txs) = fixture
  (ctx, notes) <- newContext
  processLeiosBlock
    (withMempool txs ctx)
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 2 >>= (@?= [AcquiredBody point, AcquiredClosure point])
  readMVar (lfcOutstanding ctx) >>= assertNoJobLeft point
  forM_ txs $ \tx ->
    withLookupTx (lfcTxCache ctx) (\lookupTx -> lookupTx (hashLeiosTx tx))
      >>= (@?= SJust (TxValidated minBound))

-- | The mempool holds only the second transaction, so the request for the
-- closure is for the first alone: a reply with just that one completes it.
test_partFromMempool :: Assertion
test_partFromMempool = do
  let (point, eb, txs) = fixture
  (ctx, notes) <- newContext
  processLeiosBlock
    (withMempool (drop 1 txs) ctx)
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  closureRequest ctx point >>= \req -> processLeiosBlockTxs ctx peer req (V.fromList (take 1 txs))
  awaitNotes notes 2 >>= (@?= [AcquiredBody point, AcquiredClosure point])

-- | The one request the decision logic makes of a peer that offers the closure
-- of the endorser block at this point, whose body the client holds.
closureRequest :: LeiosFetchClientContext IO Int -> LeiosPoint -> IO LeiosBlockTxsRequest
closureRequest ctx point = do
  reqs <-
    modifyMVar (lfcOutstanding ctx) $ \outstanding -> do
      let (outstanding', decisions, _drops) =
            leiosFetchLogicIteration
              (lfcStaticEnv ctx)
              (\_slot -> Right maxBound)
              (Just (SlotNo 6, 10))
              (Map.singleton peer (Map.singleton point (MkPeerOffer SNothing OfferedClosure)))
              Map.empty
              outstanding
      pure (outstanding', [r | LeiosBlockTxsRequest r <- foldMap toList decisions])
  case reqs of
    [req] -> pure req
    _ -> assertFailure $ "expected one request, got " <> show (length reqs)

-- | F5 and F8b: run one decision pass over these offers, as the node's decision
-- loop does, so that the requests carry real per-peer byte and job charges.
-- The requests per peer, in the order the client would send them.
assignRequests ::
  LeiosFetchClientContext IO Int ->
  Map.Map Int (Map.Map LeiosPoint PeerOffer) ->
  IO (Map.Map Int (Seq.Seq LeiosFetchRequest))
assignRequests ctx offers =
  modifyMVar (lfcOutstanding ctx) $ \outstanding -> do
    let (outstanding', requests, _drops) =
          leiosFetchLogicIteration
            (lfcStaticEnv ctx)
            (const (Right maxBound))
            Nothing
            offers
            Map.empty
            outstanding
    pure (outstanding', Map.map NESeq.toSeq requests)

-- | F5 and F8b: focus these points, each in its own election, and assign their
-- bodies, offered at this size, to this peer.
assignBodies ::
  LeiosFetchClientContext IO Int -> Int -> BytesSize -> [LeiosPoint] -> IO (Seq.Seq LeiosFetchRequest)
assignBodies ctx p size points = do
  modifyMVar_ (lfcOutstanding ctx) $ \outstanding -> pure $ foldr focusPoint outstanding points
  let offer = MkPeerOffer SNothing (OfferedBody size)
  Map.findWithDefault Seq.empty p
    <$> assignRequests ctx (Map.singleton p (Map.fromList [(point, offer) | point <- points]))
 where
  focusPoint point =
    focusElectionIfUnfocused (fixtureElection point) (pointEbHash point)
      . recordReferencedPoint point SNothing

-- | F5 and F8b: a request as the client puts it on the wire; a transaction
-- request by its point and offsets.
data SentRequest = SentBody LeiosPoint | SentTxs LeiosPoint [Int]
  deriving (Eq, Show)

-- | F5 and F8b: the server side of the connection the client runs over.
type ReplyServer =
  Peer (LeiosFetch LeiosPoint (Serialised EndorserBlock) LeiosTx) AsServer NonPipelined StIdle IO ()

-- | F5 and F8b: a server that never replies, so that no reply can refund a
-- charge the test inspects. It blocks on a timer, not on STM, so that the
-- runtime does not kill it as blocked indefinitely.
silentServer :: ReplyServer
silentServer = Await ReflClientAgency $ \_ -> Effect (forever (threadDelay 1000000))

-- | F5 and F8b: run, as the node does, the pipelined client (at this depth)
-- that sends this peer's queued requests, against this server; and give the
-- action what waits for the client's next request on the wire. No peer
-- unregistration runs, so the per-peer charges stay inspectable.
withRequestDriver ::
  Int ->
  LeiosFetchClientContext IO Int ->
  Int ->
  IOLike.StrictTVar IO (Seq.Seq LeiosFetchRequest) ->
  ReplyServer ->
  (IO SentRequest -> IO a) ->
  IO a
withRequestDriver depth ctx p queue server observe = do
  seen <- newTQueueIO
  let record = atomically . writeTQueue seen
      tracer = mkTracer $ \case
        (Client, TraceSendMsg (AnyMessage (MsgLeiosBlockRequest point))) ->
          record (SentBody point)
        (Client, TraceSendMsg (AnyMessage (MsgLeiosBlockTxsRequest point bitmaps))) ->
          record (SentTxs point (toList (NEIntSet.toAscList (txsBitmapToTxIndices bitmaps))))
        _ -> pure ()
      client =
        toLeiosFetchClientPeerPipelined $
          -- never told to stop
          leiosFetchClientPeerPipelined depth (() <$ retry) (nextLeiosFetchJob ctx p queue)
      nextSent =
        Timeout.timeout 5000000 (atomically (readTQueue seen))
          >>= maybe (assertFailure "timed out waiting for the client to send a request") pure
  withAsync
    (runConnectedPeersPipelined (createConnectedBufferedChannels 100) tracer codecLeiosFetchId client server)
    $ \worker -> link worker >> observe nextSent

-- | F5 and F8b: the first request the client sends from this peer's queue, with
-- no reply ever arriving.
firstRequest ::
  LeiosFetchClientContext IO Int -> Int -> IOLike.StrictTVar IO (Seq.Seq LeiosFetchRequest) -> IO SentRequest
firstRequest ctx p queue = withRequestDriver 1 ctx p queue silentServer id

-- | F5: how a queued body request goes stale before the client sends it.
data Staleness
  = -- | the immutable tip passes its point
    Pruned
  | -- | a certificate moves its election's focus to another endorser block
    Refocused

-- | F5: the fixture's point (slot 5) and a fresh one (slot 7) are both
-- assigned and queued for one peer; then the first goes stale. The client
-- should send the fresh request first and keep only its bytes charged. At
-- a030e37fe it sends the stale one and keeps both charged.
test_staleBody :: Staleness -> Assertion
test_staleBody staleness = do
  let (old, eb, _txs) = fixture
      fresh = old{pointSlotNo = SlotNo 7}
      size = encodeEndorserBlockSize eb
      rival = endorserBlockFromTxBytes (BS8.pack "rival" :| [])
  (ctx, _notes) <- newContext
  requests <- assignBodies ctx peer size [old, fresh]
  map requestedBody (toList requests) @?= [Just old, Just fresh]
  queue <- uncheckedNewTVarM requests
  modifyMVar_ (lfcOutstanding ctx) $ pure . case staleness of
    Pruned -> pruneOutstandingToImmTip (SlotNo 6)
    Refocused -> focusCertifiedEb (fixtureElection old) (endorserBlockHash rival)
  readMVar (lfcOutstanding ctx) >>= assertBool "the stale point is still focused" . not . isFocusedPoint old
  sent <- firstRequest ctx peer queue
  charged <- Map.lookup peer . requestedBytesSizePerPeer <$> readMVar (lfcOutstanding ctx)
  assertEqual "the first request sent, and the bytes still charged to the peer" (SentBody fresh, Just size) (sent, charged)

-- | F5: as 'test_staleBody' for a pruned point, but the stale request is
-- already off the queue when the prune lands, taken by the client (at depth 2)
-- while its request for a third point (slot 8) is outstanding. The test holds
-- the lock the client checks a request under, so that the prune lands after
-- the client took the request and before it checked it. The client should
-- next send the fresh request, with the bytes of the third and the fresh one
-- charged. At a030e37fe it sends the stale one it took.
test_staleBodyAfterTaken :: Assertion
test_staleBodyAfterTaken = do
  let (old, eb, _txs) = fixture
      fresh = old{pointSlotNo = SlotNo 7}
      third = old{pointSlotNo = SlotNo 8}
      size = encodeEndorserBlockSize eb
  (ctx, _notes) <- newContext
  requests <- assignBodies ctx peer size [old, fresh, third]
  let inOrder point = [r | r <- toList requests, requestedBody r == Just point]
  map requestedBody (inOrder third <> inOrder old <> inOrder fresh) @?= map Just [third, old, fresh]
  queue <- uncheckedNewTVarM (Seq.fromList (inOrder third))
  withRequestDriver 2 ctx peer queue silentServer $ \nextSent -> do
    nextSent >>= (@?= SentBody third)
    outstanding <- takeMVar (lfcOutstanding ctx)
    atomically $ IOLike.writeTVar queue (Seq.fromList (inOrder old <> inOrder fresh))
    -- The client took the stale request, and waits for the lock to check it.
    atomically $ IOLike.readTVar queue >>= check . (== 1) . Seq.length
    putMVar (lfcOutstanding ctx) (pruneOutstandingToImmTip (SlotNo 6) outstanding)
    sent <- nextSent
    charged <- Map.lookup peer . requestedBytesSizePerPeer <$> readMVar (lfcOutstanding ctx)
    assertEqual
      "the request sent after the third, and the bytes still charged to the peer"
      (SentBody fresh, Just (2 * size))
      (sent, charged)

-- | F5 control: with nothing stale, the client sends the queued requests in
-- order, and both stay charged while no reply arrives.
test_freshBodySent :: Assertion
test_freshBodySent = do
  let (old, eb, _txs) = fixture
      fresh = old{pointSlotNo = SlotNo 7}
      size = encodeEndorserBlockSize eb
  (ctx, _notes) <- newContext
  queue <- assignBodies ctx peer size [old, fresh] >>= uncheckedNewTVarM
  sent <- firstRequest ctx peer queue
  charged <- Map.lookup peer . requestedBytesSizePerPeer <$> readMVar (lfcOutstanding ctx)
  (sent, charged) @?= (SentBody old, Just (2 * size))

-- | F5 and F8b: the point whose body this requests, if it is a body request.
requestedBody :: LeiosFetchRequest -> Maybe LeiosPoint
requestedBody = \case
  LeiosBlockRequest req -> Just (lbrPoint req)
  LeiosBlockTxsRequest _ -> Nothing

-- | F8b: one decision pass gives the fixture's single transaction job to both
-- peers. Peer A's reply settles it, completing the closure while the point
-- stays focused. Peer B's queue still holds its copy of the batch, followed by
-- a body request for a fresh point. B's client should skip the completed batch,
-- send the fresh request first, and keep only its bytes charged. At a030e37fe
-- it sends the completed batch, which stays charged and in flight.
test_completedBatchStillQueued :: Assertion
test_completedBatchStillQueued = do
  let (point, eb, txs) = fixture
      fresh = point{pointSlotNo = SlotNo 7}
      size = encodeEndorserBlockSize eb
      closure = sum [fromIntegral (BS8.length (leiosTxBytes tx)) | tx <- txs]
      closureOffer = Map.singleton point (MkPeerOffer SNothing OfferedClosure)
  (ctx, notes) <- newContext
  processLeiosBlock ctx peer (MkLeiosBlockRequest point size maxBound) (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  assigned <- assignRequests ctx (Map.fromList [(peer, closureOffer), (otherPeer, closureOffer)])
  aReq <- case toList (Map.findWithDefault Seq.empty peer assigned) of
    [LeiosBlockTxsRequest r] -> pure r
    _ -> assertFailure "peer A was not assigned exactly one batch"
  bBatch <- case toList (Map.findWithDefault Seq.empty otherPeer assigned) of
    [r@(LeiosBlockTxsRequest (MkLeiosBlockTxsRequest _ jobs))] -> r <$ (length jobs @?= 1)
    _ -> assertFailure "peer B was not assigned exactly one batch"
  before <- requestedBytesSizePerPeer <$> readMVar (lfcOutstanding ctx)
  map (`Map.lookup` before) [peer, otherPeer] @?= [Just closure, Just closure]
  bodies <- assignBodies ctx otherPeer size [fresh]
  queue <- uncheckedNewTVarM (bBatch Seq.<| bodies)
  processLeiosBlockTxs ctx peer aReq (V.fromList txs)
  awaitNotes notes 2 >>= (@?= [AcquiredBody point, AcquiredClosure point])
  settled <- readMVar (lfcOutstanding ctx)
  assertBool "the point lost its focus" (isFocusedPoint point settled)
  assertNoJobLeft point settled
  sent <- firstRequest ctx otherPeer queue
  after <- readMVar (lfcOutstanding ctx)
  assertEqual
    "B's first request sent, the bytes still charged to B, and B's jobs still in flight"
    (SentBody fresh, Just size, Nothing)
    (sent, Map.lookup otherPeer (requestedBytesSizePerPeer after), Map.lookup otherPeer (requestedJobsPerPeer after))

-- | F5 and F8b: as 'test_completedBatchStillQueued', but of an endorser block
-- of three transactions, the third too big to share a job with the first two,
-- so B's batch holds two jobs; and A's reply completes only the first job. B's
-- client should send the batch trimmed to the second job's offset, with only
-- that job's bytes still charged to B and only that job in flight; and once its
-- reply arrives, B should be charged nothing and have nothing in flight.
test_partlyCompletedBatchStillQueued :: Assertion
test_partlyCompletedBatchStillQueued = do
  let txs@(tx0 :| rest) =
        MkLeiosTx (BS8.pack "tx zero")
          :| [MkLeiosTx (BS8.pack "tx one"), MkLeiosTx (BS8.replicate (64 * 1024) 'x')]
      eb = endorserBlockFromTxBytes (fmap leiosTxBytes txs)
      point = MkLeiosPoint (SlotNo 5) (endorserBlockHash eb)
      closureOffer = Map.singleton point (MkPeerOffer SNothing OfferedClosure)
  (ctx, notes) <- newContextAt point (pure ())
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  assigned <- assignRequests ctx (Map.fromList [(peer, closureOffer), (otherPeer, closureOffer)])
  (bBatch, bJobs) <- case toList (Map.findWithDefault Seq.empty otherPeer assigned) of
    [r@(LeiosBlockTxsRequest (MkLeiosBlockTxsRequest _ jobs))] -> pure (r, jobs)
    _ -> assertFailure "peer B was not assigned exactly one batch"
  let withOffsets offs =
        [ (i, job) | (i, job@(MkLeiosJob o _ _)) <- toList (NEIntMap.toList bJobs), o == IntSet.fromList offs
        ]
  ((doneId, doneJob), (pendingId, MkLeiosJob _ pendingBytes _)) <- case (withOffsets [0, 1], withOffsets [2]) of
    ([done], [pending]) | NEIntMap.size bJobs == 2 -> pure (done, pending)
    _ ->
      assertFailure $
        "peer B's batch is not one job of the first two transactions and one of the third: " <> show bJobs
  queue <- uncheckedNewTVarM (Seq.singleton bBatch)
  processLeiosBlockTxs
    ctx
    peer
    (MkLeiosBlockTxsRequest point (NEIntMap.singleton doneId doneJob))
    (V.fromList (tx0 : take 1 rest))
  released <- newEmptyTMVarIO
  let server = replyTxsOnceAfter (atomically (readTMVar released)) (V.fromList (drop 1 rest))
  withRequestDriver 1 ctx otherPeer queue server $ \nextSent -> do
    sent <- nextSent
    trimmed <- readMVar (lfcOutstanding ctx)
    assertEqual
      "B's request sent, the bytes still charged to B, and B's jobs still in flight"
      ( SentTxs point [2]
      , Just pendingBytes
      , Just (Map.singleton point (NEIntSet.singleton pendingId))
      )
      ( sent
      , Map.lookup otherPeer (requestedBytesSizePerPeer trimmed)
      , Map.lookup otherPeer (requestedJobsPerPeer trimmed)
      )
    atomically $ putTMVar released ()
    awaitNotes notes 2 >>= (@?= [AcquiredBody point, AcquiredClosure point])
    answered <- readMVar (lfcOutstanding ctx)
    assertEqual
      "the bytes still charged to B, and B's jobs still in flight, once B's reply arrived"
      (Nothing, Nothing)
      ( Map.lookup otherPeer (requestedBytesSizePerPeer answered)
      , Map.lookup otherPeer (requestedJobsPerPeer answered)
      )

-- | F8b: a server that replies to the first request, for transactions, with
-- these once the action returns, and then never replies again.
replyTxsOnceAfter :: IO () -> V.Vector LeiosTx -> ReplyServer
replyTxsOnceAfter release txs = Await ReflClientAgency $ \case
  MsgLeiosBlockRequest _point -> Effect (forever (threadDelay 1000000))
  MsgLeiosBlockTxsRequest _point _bitmaps ->
    Effect $ release >> pure (Yield ReflServerAgency (MsgLeiosBlockTxs txs) silentServer)
  MsgDone -> Done ReflNobodyAgency ()

-- | An endorser block that misstates the sizes of its first two transactions,
-- by amounts that cancel out, so that their job's count and total size check
-- out. Its third transaction is too big to share their job.
test_wrongSizedTxs :: Assertion
test_wrongSizedTxs = do
  let tx0 = MkLeiosTx (BS8.pack "tx zero")
      tx1 = MkLeiosTx (BS8.pack "tx one")
      tx2 = MkLeiosTx (BS8.replicate (64 * 1024) 'x')
      eb = mkEndorserBlock [(hashLeiosTx tx0, 6), (hashLeiosTx tx1, 7), (hashLeiosTx tx2, 64 * 1024)]
      point = MkLeiosPoint (SlotNo 5) (endorserBlockHash eb)
  (ctx, notes) <- newContextAt point (pure ())
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  MkLeiosBlockTxsRequest _point jobs <- closureRequest ctx point
  NEIntMap.size jobs @?= 2
  result <-
    try $
      processLeiosBlockTxs
        ctx
        peer
        (MkLeiosBlockTxsRequest point (uncurry NEIntMap.singleton (NEIntMap.findMin jobs)))
        (V.fromList [tx0, tx1])
  case result of
    Left (ExnLeiosBlockTxsJobMismatch p _job JobCommitmentMismatch) -> p @?= point
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client took transactions of other sizes than the endorser block declares"
  readTVarIO notes >>= (@?= [AcquiredBody point])

test_wrongHash :: Assertion
test_wrongHash = do
  let (point, _eb, _txs) = fixture
      other = endorserBlockFromTxBytes (BS8.pack "another tx" :| [])
  (ctx, notes) <- newContext
  result <-
    try $
      processLeiosBlock
        ctx
        peer
        (MkLeiosBlockRequest point (encodeEndorserBlockSize other) maxBound)
        (serialiseEndorserBlock other)
  case result of
    Left (ExnLeiosBlockWrongHash p h) -> (p, h) @?= (point, endorserBlockHash other)
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client accepted a body with another hash"
  atomically (readTVar notes) >>= (@?= [])

-- | An election focuses the 'fixture' at a newer point while its body is being
-- written.
test_announcedAgainWhileWriting :: Assertion
test_announcedAgainWhileWriting = do
  let (point, eb, _txs) = fixture
      ebHash = pointEbHash point
      newer = MkLeiosPoint (SlotNo 7) ebHash
  (hold, awaitHeld, release) <- newWriteHold
  (ctx, notes) <- newContextHolding hold
  withAsync
    ( processLeiosBlock
        ctx
        peer
        (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
        (serialiseEndorserBlock eb)
    )
    $ \client -> do
      awaitHeld 1
      modifyMVar_ (lfcOutstanding ctx) $
        pure
          . focusElectionIfUnfocused (ElectionId (pointSlotNo newer) electee) ebHash
          . recordReferencedPoint newer SNothing
      release
      wait client
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  outstanding <- readMVar (lfcOutstanding ctx)
  assertNoBody newer outstanding

-- | While the 'fixture''s body is being written, pruning passes its point, and
-- an election focuses it anew at a newer point.
test_prunedWhileWriting :: Assertion
test_prunedWhileWriting = do
  let (point, eb, _txs) = fixture
      ebHash = pointEbHash point
      newer = MkLeiosPoint (SlotNo 8) ebHash
  (hold, awaitHeld, release) <- newWriteHold
  (ctx, notes) <- newContextHolding hold
  withAsync
    ( processLeiosBlock
        ctx
        peer
        (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
        (serialiseEndorserBlock eb)
    )
    $ \client -> do
      awaitHeld 1
      -- What 'processLeiosBlock' itself signals, so that what is left to await
      -- is the body's settlement.
      takeMVar (lfcReady ctx)
      modifyMVar_ (lfcOutstanding ctx) $ pure . pruneOutstandingToImmTip (SlotNo 6)
      modifyMVar_ (lfcOutstanding ctx) $
        pure . recordReferencedPoint newer SNothing
      release
      wait client
  Timeout.timeout 5000000 (takeMVar (lfcReady ctx))
    >>= maybe (assertFailure "timed out waiting for the body to settle") pure
  readTVarIO notes >>= (@?= [])
  outstanding <- readMVar (lfcOutstanding ctx)
  assertNoBody newer outstanding

-- | A peer replies with the 'fixture''s body, and then the node's own forge
-- produces the same endorser block at the same point, while the closure is
-- still to fetch.
test_forgedAfterBody :: Assertion
test_forgedAfterBody = do
  let (point, eb, _txs) = fixture
  (ctx, notes) <- newContext
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  acquireForgedEb ctx (fixtureElection point) fixtureForged
  reverse <$> readTVarIO notes >>= (@?= [AcquiredBody point, AcquiredClosure point])

-- | The node's own forge produces the 'fixture''s endorser block, and once its
-- writes have settled, another of the node's forges produces the same endorser
-- block at the same point.
test_forgedAgain :: Assertion
test_forgedAgain = do
  let (point, _eb, _txs) = fixture
  (ctx, notes) <- newContext
  acquireForgedEb ctx (fixtureElection point) fixtureForged
  reverse <$> readTVarIO notes >>= (@?= [AcquiredBody point, AcquiredClosure point])
  acquireForgedEb ctx (fixtureElection point) fixtureForged
  reverse <$> readTVarIO notes >>= (@?= [AcquiredBody point, AcquiredClosure point])
  readMVar (lfcOutstanding ctx) >>= assertNoJobLeft point

assertNoBody :: LeiosPoint -> LeiosOutstanding peer -> Assertion
assertNoBody point outstanding = case Map.lookup point (ebState outstanding) of
  Just (MkEbState _onset NoBody) -> pure ()
  Just (MkEbState _onset BodyAcquired{}) -> assertFailure "the point holds a body"
  Nothing -> assertFailure "the point has no entry"

assertNoJobLeft :: LeiosPoint -> LeiosOutstanding peer -> Assertion
assertNoJobLeft point outstanding = case Map.lookup point (ebState outstanding) of
  Just (MkEbState _onset (BodyAcquired jobPool)) ->
    assertBool "the point has jobs left" (nullJobPool jobPool)
  Just (MkEbState _onset NoBody) -> assertFailure "the point holds no body"
  Nothing -> assertFailure "the point has no entry"

test_wrongOfferedSize :: Assertion
test_wrongOfferedSize = do
  let (point, eb, _txs) = fixture
      size = encodeEndorserBlockSize eb
  (ctx, notes) <- newContext
  result <-
    try $
      processLeiosBlock
        ctx
        peer
        (MkLeiosBlockRequest point (size + 1) maxBound)
        (serialiseEndorserBlock eb)
  case result of
    Left (ExnLeiosBlockWrongSize p offered actual) -> (p, offered, actual) @?= (point, size + 1, size)
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client kept a peer that misreported the body's size"
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])

-- | F10: the offer 'recordLeiosCertOffer' records for a CertRB whose
-- predecessor announced the endorser block at this size: body and closure,
-- with the ledger's bounds attached.
certRbOffer :: BytesSize -> PeerOffer
certRbOffer declared =
  MkPeerOffer{poEbBounds = SJust maxBound, poOffered = OfferedBodyAndClosure declared}

-- | F10: the 'fixture''s body, offered by a CertRB whose predecessor declared
-- the size this gives of the body's own, is requested from the peer through
-- one decision pass, and the peer serves the right bytes. The client should
-- keep the peer. At a030e37fe any wrong declaration makes the client
-- disconnect the peer once it has taken the body.
--
-- This checks only the disconnect, not the bytes charged: the offer here is
-- built by hand, so a fix inside 'recordLeiosCertOffer' cannot reach it. The
-- node-level F10 test of the charge covers that through the real path.
test_certRbDeclaredSize :: (BytesSize -> BytesSize) -> Assertion
test_certRbDeclaredSize declare = do
  let (point, eb, _txs) = fixture
      size = encodeEndorserBlockSize eb
  (ctx, notes) <- newContext
  assigned <- assignRequests ctx (Map.singleton peer (Map.singleton point (certRbOffer (declare size))))
  req <- case toList (Map.findWithDefault Seq.empty peer assigned) of
    [LeiosBlockRequest r] -> pure r
    rs -> assertFailure $ "expected one body request, got " <> show (length rs)
  result <- try $ processLeiosBlock ctx peer req (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  assertEqual
    "why the client disconnected the peer serving the right body, if it did"
    Nothing
    (either (\(exn :: ExnLeiosFetchInvalidReply) -> Just (show exn)) (const Nothing) result)

test_bodyTooBig :: Assertion
test_bodyTooBig = do
  let (point, eb, _txs) = fixture
      size = encodeEndorserBlockSize eb
      bounds = idLeiosEbByteSizesLimit MkLeiosEbByteSizes{lebBodySize = size - 1, lebTxsSize = maxBound}
  (ctx, notes) <- newContext
  result <-
    try $
      processLeiosBlock ctx peer (MkLeiosBlockRequest point (size + 1) bounds) (serialiseEndorserBlock eb)
  case result of
    Left (ExnLeiosBlockTooBig p actual most) -> (p, actual, most) @?= (point, size, size - 1)
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client kept a peer that sent a body too big"
  readTVarIO notes >>= (@?= [])
  readMVar (lfcOutstanding ctx) >>= assertNoJobLeft point

test_closureTooBig :: Assertion
test_closureTooBig = do
  let (point, eb, txs) = fixture
      closure = sum [fromIntegral (BS8.length (leiosTxBytes tx)) | tx <- txs]
      bounds = idLeiosEbByteSizesLimit MkLeiosEbByteSizes{lebBodySize = maxBound, lebTxsSize = closure - 1}
  (ctx, notes) <- newContext
  result <-
    try $
      processLeiosBlock
        ctx
        peer
        (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) bounds)
        (serialiseEndorserBlock eb)
  case result of
    Left (ExnLeiosClosureTooBig p actual most) ->
      (p, actual, most) @?= (point, closure, closure - 1)
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client kept a peer that sent a body referencing too many bytes"
  readTVarIO notes >>= (@?= [])
  readMVar (lfcOutstanding ctx) >>= assertNoJobLeft point

test_undecodable :: Assertion
test_undecodable = do
  let bytes = Serialised (BSL8.pack "not an endorser block")
      point = MkLeiosPoint (SlotNo 5) (hashSerialisedEndorserBlock bytes)
  (ctx, notes) <- newContextAt point (pure ())
  result <-
    try $
      processLeiosBlock
        ctx
        peer
        (MkLeiosBlockRequest point (fromIntegral (BSL8.length (unSerialised bytes))) maxBound)
        bytes
  case result of
    Left (ExnLeiosBlockUndecodable p _err) -> p @?= point
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client kept a peer that sent a body that does not decode"
  readTVarIO notes >>= (@?= [])
  readMVar (lfcOutstanding ctx) >>= assertNoJobLeft point

test_wrongTxCount :: Assertion
test_wrongTxCount = do
  let (point, _eb, txs) = fixture
  replyToClosure (take 1 txs) >>= \case
    Left (ExnLeiosBlockTxsWrongCount p requested arrived) -> (p, requested, arrived) @?= (point, 2, 1)
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client took too few transactions"

test_jobBytesSizeMismatch :: Assertion
test_jobBytesSizeMismatch = do
  let (point, _eb, txs) = fixture
  replyToClosure (take 1 txs <> [MkLeiosTx (BS8.pack "tx one!")]) >>= \case
    Left (ExnLeiosBlockTxsJobMismatch p _job JobBytesSizeMismatch) -> p @?= point
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client took transactions of the wrong size"

test_jobCommitmentMismatch :: Assertion
test_jobCommitmentMismatch = do
  let (point, _eb, txs) = fixture
  replyToClosure (take 1 txs <> [MkLeiosTx (BS8.pack "tx onf")]) >>= \case
    Left (ExnLeiosBlockTxsJobMismatch p _job JobCommitmentMismatch) -> p @?= point
    Left exn -> assertFailure $ "unexpected exception: " <> show exn
    Right () -> assertFailure "the client took transactions other than the endorser block's"

-- | What the client makes of these transactions as the reply to its request
-- for the 'fixture''s closure.
replyToClosure :: [LeiosTx] -> IO (Either ExnLeiosFetchInvalidReply ())
replyToClosure txs = do
  let (point, eb, _txs) = fixture
  (ctx, notes) <- newContext
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  req <- closureRequest ctx point
  try $ processLeiosBlockTxs ctx peer req (V.fromList txs)

-- | Two peers reply with the 'fixture''s body before either write settles.
test_overlappingReplies :: Assertion
test_overlappingReplies = do
  let (point, eb, _txs) = fixture
      size = encodeEndorserBlockSize eb
      req = MkLeiosBlockRequest point size maxBound
  (hold, awaitHeld, release) <- newWriteHold
  (ctx, notes, traces) <- withTraces $ newContextHolding hold
  withAsync (processLeiosBlock ctx peer req (serialiseEndorserBlock eb)) $ \client ->
    withAsync (processLeiosBlock ctx otherPeer req (serialiseEndorserBlock eb)) $ \otherClient -> do
      awaitHeld 2
      release
      wait client >> wait otherClient
  arrivals <- awaitArrivals blockArrivals traces 2
  [p | (p, _point, _bytes) <- arrivals] @?= [peer, otherPeer]
  let byPeer = [bytes | (_peer, _point, bytes) <- arrivals]
      needed = fetchArrivalGood size
      redundant = fetchArrivalExtra size
  assertBool
    ("the bytes were not needed once and redundant once: " <> show byPeer)
    (byPeer == [needed, redundant] || byPeer == [redundant, needed])
  readTVarIO notes >>= (@?= [AcquiredBody point])

test_replyAfterSettle :: Assertion
test_replyAfterSettle = do
  let (point, eb, _txs) = fixture
      size = encodeEndorserBlockSize eb
      req = MkLeiosBlockRequest point size maxBound
  (ctx, notes, traces) <- withTraces newContext
  processLeiosBlock ctx peer req (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  processLeiosBlock ctx otherPeer req (serialiseEndorserBlock eb)
  awaitArrivals blockArrivals traces 2
    >>= (@?= [(peer, point, fetchArrivalGood size), (otherPeer, point, fetchArrivalExtra size)])

-- | F1: a peer's reply settles the 'fixture''s body, whose transactions the
-- mempool holds, so the settle emits the body's and the closure's
-- acquisitions; the settling thread is cancelled once it emitted them. Then
-- another peer's reply with the same body arrives. The client should emit each
-- acquisition once, and the point should hold the body.
--
-- IOSimPOR runs this under every schedule it finds by reordering racing steps.
-- A cancel races with each step of the settling thread, so one schedule
-- delivers it right after the emission, before the state recording it is
-- installed, unless the settle masks it there. At a030e37fe such a cancel rolls
-- the point back to holding no body, so the second reply is written and both
-- are acquired again.
prop_cancelledDuringSettle :: Property
prop_cancelledDuringSettle =
  once $ exploreSimTrace id (exploreRaces *> cancelThenSettleAgain) $ \_ trace ->
    case traceResult False trace of
      Left exn -> counterexample (show exn) False
      Right (notes, held) ->
        counterexample "the acquisitions emitted, and whether the point held the body after the cancel" $
          (notes, held) === ([AcquiredBody point, AcquiredClosure point], True)
 where
  (point, _eb, _txs) = fixture

-- | F1: the run of 'prop_cancelledDuringSettle': the acquisitions, oldest first,
-- and whether the point held the body after the cancel.
cancelThenSettleAgain :: IOSim s ([Acquired], Bool)
cancelThenSettleAgain = do
  let (point, eb, txs) = fixture
      req = MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound
  (ctx0, notes) <- newContext
  let ctx = withMempool txs ctx0
  settling <- async (processLeiosBlock ctx peer req (serialiseEndorserBlock eb))
  atomically $ readTVar notes >>= check . (AcquiredBody point `elem`)
  -- Waits until the settling thread has ended.
  cancel settling
  held <- holdsBody point <$> readMVar (lfcOutstanding ctx)
  processLeiosBlock ctx otherPeer req (serialiseEndorserBlock eb)
  ns <- reverse <$> readTVarIO notes
  pure (ns, held)

-- | F1: whether the point holds its body.
holdsBody :: LeiosPoint -> LeiosOutstanding peer -> Bool
holdsBody point outstanding = case Map.lookup point (ebState outstanding) of
  Just (MkEbState _onset BodyAcquired{}) -> True
  _ -> False

-- | Two peers reply with the 'fixture''s transactions before either write
-- settles.
test_overlappingTxsReplies :: Assertion
test_overlappingTxsReplies = do
  let (point, eb, txs) = fixture
      closure = sum [fromIntegral (BS8.length (leiosTxBytes tx)) | tx <- txs]
  (hold, awaitHeld, release) <- newWriteHold
  (ctx0, notes, traces) <- withTraces newContext
  let ctx = ctx0{lfcWriter = holdingTxs hold (lfcWriter ctx0)}
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  req <- closureRequest ctx point
  withAsync (processLeiosBlockTxs ctx peer req (V.fromList txs)) $ \client ->
    withAsync (processLeiosBlockTxs ctx otherPeer req (V.fromList txs)) $ \otherClient -> do
      awaitHeld 2
      release
      wait client >> wait otherClient
  arrivals <- awaitArrivals txsArrivals traces 2
  [p | (p, _point, _bytes) <- arrivals] @?= [peer, otherPeer]
  let byPeer = [bytes | (_peer, _point, bytes) <- arrivals]
      needed = fetchArrivalGood closure
      redundant = fetchArrivalExtra closure
  assertBool
    ("the bytes were not needed once and redundant once: " <> show byPeer)
    (byPeer == [needed, redundant] || byPeer == [redundant, needed])
  readTVarIO notes >>= (@?= [AcquiredClosure point, AcquiredBody point])

-- | This writer, whose transaction writes are not done until this returns.
holdingTxs :: IO () -> LeiosDbWriter IO -> LeiosDbWriter IO
holdingTxs release writer =
  writer
    { writeTxs = \p txs -> do
        written <- writeTxs writer p txs
        pure $ Promise $ release >> await written
    }

test_txsForPrunedPoint :: Assertion
test_txsForPrunedPoint = do
  let (point, eb, txs) = fixture
      closure = sum [fromIntegral (BS8.length (leiosTxBytes tx)) | tx <- txs]
  (ctx, notes, traces) <- withTraces newContext
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  req <- closureRequest ctx point
  modifyMVar_ (lfcOutstanding ctx) $ pure . pruneOutstandingToImmTip (SlotNo 6)
  processLeiosBlockTxs ctx peer req (V.fromList txs)
  events <- readTVarIO traces
  txsArrivals events @?= [(peer, point, fetchArrivalEvicted closure)]

-- | An endorser block at a newer point than the 'fixture''s, referencing the
-- 'fixture''s second transaction and one of its own.
sharing :: (LeiosPoint, EndorserBlock, LeiosTx, LeiosTx)
sharing = (MkLeiosPoint (SlotNo 6) (endorserBlockHash eb), eb, shared, own)
 where
  shared = MkLeiosTx (BS8.pack "tx one")
  own = MkLeiosTx (BS8.pack "tx two")
  eb = endorserBlockFromTxBytes (fmap leiosTxBytes (shared :| [own]))

-- | The client acquires the 'fixture''s closure, then this runs, then the
-- client takes in the body of 'sharing' and fetches its closure, which a peer
-- serves with these transactions. The notifications, oldest first.
acquireSharing :: (LeiosFetchClientContext IO Int -> IO ()) -> [LeiosTx] -> IO [Acquired]
acquireSharing between sent = do
  let (point, eb, txs) = fixture
      (pointB, ebB, _shared, _own) = sharing
  (ctx, notes) <- newContext
  modifyMVar_ (lfcOutstanding ctx) $
    pure
      . focusElectionIfUnfocused (fixtureElection pointB) (pointEbHash pointB)
      . recordReferencedPoint pointB SNothing
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  closureRequest ctx point >>= \req -> processLeiosBlockTxs ctx peer req (V.fromList txs)
  _ <- awaitNotes notes 2
  between ctx
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest pointB (encodeEndorserBlockSize ebB) maxBound)
    (serialiseEndorserBlock ebB)
  _ <- awaitNotes notes 3
  closureRequest ctx pointB >>= \req -> processLeiosBlockTxs ctx peer req (V.fromList sent)
  awaitNotes notes 4

test_fillsFromAnotherPoint :: Assertion
test_fillsFromAnotherPoint = do
  let (point, _eb, _txs) = fixture
      (pointB, _ebB, _shared, own) = sharing
  acquireSharing (\_ctx -> pure ()) [own]
    >>= (@?= [AcquiredBody point, AcquiredClosure point, AcquiredBody pointB, AcquiredClosure pointB])

test_noFillsFromPrunedPoint :: Assertion
test_noFillsFromPrunedPoint = do
  let (point, _eb, _txs) = fixture
      (pointB, _ebB, shared, own) = sharing
  acquireSharing (\ctx -> evictOlderThan (lfcTxCache ctx) (pointSlotNo pointB)) [shared, own]
    >>= (@?= [AcquiredBody point, AcquiredClosure point, AcquiredBody pointB, AcquiredClosure pointB])

-- | The context, its notifications, and its traces, newest first.
withTraces ::
  IO (LeiosFetchClientContext IO Int, StrictTVar IO [Acquired]) ->
  IO
    ( LeiosFetchClientContext IO Int
    , StrictTVar IO [Acquired]
    , StrictTVar IO [TraceLeiosFetchClientEvent Int]
    )
withTraces mk = do
  (ctx, notes) <- mk
  traces <- newTVarIO []
  pure (ctx{lfcTracer = mkTracer $ atomically . modifyTVar traces . (:)}, notes, traces)

-- | Wait until this many of these arrivals are traced, and return them,
-- ordered by peer.
awaitArrivals ::
  ([TraceLeiosFetchClientEvent Int] -> [(Int, LeiosPoint, FetchArrivalBytes)]) ->
  StrictTVar IO [TraceLeiosFetchClientEvent Int] ->
  Int ->
  IO [(Int, LeiosPoint, FetchArrivalBytes)]
awaitArrivals select traces n =
  Timeout.timeout
    5000000
    ( atomically $ do
        arrivals <- select <$> readTVar traces
        sortOn (\(p, _pt, _bytes) -> p) arrivals <$ check (length arrivals >= n)
    )
    >>= maybe (assertFailure "timed out waiting for arrivals") pure

blockArrivals
  , txsArrivals ::
    [TraceLeiosFetchClientEvent Int] -> [(Int, LeiosPoint, FetchArrivalBytes)]
blockArrivals events = [(p, pt, bytes) | TraceLeiosFetchClientBlockArrived p pt bytes <- events]
txsArrivals events = [(p, pt, bytes) | TraceLeiosFetchClientTxsArrived p pt bytes <- events]

-- | A peer sends the 'fixture''s body, the node asks it for the closure, and
-- the node's own forge acquires the same endorser block at that point before
-- the peer's txs arrive.
test_txsAfterForged :: Assertion
test_txsAfterForged = do
  let (point, eb, txs) = fixture
      closure = sum [fromIntegral (BS8.length (leiosTxBytes tx)) | tx <- txs]
  (ctx, notes, traces) <- withTraces newContext
  processLeiosBlock
    ctx
    peer
    (MkLeiosBlockRequest point (encodeEndorserBlockSize eb) maxBound)
    (serialiseEndorserBlock eb)
  awaitNotes notes 1 >>= (@?= [AcquiredBody point])
  req <- closureRequest ctx point
  acquireForgedEb ctx (fixtureElection point) fixtureForged
  processLeiosBlockTxs ctx peer req (V.fromList txs)
  awaitArrivals txsArrivals traces 1 >>= (@?= [(peer, point, fetchArrivalExtra closure)])
  reverse <$> readTVarIO notes >>= (@?= [AcquiredBody point, AcquiredClosure point])

-- | The 'fixture''s endorser block, as the node's own forge produces it.
fixtureForged :: ForgedEndorserBlock
fixtureForged = forgeLeiosEb minBound (fmap leiosTxBytes fixtureTxs)

-- | The election announcing the endorser block at this point.
fixtureElection :: LeiosPoint -> ElectionId
fixtureElection point = ElectionId (pointSlotNo point) electee
