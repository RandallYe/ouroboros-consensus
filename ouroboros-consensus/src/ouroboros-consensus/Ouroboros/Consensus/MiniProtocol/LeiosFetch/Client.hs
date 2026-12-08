{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | The downstream side of LeiosFetch.
module Ouroboros.Consensus.MiniProtocol.LeiosFetch.Client
  ( LeiosFetchClientPeerPipelined
  , SomeLeiosFetchJob (..)
  , leiosFetchClientPeerPipelined
  , toLeiosFetchClientPeerPipelined
  ) where

import Control.Monad.Class.MonadSTM (MonadSTM (STM, atomically, orElse), check)
import Data.Functor ((<&>))
import GHC.Generics (Generic)
import Network.TypedProtocol.Codec (PeerRole (..), StateTokenI)
import Network.TypedProtocol.Core
  ( IsPipelined (..)
  , N (..)
  , Nat (..)
  , ReflRelativeAgency (..)
  , natToInt
  )
import Network.TypedProtocol.Peer
  ( Peer (..)
  , PeerPipelined (..)
  , Receiver (..)
  )
import NoThunks.Class (NoThunks)
import Ouroboros.Consensus.MiniProtocol.LeiosFetch.Type
  ( LeiosFetch (..)
  , Message (..)
  )
import Ouroboros.Consensus.Util.NormalForm.StrictTVar
  ( StrictTVar
  , modifyTVar
  , newTVarIO
  , readTVar
  , readTVarIO
  , writeTVar
  )

-- | A request to send, and what to do with its reply.
data SomeLeiosFetchJob point eb tx m
  = forall st'.
    StateTokenI (StBusy st') =>
    MkSomeLeiosFetchJob
      (Message (LeiosFetch point eb tx) StIdle (StBusy st'))
      (Message (LeiosFetch point eb tx) (StBusy st') StIdle -> m ())
  | -- | A job settled only once the client is about to send it: the job this
    -- gives then is sent, and none if it gives none. The client runs it after
    -- taking it, with room in the pipe, right before its last check of the stop
    -- signal; it should not block for long, since the client does not see the
    -- stop signal meanwhile.
    MkDeferredLeiosFetchJob (m (Maybe (SomeLeiosFetchJob point eb tx m)))

type LeiosFetchClientPeerPipelined point eb tx m a =
  PeerPipelined (LeiosFetch point eb tx) AsClient StIdle m a

toLeiosFetchClientPeerPipelined ::
  Peer (LeiosFetch point eb tx) AsClient (Pipelined Z C) StIdle m a ->
  LeiosFetchClientPeerPipelined point eb tx m a
toLeiosFetchClientPeerPipelined = PeerPipelined

data C = MkC

data WhetherDraining = AlreadyDraining | NotYetDraining
  deriving stock Generic
  deriving anyclass NoThunks

-- | A client that sends each job's request as soon as it has one, leaving at
-- most @depth@ outstanding, and hands each reply to its job. Once told to
-- stop, it ignores the replies that arrive afterwards, but one already being
-- handled is not interrupted. Then it sends 'MsgDone'.
--
-- If it could both stop and send a job, it stops. It never waits for the peer
-- where it would not see the stop signal: at @depth@ it takes no job, and waits
-- for the stop signal or for a reply that has already been handled; and it
-- checks the stop signal again right before it sends a job it has taken. A job taken but
-- not sent is dropped, so whoever assigned it must release it otherwise, as the
-- node does when the peer unregisters
-- ('Ouroboros.Consensus.MiniProtocol.LeiosFetch.Kernel.withLeiosFetchPeer').
leiosFetchClientPeerPipelined ::
  forall m point eb tx a.
  MonadSTM m =>
  -- | the most requests to leave outstanding at once
  Int ->
  -- | blocks until the client should stop
  STM m a ->
  -- | blocks until there is a next job
  STM m (SomeLeiosFetchJob point eb tx m) ->
  Peer (LeiosFetch point eb tx) AsClient (Pipelined Z C) StIdle m a
leiosFetchClientPeerPipelined depth awaitStop awaitJob =
  Effect $ do
    stop <- newTVarIO NotYetDraining
    arrived <- newTVarIO 0
    pure $ go1 stop arrived Zero
 where
  next :: m (Either a (SomeLeiosFetchJob point eb tx m))
  next = atomically $ (Left <$> awaitStop) `orElse` (Right <$> awaitJob)

  go1 ::
    StrictTVar m WhetherDraining ->
    StrictTVar m Int ->
    Nat n ->
    Peer (LeiosFetch point eb tx) AsClient (Pipelined n C) StIdle m a
  go1 stop arrived !n = case n of
    Zero -> Effect $ next <&> go2 stop arrived n
    Succ m
      -- Collecting a reply only takes what the receiver has already handled, so
      -- each one ready is collected before blocking for what to do next.
      | natToInt n < depth ->
          Collect (Just $ Effect $ next <&> go2 stop arrived n) (collected arrived $ go1 stop arrived m)
      -- At the limit, wait for a reply rather than adding to the pipe. Sending
      -- anyway is what an unbounded client does, and a server that bounds what
      -- it will accept outstanding would drop the connection over it.
      --
      -- 'Collect' would not see the stop signal while it blocks, so it waits
      -- here until a reply has been handled, and then blocks only ephemerally.
      | otherwise ->
          Effect $
            atomically ((Left <$> awaitStop) `orElse` (Right <$> awaitHandled arrived)) <&> \case
              Left x -> drain stop x n
              Right () -> Collect Nothing (collected arrived $ go1 stop arrived m)

  go2 ::
    StrictTVar m WhetherDraining ->
    StrictTVar m Int ->
    Nat n ->
    Either a (SomeLeiosFetchJob point eb tx m) ->
    Peer (LeiosFetch point eb tx) AsClient (Pipelined n C) StIdle m a
  go2 stop arrived !n = \case
    Left x -> drain stop x n
    -- Below the limit, since 'go1' takes no job at it.
    Right job ->
      case n of
        Zero -> send stop arrived n job
        Succ m ->
          Collect
            (Just $ send stop arrived n job)
            (collected arrived $ send stop arrived m job)

  -- Checks the stop signal last, right before the request goes out, so that a
  -- job taken before the client was told to stop is not sent after.
  send ::
    StrictTVar m WhetherDraining ->
    StrictTVar m Int ->
    Nat n ->
    SomeLeiosFetchJob point eb tx m ->
    Peer (LeiosFetch point eb tx) AsClient (Pipelined n C) StIdle m a
  send stop arrived !n (MkDeferredLeiosFetchJob settle) =
    Effect $ settle <&> maybe (go1 stop arrived n) (send stop arrived n)
  send stop arrived !n (MkSomeLeiosFetchJob req k) =
    Effect $
      atomically ((Just <$> awaitStop) `orElse` pure Nothing) <&> \case
        Just x -> drain stop x n
        Nothing ->
          YieldPipelined
            ReflClientAgency
            req
            (receiver stop arrived k)
            (go1 stop arrived $ Succ n)

  -- Ignore the replies still outstanding, then send 'MsgDone'.
  drain ::
    StrictTVar m WhetherDraining ->
    a ->
    Nat n ->
    Peer (LeiosFetch point eb tx) AsClient (Pipelined n C) StIdle m a
  drain stop x n = Effect $ do
    atomically $ writeTVar stop AlreadyDraining
    pure $ drainThePipe x n

  -- Blocks until the receiver has handled a reply not collected yet.
  awaitHandled :: StrictTVar m Int -> STM m ()
  awaitHandled arrived = readTVar arrived >>= check . (> 0)

  -- Decrement the count of handled replies not collected yet, then continue
  -- with @k@.
  collected ::
    StrictTVar m Int ->
    Peer (LeiosFetch point eb tx) AsClient (Pipelined n C) StIdle m a ->
    C ->
    Peer (LeiosFetch point eb tx) AsClient (Pipelined n C) StIdle m a
  collected arrived k MkC = Effect $ k <$ atomically (modifyTVar arrived (subtract 1))

  receiver ::
    StateTokenI (StBusy st') =>
    StrictTVar m WhetherDraining ->
    StrictTVar m Int ->
    (Message (LeiosFetch point eb tx) (StBusy st') StIdle -> m ()) ->
    Receiver (LeiosFetch point eb tx) AsClient (StBusy st') StIdle m C
  receiver stop arrived k =
    ReceiverAwait ReflServerAgency $ \msg -> case msg of
      MsgLeiosBlock{} -> handler stop arrived k msg
      MsgLeiosBlockTxs{} -> handler stop arrived k msg

  handler ::
    StrictTVar m WhetherDraining ->
    StrictTVar m Int ->
    (msg -> m ()) ->
    msg ->
    Receiver (LeiosFetch point eb tx) AsClient StIdle StIdle m C
  handler stop arrived k x = ReceiverEffect $ do
    readTVarIO stop >>= \case
      AlreadyDraining -> pure ()
      NotYetDraining -> k x
    -- Counted once handled, so that collecting it does not block.
    atomically $ modifyTVar arrived (+ 1)
    pure $ ReceiverDone MkC

  drainThePipe :: a -> Nat n -> Peer (LeiosFetch point eb tx) AsClient (Pipelined n C) StIdle m a
  drainThePipe x = \case
    Zero ->
      Yield ReflClientAgency MsgDone $
        Done ReflNobodyAgency x
    Succ m ->
      Collect
        Nothing
        (\MkC -> drainThePipe x m)
