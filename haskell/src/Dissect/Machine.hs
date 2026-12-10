{-# LANGUAGE ScopedTypeVariables, FlexibleContexts #-}
-- | The machine on cells (Lean `Machine.lean`, `Undo.lean`). Moves act on labellings by
-- single-position updates (the face maps); the result is re-read through the family, which
-- always succeeds (the moves stay inside @Cell@).
module Dissect.Machine
  ( Move (..), next, start, terminate, unstart, undo, plug
  , cfgToCel, celToCfg, disToCel, celToDis
  , reachable, frozenConfigs
  ) where

import Data.Foldable (toList)
import Data.Maybe (fromMaybe, mapMaybe)
import Data.Void (Void)
import qualified Data.Set as Set
import Dissect.Core
import Dissect.Cell
import Dissect.Config
import Dissect.Diss

-- | an enabled move at position @i@: start a pending position (its payload, and the cell
-- once given the active payload), or terminate an active one (its payload, the cell once
-- given the done payload, and the cell with the active payload replaced)
data Move f d a p
  = Start Int p (a -> Cel f d a p)
  | Finish Int a (d -> Cel f d a p) (a -> Cel f d a p)

reread :: CellF f => f (Prog d a p) -> Cel f d a p
reread = fromMaybe (error "Dissect.Machine: left the cells") . fromC

enabledAt :: Positions f => f x -> Int -> [x] -> (x -> Bool) -> Bool
enabledAt l i ls done = and [done (ls !! k) | (k, j) <- order l, j == i]

-- | the enabled moves of a cell (McBride's single @right@ becomes a choice)
next :: CellF f => Cel f d a p -> [Move f d a p]
next c = concat (zipWith mv [0 ..] ls)
  where
    l = toC c
    ls = toList l
    mv i (Pend p) | enabledAt l i ls isDone = [Start i p (\a -> reread (setAt i (Act a) l))]
    mv i (Act a) = [Finish i a (\d -> reread (setAt i (Done d) l)) (\a' -> reread (setAt i (Act a') l))]
    mv _ _ = []

-- | start position @i@ (pending, enabled) with active payload @a@
start :: CellF f => Int -> a -> Cel f d a p -> Maybe (Cel f d a p)
start i a c = case drop i (toList l) of
  Pend _ : _ | enabledAt l i (toList l) isDone -> Just (reread (setAt i (Act a) l))
  _ -> Nothing
  where l = toC c

-- | the face δ¹: terminate an active position
terminate :: CellF f => Int -> d -> Cel f d a p -> Maybe (Cel f d a p)
terminate i d c = case drop i (toList (toC c)) of
  Act _ : _ -> Just (reread (setAt i (Done d) (toC c)))
  _ -> Nothing

-- | the face δ⁰: unstart an active position
unstart :: CellF f => Int -> p -> Cel f d a p -> Maybe (Cel f d a p)
unstart i p c = case drop i (toList (toC c)) of
  Act _ : _ -> Just (reread (setAt i (Pend p) (toC c)))
  _ -> Nothing

-- | causal-consistent undo of a done position: allowed when nothing above it is started
undo :: CellF f => Int -> a -> Cel f d a p -> Maybe (Cel f d a p)
undo i a c = case drop i ls of
  Done _ : _ | and [isPend (ls !! j) | (k, j) <- order l, k == i] -> Just (reread (setAt i (Act a) l))
  _ -> Nothing
  where l = toC c
        ls = toList l

-- | McBride's @plug@: fill the focus of a dissection with a done value
plug :: DisF f => Dis f d a p -> d -> Cfg f d p
plug x d = fromMaybe (error "plug") (fromF (fmap fill' (toD x)))
  where fill' (Act _) = Done d
        fill' (Done e) = Done e
        fill' (Pend p) = Pend p

-- | `cellConfig`: configurations are the cells with no active position
cfgToCel :: (CfgF f, CellF f) => Cfg f d p -> Cel f d Void p
cfgToCel = reread . toF

celToCfg :: (CfgF f, CellF f) => Cel f d Void p -> Cfg f d p
celToCfg = fromMaybe (error "celToCfg") . fromF . toC

-- | `cellDiss`: dissections are the cells with exactly one active position
disToCel :: (DisF f, CellF f) => Dis f d a p -> Cel f d a p
disToCel = reread . toD

celToDis :: (DisF f, CellF f) => Cel f d a p -> Maybe (Dis f d a p)
celToDis = fromD . toC

-- | labellings reachable from a cell, with unit payloads, holes (positions in @hs@) frozen
reachable :: (CellF f, Ord (f (Prog () () ()))) => [Int] -> Cel f () () () -> Set.Set (f (Prog () () ()))
reachable hs c0 = go (Set.singleton (toC c0)) [c0]
  where
    go seen [] = seen
    go seen (c : rest) =
      let new = [c' | c' <- mapMaybe succOf (next c), not (Set.member (toC c') seen)]
          seen' = foldr (Set.insert . toC) seen new
      in go seen' (new ++ rest)
    succOf (Start i _ k) | i `elem` hs = Nothing
                         | otherwise = Just (k ())
    succOf (Finish _ _ k _) = Just (k ())

-- | reachable labellings with nothing active (configurations)
frozenConfigs :: (CellF f, Ord (f (Prog () () ()))) => [Int] -> Cel f () () () -> Int
frozenConfigs hs c0 = Set.size (Set.filter (not . any isAct) (reachable hs c0))
