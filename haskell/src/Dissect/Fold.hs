{-# LANGUAGE LambdaCase, FlexibleContexts, UndecidableInstances #-}
-- | Folds. 'tcata' is McBride's tail-recursive catamorphism (POPL 2008, §4) built on our
-- 'Dis' family; it needs a parallel-free functor (a total order, one enabled focus).
-- 'pcata' runs the cell machine: its state is a tree of cells — a node in progress holds a
-- cell whose done positions carry child results, active positions carry child states, and
-- pending positions carry unexplored subtrees (the nested-state theorem, Lean `nestedT`).
-- A node whose cell is all done takes its root step (the algebra).
module Dissect.Fold
  ( Mu (..), cata, St (..), initial, Steps, steps, stepsM
  , pcata, pcataWith, pcataTrace, runSt, runM
  , tcata, tcataTrace, render
  ) where

import Data.Foldable (toList)
import Data.List (findIndex)
import Data.Maybe (fromMaybe)
import Dissect.Core
import Dissect.Cell
import Dissect.Config ()
import Dissect.Diss
import Dissect.Machine

newtype Mu f = In (f (Mu f))

cata :: Functor f => (f v -> v) -> Mu f -> v
cata alg (In x) = alg (fmap (cata alg) x)

-- | the state of a fold in progress: a tree of cells
newtype St f v = St (Cel f v (St f v) (Mu f))

initial :: CellF f => Mu f -> St f v
initial (In x) = St (fromMaybe (error "initial") (fromC (fmap Pend x)))

-- | the possible single steps: a completed value or a next state, with the node results
-- produced by the step (at most one)
type Steps f v = [(Either v (St f v), [v])]

steps :: CellF f => (f v -> v) -> St f v -> Steps f v
steps alg (St c) = case allDone (toC c) of
  Just fv -> let v = alg fv in [(Left v, [v])]
  Nothing -> concatMap mv (next c)
  where
    mv (Start _ t k) = [(Right (St (k (initial t))), [])]
    mv (Finish _ child fin upd) = [(Right (St (either fin upd r)), evs) | (r, evs) <- steps alg child]

-- | the same with a hook deciding whether a pending subtree may start (`Nothing`: a frozen hole)
stepsM :: (Monad m, CellF f) => (Mu f -> m (Maybe (Mu f))) -> (f v -> v) -> St f v -> m (Steps f v)
stepsM ready alg (St c) = case allDone (toC c) of
  Just fv -> let v = alg fv in pure [(Left v, [v])]
  Nothing -> concat <$> mapM mv (next c)
  where
    mv (Start _ t k) = ready t >>= \case
      Nothing -> pure []
      Just t' -> pure [(Right (St (k (initial t'))), [])]
    mv (Finish _ child fin upd) = do
      ss <- stepsM ready alg child
      pure [(Right (St (either fin upd r)), evs) | (r, evs) <- ss]

-- | run with a scheduler (step number, number of choices ↦ choice) to completion
runSt :: CellF f => (Int -> Int -> Int) -> (f v -> v) -> St f v -> (v, [v])
runSt sched alg = go 0 []
  where
    go n acc s = case steps alg s of
      [] -> error "runSt: stuck"
      xs -> case xs !! (sched n (length xs) `mod` length xs) of
        (Left v, evs) -> (v, reverse acc ++ evs)
        (Right s', evs) -> go (n + 1) (reverse evs ++ acc) s'

pcataWith :: CellF f => (Int -> Int -> Int) -> (f v -> v) -> Mu f -> v
pcataWith sched alg = fst . runSt sched alg . initial

-- | the leftmost scheduler
pcata :: CellF f => (f v -> v) -> Mu f -> v
pcata = pcataWith (\_ _ -> 0)

-- | node results in completion order (leftmost scheduler)
pcataTrace :: CellF f => (f v -> v) -> Mu f -> [v]
pcataTrace alg = snd . runSt (\_ _ -> 0) alg . initial

-- | run in a monad for at most @k@ steps: the value, or a checkpoint (blocked or out of steps);
-- also the number of steps taken
runM :: (Monad m, CellF f) => (Int -> Int -> Int) -> (Mu f -> m (Maybe (Mu f))) -> (f v -> v)
     -> Int -> St f v -> m (Either (St f v) v, Int)
runM sched ready alg k = go 0
  where
    go n s | n >= k = pure (Left s, n)
    go n s = stepsM ready alg s >>= \case
      [] -> pure (Left s, n)
      xs -> case xs !! (sched n (length xs) `mod` length xs) of
        (Left v, _) -> pure (Right v, n + 1)
        (Right s', _) -> go (n + 1) s'

---------------------------------------------------------------------------------------------
-- McBride's tcata, on dissections with a unit focus

right :: DisF f => Either (f j) (Dis f c () j, c) -> Either (j, Dis f c () j) (f c)
right x = case findIndex isPend ls of
    Nothing -> Right (fromMaybe (error "right") (allDone l))
    Just i -> case ls !! i of
      Pend j -> Left (j, fromMaybe (error "right: not parallel-free") (fromD (setAt i (Act ()) l)))
      _ -> error "right"
  where
    l = case x of
      Left fj -> fmap Pend fj
      Right (dz, c) -> fmap (\case Act _ -> Done c; Done e -> Done e; Pend p -> Pend p) (toD dz)
    ls = toList l

tcataTrace :: DisF f => (f v -> v) -> Mu f -> (v, [v])
tcataTrace alg t0 = load t0 [] []
  where
    load (In x) stk acc = next' (right (Left x)) stk acc
    next' (Left (t, dz)) stk acc = load t (dz : stk) acc
    next' (Right fv) stk acc = let v = alg fv in unload v stk (v : acc)
    unload v (dz : stk) acc = next' (right (Right (dz, v))) stk acc
    unload v [] acc = (v, reverse acc)

tcata :: DisF f => (f v -> v) -> Mu f -> v
tcata alg = fst . tcataTrace alg

-- | a checkpoint, printed: done results, active subtrees (recursively), pending subtrees
render :: CellF f => (v -> String) -> St f v -> String
render sh (St c) = "[" ++ unwords (map one (toList (toC c))) ++ "]"
  where
    one (Done v) = "D:" ++ sh v
    one (Act s) = "A" ++ render sh s
    one (Pend _) = "P"
