-- Count a complete linked word using only counts of refined interleavings.
-- From haskell/: runghc -isrc app/RecoverST.hs
-- Left a starts label a. Right i finishes the i-th active start (zero based),
-- exactly as in Dissect.Straighten.pstWords. Stage numbers are one based.
module Main (main, recover, probe, interleavings) where

import Control.Monad (foldM, guard, unless)
import qualified Data.List as List
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Dissect.Straighten (Program(..), program, pstWords)

type Linked = [Either Int Int]
type Stages = [(Int,Int)]
type Counters = [(Int,Int)]

-- Finish order gives each occurrence a waiting level. Use the declared
-- multiplicity bound m even when a particular label is less frequent.
probe :: Int -> Linked -> Maybe Stages
probe m w = do
  guard (m >= 1)
  (pending, _, heights, endpoints) <- foldM mark ([], M.empty, M.empty, []) (zip [0 :: Int ..] w)
  guard (null pending)
  let emit (start, i, a) =
        let h = heights M.! i
        in [(a,j) | j <- if start then [1..h] else [h+1..m+1]]
  pure (concatMap emit (reverse endpoints))
  where
    mark (open, ranks, hs, acc) (i, Left a) =
      Just (open ++ [(i,a)], ranks, hs, (True,i,a):acc)
    mark (open, ranks, hs, acc) (_, Right k) = do
      guard (k >= 0)
      let (before,rest) = splitAt k open
      (i,a):after <- Just rest
      let j = 1 + M.findWithDefault 0 a ranks
      guard (j <= m)
      pure (before ++ after, M.insert a j ranks, M.insert i (m+1-j) hs, (False,i,a):acc)

-- Route the stage word without consulting the original program.
-- A state consists of the active counters in start order and a reversed log.
routings :: Int -> Stages -> M.Map Linked Integer
routings m us = M.fromListWith (+)
  [(reverse w,n) | (([],w),n) <- M.toList (List.foldl' step (M.singleton ([],[]) 1) us)]
  where
    step states u = M.fromListWith (+)
      [(t,n) | (s,n) <- M.toList states, t <- advance s u]
    advance :: (Counters,Linked) -> (Int,Int) -> [(Counters,Linked)]
    advance (xs,w) (a,1) = [(xs ++ [(a,1)],Left a:w)]
    advance (xs,w) (a,i) =
      [ if i == m+1 then (pre ++ post,Right k:w) else (pre ++ [(a,i)] ++ post,w)
      | (k,x) <- zip [0..] xs, x == (a,i-1)
      , let pre = take k xs; post = drop (k+1) xs ]

-- Triangular substitution with a cache local to one query. The oracle may
-- be signed. Nothing denotes a malformed linked word or insufficient bound.
recover :: Int -> (Stages -> Integer) -> Linked -> Maybe Integer
recover m count word = fst <$> solve M.empty word
  where
    solve cache w = case M.lookup w cache of
      Just x  -> Just (x,cache)
      Nothing -> do
        u <- probe m w
        let row = routings m u
        guard (M.lookup w row == Just 1)
        (answer,cache') <- foldM subtractEarlier (count u,cache) (M.toList (M.delete w row))
        pure (answer,M.insert w answer cache')
    subtractEarlier (total,cache) (v,coefficient) = do
      (x,cache') <- solve cache v
      pure (total - coefficient*x,cache')

-- An independent oracle for a given program. A stage word is consumed
-- from left to right, merging prefixes with identical progress vectors.
interleavings :: Int -> Program -> Stages -> Integer
interleavings m (Program ls rel) us =
  M.findWithDefault 0 (replicate (length ls) (m+1)) final
  where
    final = List.foldl' step (M.singleton (replicate (length ls) 0) 1) us
    step states (a,i) = M.fromListWith (+)
      [(take j levels ++ [i] ++ drop (j+1) levels, n)
      | (levels,n) <- M.toList states
      , (j,(label,h)) <- zip [0..] (zip ls levels)
      , label == a, i == h+1, i <= m+1
      , h > 0 || all (\(x,y) -> y /= j || levels !! x == m+1) (S.toList rel)]

-- Two computations of each specified count. Only this demonstration
-- consults the linked-word semantics to check the reconstruction.
main :: IO ()
main = do
  let a = Left 0
      c = Left 1
      b = Left 2
      two = program [0,0] []
      threads = program [0,2,1,0] [(0,1),(2,3)]
      check name m p w expected = do
        let count = interleavings m p
            actual = recover m count w
            direct = M.findWithDefault 0 w (pstWords p)
        unless (actual == Just expected && direct == expected) (fail name)
        putStrLn (name ++ "  probe count = " ++ maybe "invalid" (show . count) (probe m w)
                  ++ "  recovered = " ++ show expected)
  check "FIFO" 2 two [a,a,Right 0,Right 0] 2
  check "nested" 2 two [a,a,Right 1,Right 0] 2
  check "two threads, feasible" 2 threads [a,c,Right 1,a,Right 0,b,Right 1,Right 0] 1
  check "two threads, infeasible" 2 threads [a,c,Right 1,a,Right 1,b,Right 1,Right 0] 0
  check "three nested" 3 (program [0,0,0] []) [a,a,a,Right 2,Right 1,Right 0] 6
  unless (probe 1 [a,a,Right 1,Right 0] == Nothing && probe 2 [a] == Nothing)
    (fail "expected invalid probe")
