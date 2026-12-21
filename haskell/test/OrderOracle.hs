-- A reference model for arbitrary finite DAGs. Keys are occurrences.
-- Only base and containers. No Dissect machine code is imported here.
module OrderOracle where

import Data.Bits (bit)
import qualified Data.List as L
import Data.List (subsequences)
import qualified Data.Map.Strict as M
import qualified Data.Set as S

type Order k = M.Map k (S.Set k)

order :: Ord k => [k] -> [(k,k)] -> Order k
order ks es = L.foldl' close base ks
  where
    base = M.fromList [(k,S.fromList [a | (a,b) <- es, b == k]) | k <- ks]
    close m k = M.map (\ps -> if S.member k ps then S.union ps (m M.! k) else ps) m

residual :: Ord k => Order k -> S.Set k -> Order k
residual p d = M.map (\xs -> S.difference xs d) (M.withoutKeys p d)

enabled :: Ord k => Order k -> S.Set k -> [k]
enabled p = M.keys . M.filter S.null . residual p

data Phase = Start | Finish deriving (Eq,Ord,Show)
split :: Ord k => Order k -> Order (k,Phase)
split p = M.fromList [((x,t),prior x t ps) | (x,ps) <- M.toList p, t <- [Start,Finish]]
  where
    prior x t ps = S.fromList ([(y,u) | y <- S.toList ps, u <- [Start,Finish]]
                             ++ [(x,Start) | t == Finish])

-- One frontier per rank. Each path to an ideal extends once per enabled key.
frontiers :: Ord k => Order k -> [M.Map (S.Set k) Integer]
frontiers p = take (M.size p + 1) (iterate next (M.singleton S.empty 1))
  where next m = M.fromListWith (+)
          [(S.insert i d,n) | (d,n) <- M.toList m, i <- enabled p d]

extensions :: Ord k => Order k -> Integer
extensions p = M.findWithDefault 0 (M.keysSet p) (last (frontiers p))

type Profile = [Int]
type Gamma = M.Map Profile Integer

rounds :: Ord k => Order k -> Gamma
rounds p
  | M.null p = M.singleton [] 1
  | otherwise = M.unionsWith (+)
      [M.mapKeys (length xs :) (rounds (residual p (S.fromList xs)))
        | xs <- subsequences (enabled p S.empty), not (null xs)]

compositions :: Int -> [Profile]
compositions 0 = [[]]
compositions n = [k:xs | k <- [1..n], xs <- compositions (n-k)]

-- Second computation, from sequential extensions with breaks. Every legal
-- block admits all its permutations independently.
byBreaks :: Ord k => Order k -> Gamma
byBreaks p = M.fromList [(a,count a) | a <- compositions (M.size p)]
  where
    runs m | M.null m = [[]]
           | otherwise = [i:is | i <- enabled m S.empty, is <- runs (residual m (S.singleton i))]
    ls = runs p
    legal [] xs = null xs
    legal (i:is) xs = all (\x -> S.disjoint (p M.! x) keys) ys && legal is zs
      where (ys,zs) = splitAt i xs
            keys = S.fromList ys
    count a = case sum [1 | xs <- ls, legal a xs] `quotRem` product [product [1..toInteger i] | i <- a] of
      (n,0) -> n
      _ -> error "nonintegral profile coefficient"

p7, q7, n4, p4, q4 :: Order Int
p7 = order [0..6] [(0,2),(0,3),(1,4),(2,5),(3,5),(1,5),(0,6),(4,6)]
q7 = order [0..6] [(0,2),(0,3),(1,4),(3,5),(1,5),(2,6),(4,6)]
n4 = order [0..3] [(0,2),(1,2),(1,3)]
p4 = order [0..3] [(0,1),(2,3)]
q4 = order [0..3] [(0,3),(1,3),(2,3)]

root :: Order Int -> Order Int
root p = M.insert (M.size p) (M.keysSet p) p

masks :: Order Int -> [Integer]
masks = map (sum . map bit . S.toList) . M.elems

refinementChecks :: [(String,Bool,String)]
refinementChecks =
  [("local tests retain square tops and multiplicities", localExamples, "")
  ,("N order and four-event refinement", extensions n4 == 5 && counts [p4,q4] == [(6,70),(6,90)], show (counts [p4,q4]))
  ,("closure from edges", masks p7 == [0,0,1,1,2,15,19] && masks q7 == [0,0,1,1,2,11,23], show (masks p7,masks q7))
  ,("all strict profiles by two methods", bp == bq && M.size bp == 64 && M.size gp == 31
       && gp == M.filter (>0) bp && gq == M.filter (>0) bq, "64 compositions, 31 nonzero")
  ,("split ideal DP", counts [p7,q7] == expected, show (counts [p7,q7]))
  ,("common final application", counts [root p7,root q7] == expected &&
       all (\p -> rounds (root p) == M.mapKeys (++[1]) gp) [p7,q7], show expected)]
  where
    counts = map (\p -> (extensions p,extensions (split p)))
    expected = [(66,17430),(66,18214)]
    bp = byBreaks p7
    bq = byBreaks q7
    gp = rounds p7
    gq = rounds q7

-- Predecessor sets exclude the bottom, common to every state below.
-- The top of a four-element square has exactly two incomparable predecessors.
localExamples :: Bool
localExamples =
  all (\s -> L.sort (map project (covers paths s)) == covers square (project s)) [0..4]
  && tops paths == [] && tops square == [3] && tops double == [3,4]
  && S.fromList (map project (tops double)) == S.fromList (tops square)
  && map project (tops double) /= tops square
  && S.fromList (map (const 1) (covers paths 0)) == S.singleton (1 :: Int)
  && map (const 1) (covers paths 0) /= [1 :: Int]
  where
    paths, square, double :: Order Int
    paths = order [1..4] [(1,3),(2,4)]
    square = order [1..3] [(1,3),(2,3)]
    double = order [1..4] [(1,3),(2,3),(1,4),(2,4)]
    project = min 3
    covers p s = [x | (x,ps) <- M.toList p, if s == 0 then S.null ps
                    else S.member s ps && all (\i -> S.notMember s (p M.! i)) (S.toList ps)]
    tops p = [x | (x,ps) <- M.toList p, S.size ps == 2, all (S.null . (p M.!)) (S.toList ps)]
