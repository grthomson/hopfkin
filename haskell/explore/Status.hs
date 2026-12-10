-- | Δ9 C2: which status structures compose? A status structure is a set S = {0..m-1} with an
-- allowed-pairs relation R; the states of a finite order P are the maps f : P → S with
-- x < y ⇒ R (f x) (f y). For every R on 2 and 3 statuses and every total order on S, check on all
-- pairs of labelled posets with 1..3 elements (23 posets, 529 pairs):
--   (i)  M_{P;Q} = M_P · R · M_Q, with M_P(s,t) = #states with earliest status s, latest t;
--   (ii) M_{P∥Q} = the min–max convolution of M_P and M_Q;
-- and compare (i) with the criterion "R is monotone": R s t, s' ≤ s, t ≤ t' ⇒ R s' t'.
-- Standalone: ghc -O2 Status.hs (base and containers only).
module Main (main) where

import Data.List (permutations, nub, sort)
import qualified Data.Map.Strict as Map

type Rel = [(Int, Int)]

-- | labelled strict orders on 0..n-1
posets :: Int -> [Rel]
posets n = [r | r <- subsetsOf [(i, j) | i <- [0 .. n - 1], j <- [0 .. n - 1], i /= j], strict r]
  where
    subsetsOf [] = [[]]
    subsetsOf (x : xs) = let s = subsetsOf xs in s ++ map (x :) s
    strict r = and [(i, k) `elem` r | (i, j) <- r, (j', k) <- r, j == j'] && and [(j, i) `notElem` r | (i, j) <- r]


-- | one labelled order per isomorphism class (counts are invariant under relabelling, so the
-- 64 pairs of classes cover the 529 labelled pairs)
allPosets :: [(Int, Rel)]
allPosets = nub [(n, canonP n r) | n <- [1 .. 3], r <- posets n]
  where canonP n r = minimum [sort [(p !! i, p !! j) | (i, j) <- r] | p <- permutations [0 .. n - 1]]

homs :: Int -> (Int -> Int -> Bool) -> (Int, Rel) -> [[Int]]
homs m ok (n, r) = [f | f <- sequence (replicate n [0 .. m - 1]), and [ok (f !! i) (f !! j) | (i, j) <- r]]

-- | M_P from its states; `rk` ranks statuses (the total order)
mat :: [Int] -> [[Int]] -> Map.Map (Int, Int) Int
mat rk hs = Map.fromListWith (+) [((minimum ks, maximum ks), 1) | f <- hs, let ks = map (rk !!) f]
at :: Map.Map (Int, Int) Int -> Int -> Int -> Int
at mp s t = Map.findWithDefault 0 (s, t) mp

seqP, parP :: (Int, Rel) -> (Int, Rel) -> (Int, Rel)
seqP (n, r) (k, q) = (n + k, r ++ map (sh n) q ++ [(i, n + j) | i <- [0 .. n - 1], j <- [0 .. k - 1]])
parP (n, r) (k, q) = (n + k, r ++ map (sh n) q)

sh :: Int -> (Int, Int) -> (Int, Int)
sh n (i, j) = (i + n, j + n)


-- | the states of every poset and of every seq / par pair, for one relation
type Hs = ([((Int, Rel), [[Int]])], [((Int, Rel), (Int, Rel), [[Int]], [[Int]])])

homTable :: Int -> (Int -> Int -> Bool) -> Hs
homTable m ok = ( [(p, homs m ok p) | p <- allPosets]
                , [(p, q, homs m ok (seqP p q), homs m ok (parP p q)) | p <- allPosets, q <- allPosets] )

-- | (i) and (ii) for one relation and one order (ranks: status ↦ position in the order)
laws :: Int -> (Int -> Int -> Bool) -> Hs -> [Int] -> (Bool, Bool)
laws m ok (hp, hpq) rk = (all lawSeq hpq, all lawPar hpq)
  where
    ms = Map.fromList [(p, mat rk h) | (p, h) <- hp]
    okR a b = ok (unrk a) (unrk b)
    unrk k = head [s | s <- [0 .. m - 1], rk !! s == k]
    ks = [0 .. m - 1]
    lawSeq (p, q, hs, _) = let l = mat rk hs; mp = ms Map.! p; mq = ms Map.! q in
      and [at l s u == sum [at mp s t * at mq s' u | t <- ks, s' <- ks, okR t s'] | s <- ks, u <- ks]
    lawPar (p, q, _, hs) = let l = mat rk hs; mp = ms Map.! p; mq = ms Map.! q in
      and [ at l s u == sum [at mp s1 t1 * at mq s2 t2 | s1 <- ks, t1 <- ks, s2 <- ks, t2 <- ks, min s1 s2 == s, max t1 t2 == u]
          | s <- ks, u <- ks ]
monotone :: Int -> (Int -> Int -> Bool) -> [Int] -> Bool
monotone m ok rk = and [ ok s' t' | s <- ks, t <- ks, ok s t, s' <- ks, t' <- ks, rk !! s' <= rk !! s, rk !! t <= rk !! t' ]
  && and [ rk !! s <= rk !! t | s <- ks, t <- ks, ok s t ]
  where ks = [0 .. m - 1]

-- | canonical form of a relation up to renaming statuses
canonR :: Int -> [(Int, Int)] -> [(Int, Int)]
canonR m r = minimum [sort [(p !! a, p !! b) | (a, b) <- r] | p <- permutations [0 .. m - 1]]

run :: Int -> IO ()
run m = do
  let cells = [(a, b) | a <- [0 .. m - 1], b <- [0 .. m - 1]]
      rels = subs cells
      subs [] = [[]]
      subs (x : xs) = let s = subs xs in s ++ map (x :) s
      orders = permutations [0 .. m - 1]
      res = [ (r, [(rk, laws m ok ht rk, monotone m ok rk) | rk <- orders]) | r <- rels, let ok a b = (a, b) `elem` r, let ht = homTable m ok ]
      agree = and [ fst l == mono | (_, xs) <- res, (_, l, mono) <- xs ]
      parAll = and [ snd l | (_, xs) <- res, (_, l, _) <- xs ]
      good = [ r | (r, xs) <- res, or [fst l | (_, l, _) <- xs] ]
      goodC = nub (map (canonR m) good)
  putStrLn $ show m ++ " statuses: " ++ show (length rels) ++ " relations, " ++ show (length orders) ++ " orders"
  putStrLn $ "  (ii) min-max convolution holds for every relation and order: " ++ show parAll
  putStrLn $ "  (i) matrix law <=> R monotone and R inside <= for the order, for every (R, order): " ++ show agree
  putStrLn $ "  relations with (i) for some order: " ++ show (length good) ++ " (" ++ show (length goodC) ++ " up to renaming)"
  mapM_ (\r -> putStrLn ("    " ++ show r)) goodC

main :: IO ()
main = run 2 >> run 3
