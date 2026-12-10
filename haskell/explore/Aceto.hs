-- | Δ9 A2 / Δ8 7(c): a bounded check of Aceto (1991), "ST-traces determine series-parallel
-- pomsets". An ST-trace of P (a run of the cell machine: start / finish events, a start only
-- after everything below is finished) determines its observed interval order Q, with P ⊆ Q; and
-- every interval order extending P is observed. So ST(P) = ST(P') iff P and P' have the same
-- interval extensions up to isomorphism. Step logs see only the weak-order (stratified)
-- extensions. We check, on all SP pomsets with n events (one label: the hardest case for
-- autoconcurrency; and two labels for small n), whether the extension sets separate them.
-- Standalone: ghc -O2 Aceto.hs (base and containers only).
module Main (main) where

import Data.Bits (setBit, testBit)
import Data.List (permutations, sort)
import System.IO (hSetBuffering, stdout, BufferMode (..))
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

-- | a labelled order on 0..n-1: labels and the strict relation as a bitmask
type LOrd = ([Int], Integer)

bitOf :: Int -> Int -> Int -> Int
bitOf n i j = i * n + j

mkRel :: Int -> [(Int, Int)] -> Integer
mkRel n = foldl (\m (i, j) -> setBit m (bitOf n i j)) 0

rel :: Int -> Integer -> Int -> Int -> Bool
rel n m i j = testBit m (bitOf n i j)

canon :: Int -> LOrd -> LOrd
canon n (ls, m) = minimum [key p | p <- permutations [0 .. n - 1]]
  where key p = let inv = Map.fromList (zip p [0 ..]) in
          ( map (ls !!) p
          , mkRel n [(inv Map.! i, inv Map.! j) | i <- [0 .. n - 1], j <- [0 .. n - 1], rel n m i j] )

-- | canonical form of an interval order: in an interval order, down-sets (and up-sets) are
-- nested, so elements with equal (down-degree, up-degree) are twins; sorting by
-- (down-degree, up-degree, label) is canonical
canonI :: Int -> LOrd -> LOrd
canonI n (ls, m) = (map (ls !!) p, mkRel n [(inv Map.! i, inv Map.! j) | i <- p, j <- p, rel n m i j])
  where
    key x = (length [y | y <- [0 .. n - 1], rel n m y x], length [y | y <- [0 .. n - 1], rel n m x y], ls !! x)
    p = map snd (sort [(key x, x) | x <- [0 .. n - 1]])
    inv = Map.fromList (zip p [0 ..])

-- | series-parallel orders with n events
sp :: Int -> [[(Int, Int)]]
sp 1 = [[]]
sp n = concat [ [a ++ shift k b ++ [(i, k + j) | s, i <- [0 .. k - 1], j <- [0 .. n - k - 1]]
               | a <- sp k, b <- sp (n - k), s <- [False, True] ] | k <- [1 .. n - 1] ]
  where shift k = map (\(i, j) -> (i + k, j + k))

-- | interval orders: closed intervals with endpoints in 0..n-1, sorted (a multiset)
intervals :: Int -> [[(Int, Int)]]
intervals n = map relOf (go n (0, 0))
  where
    ivs = [(l, r) | l <- [0 .. n - 1], r <- [l .. n - 1]]
    go 0 _ = [[]]
    go k lo = [iv : rest | iv <- ivs, iv >= lo, rest <- go (k - 1) iv]
    relOf xs = [(i, j) | (i, (_, ri)) <- zip [0 ..] xs, (j, (lj, _)) <- zip [0 ..] xs, ri < lj]

isWeak :: Int -> Integer -> Bool
isWeak n m = and [ not (inc i j && inc j k) || inc i k
                 | i <- [0 .. n - 1], j <- [0 .. n - 1], k <- [0 .. n - 1], i /= k ]
  where inc a b = a /= b && not (rel n m a b) && not (rel n m b a)

-- | does Q extend P (a label-preserving bijection P → Q mapping < into <)?
extends :: Int -> LOrd -> LOrd -> Bool
extends n (lp, mp) (lq, mq) = go 0 [] Set.empty
  where
    go i asg used
      | i == n = True
      | otherwise = or [ go (i + 1) (asg ++ [q]) (Set.insert q used)
                       | q <- [0 .. n - 1], not (Set.member q used), lp !! i == lq !! q
                       , and [ rel n mq qa q | (a, qa) <- zip [0 ..] asg, rel n mp a i ]
                       , and [ rel n mq q qa | (a, qa) <- zip [0 ..] asg, rel n mp i a ] ]

labellings :: Int -> Int -> [[Int]]
labellings k n = sequence (replicate n [0 .. k - 1])

check :: Int -> Int -> IO ()
check k n = do
  let pos = Set.toList (Set.fromList [canon n (ls, mkRel n r) | r <- sp n, ls <- labellings k n])
      qs = Set.toList (Set.fromList [canonI n (ls, mkRel n r) | r <- intervals n, ls <- labellings k n])
      ws = filter (isWeak n . snd) qs
      sig fam p = [q | q <- fam, extends n p q]
      clash fam = [ (p, p') | let m = Map.fromListWith (++) [(sig fam p, [p]) | p <- pos]
                            , (p : p' : _) <- Map.elems m ]
      ci = clash qs
      cw = clash ws
  putStrLn $ "labels " ++ show k ++ ", n = " ++ show n ++ ": " ++ show (length pos) ++ " SP pomsets, "
    ++ show (length qs) ++ " interval orders (" ++ show (length ws) ++ " weak)"
  putStrLn $ "  ST-traces (interval extensions) separate them: " ++ show (null ci)
    ++ concat [ "  clash " ++ show c | c <- take 1 ci ]
  putStrLn $ "  step logs (weak extensions) separate them: " ++ show (null cw)
    ++ concat [ "  clash " ++ show c | c <- take 1 cw ]
  putStrLn $ "  pairs merged by step logs: " ++ show (length cw)

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  mapM_ (check 1) [1 .. 6]
  mapM_ (check 2) [1 .. 5]
  -- the Δ8b pair: (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a))
  let p1 = canon 6 (replicate 6 0, mkRel 6 [(0, 1), (2, 3), (4, 5)])
      p2 = canon 6 (replicate 6 0, mkRel 6 [(0, 1), (2, 4), (2, 5), (3, 4), (3, 5)])
      qs = Set.toList (Set.fromList [canonI 6 (replicate 6 0, mkRel 6 r) | r <- intervals 6])
      ws = filter (isWeak 6 . snd) qs
      sig fam p = [q | q <- fam, extends 6 p q]
  putStrLn $ "D8b pair: same weak extensions " ++ show (sig ws p1 == sig ws p2)
    ++ ", same interval extensions " ++ show (sig qs p1 == sig qs p2)
