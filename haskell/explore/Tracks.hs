-- | Δ9 C1: Cell P is the track object of one execution iff its maximal cells (under
-- pending < active < done, pointwise) form a chain. Check, on every strict order with ≤ 5
-- elements (labelled), that this holds iff P is an interval order (2+2-free).
-- Standalone: ghc -O2 Tracks.hs (base only).
module Main (main) where

import Control.Monad (replicateM)

data St = P | A | D deriving (Eq, Ord, Show)

orders :: Int -> [[(Int, Int)]]
orders n = filter ok (subs [(i, j) | i <- [0 .. n - 1], j <- [0 .. n - 1], i /= j])
  where subs [] = [[]]
        subs (x : xs) = let s = subs xs in s ++ map (x :) s
        ok r = and [(i, k) `elem` r | (i, j) <- r, (j', k) <- r, j == j'] && and [(j, i) `notElem` r | (i, j) <- r]

cells :: Int -> [(Int, Int)] -> [[St]]
cells n r = [c | c <- replicateM n [P, A, D], and [c !! i == D | (i, j) <- r, c !! j /= P]]

le :: [St] -> [St] -> Bool
le c c' = and (zipWith (<=) c c')

-- | maximal cells: not a face of a bigger cell; the faces of c are obtained by moving active
-- coordinates to P or D, so c is maximal iff no cell has c as a face
maximal :: [[St]] -> [[St]]
maximal cs = [c | c <- cs, not (any (isFaceOf c) cs)]
  where isFaceOf c c' = c /= c' && and [x == y || y == A | (x, y) <- zip c c']

interval :: Int -> [(Int, Int)] -> Bool
interval n r = null [() | (a, b) <- r, (c, d) <- r, a /= c, b /= d, a /= d, c /= b
                        , inc a d, inc c b, inc a c, inc b d]
  where inc x y = (x, y) `notElem` r && (y, x) `notElem` r

main :: IO ()
main = do
  let res = [ (n, r, chain == interval n r) | n <- [1 .. 5], r <- orders n
            , let ms = maximal (cells n r), let chain = and [le a b || le b a | a <- ms, b <- ms] ]
  putStrLn $ show (length res) ++ " labelled orders with <= 5 elements; maximal cells form a chain iff interval order: "
    ++ show (all (\(_, _, b) -> b) res)
  mapM_ print (take 3 [(n, r) | (n, r, False) <- res])
