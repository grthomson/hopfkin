-- | Paper figures F6 (the states of N, in the coordinates of W's grid) and F7 (the run tree of
-- [a]∥[b] beside its grid), as TikZ, in the style of F1/F4 (explore/Dynamic.hs). States are
-- computed from the order: 0 not started, 1 running, 2 terminated.
module Main (main) where

import Control.Monad (replicateM)
import Data.List (intercalate)
import System.Environment (getArgs)

isState :: [(Int, Int)] -> [Int] -> Bool
isState r s = and [s !! i == 2 | (i, j) <- r, s !! j /= 0]

glyph :: Int -> String
glyph v = case v of { 0 -> "\\stN"; 1 -> "\\stR"; _ -> "\\stT" }

byRun :: [Int] -> String
byRun s = case length (filter (== 1) s) of { 0 -> "cut"; 1 -> "diss"; _ -> "two" }

-- | the five states of a two-event chain, as (first, second)
chainSt :: [(Int, Int)]
chainSt = [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)]

pt :: Double -> Double -> String
pt x y = "(" ++ show x ++ "," ++ show y ++ ")"

-- | F6: N = W[a<d] (events a,b,c,d = 0..3), drawn in W's 5×5 grid; only the states of N and the
-- steps between them
figN :: String
figN = unlines $
  ["\\begin{tikzpicture}[x=1.15cm,y=1.15cm]"]
  ++ ["\\draw[stepedge] " ++ at i j ++ " -- " ++ at (i + 1) j ++ ";" | i <- [0 .. 3], j <- [0 .. 4], ok i j, ok (i + 1) j]
  ++ ["\\draw[stepedge] " ++ at i j ++ " -- " ++ at i (j + 1) ++ ";" | i <- [0 .. 4], j <- [0 .. 3], ok i j, ok i (j + 1)]
  ++ ["\\node[st," ++ byRun (cell i j) ++ "] at " ++ at i j ++ " {};" | i <- [0 .. 4], j <- [0 .. 4], ok i j]
  ++ ["\\node[anchor=east] at " ++ pt (-0.4) (negate (fromIntegral i)) ++ " {" ++ g2 (chainSt !! i) ++ "};" | i <- [0 .. 4 :: Int]]
  ++ ["\\node[anchor=south] at " ++ pt (fromIntegral j) 0.35 ++ " {" ++ g2 (chainSt !! j) ++ "};" | j <- [0 .. 4 :: Int]]
  ++ ["\\node at (-1.45,-2) {$a\\,b$};", "\\node at (2,0.95) {$c\\,d$};", "\\end{tikzpicture}"]
  where nRel = [(0, 1), (2, 3), (0, 3)]
        cell i j = let ((a, b), (c, d)) = (chainSt !! i, chainSt !! j) in [a, b, c, d]
        ok i j = isState nRel (cell i j)
        at i j = pt (fromIntegral j) (negate (fromIntegral i))
        g2 (u, v) = glyph u ++ glyph v

-- | F7: the run tree of [a]∥[b] (runs are paths from the initial state) beside its 3×3 grid;
-- the run start a, start b, terminate a, terminate b is drawn thick in both
figTree :: String
figTree = unlines $
  ["\\begin{tikzpicture}[x=1cm,y=1cm]"]
  -- grid: rows s(a), columns s(b)
  ++ ["\\draw[stepedge" ++ thick [(i, j), (i + 1, j)] ++ "] " ++ gat i j ++ " -- " ++ gat (i + 1) j ++ ";" | i <- [0, 1], j <- [0 .. 2]]
  ++ ["\\draw[stepedge" ++ thick [(i, j), (i, j + 1)] ++ "] " ++ gat i j ++ " -- " ++ gat i (j + 1) ++ ";" | i <- [0 .. 2], j <- [0, 1]]
  ++ ["\\node[st," ++ byRun [i, j] ++ "] at " ++ gat i j ++ " {};" | i <- [0 .. 2], j <- [0 .. 2]]
  ++ ["\\node[anchor=east] at " ++ pt (-0.35) (negate (fromIntegral i)) ++ " {" ++ glyph i ++ "};" | i <- [0 .. 2]]
  ++ ["\\node[anchor=south] at " ++ pt (fromIntegral j) 0.3 ++ " {" ++ glyph j ++ "};" | j <- [0 .. 2]]
  ++ ["\\node at (-1,-1) {$a$};", "\\node at (1,0.8) {$b$};"]
  -- tree
  ++ ["\\draw[stepedge" ++ (if onPath (p ++ [e]) then ",draw=black,thick" else "") ++ "] " ++ tat p ++ " -- " ++ tat (p ++ [e]) ++ ";"
     | p <- nodes, e <- next p]
  ++ ["\\node[st," ++ byRun (stateOf p) ++ "] at " ++ tat p ++ " {};" | p <- nodes]
  ++ ["\\node[font=\\scriptsize,rotate=90,anchor=east] at " ++ pt (4.2 + tx p) (0.4 - 0.95 * fromIntegral (length p)) ++ " {" ++ lab (last' p) ++ "};" | p <- nodes, length p == 4]
  ++ ["\\end{tikzpicture}"]
  where
    -- a step: (event, new status)
    stateOf p = foldl (\s (x, v) -> [if y == x then v else w | (y, w) <- zip [0 ..] s]) [0, 0] p
    next p = let s = stateOf p in [(x, v + 1) | (x, v) <- zip [0 ..] s, v < 2]
    nodes = concat [paths k | k <- [0 .. 4]]
    paths :: Int -> [[(Int, Int)]]
    paths 0 = [[]]
    paths k = [p ++ [e] | p <- paths (k - 1), e <- next p]
    leaves = paths 4
    leafX p = fromIntegral (length (takeWhile (/= p) leaves)) * 0.8
    tx p = let ls = [leafX l | l <- leaves, take (length p) l == p] in sum ls / fromIntegral (length ls)
    tat p = pt (4.2 + tx p) (0.6 - 0.95 * fromIntegral (length p))
    gat i j = pt (fromIntegral j) (negate (fromIntegral i))
    path = [(0, 1), (1, 1), (0, 2), (1, 2)]
    onPath p = not (null p) && p `isPrefix` path
    isPrefix a b = take (length a) b == a
    gpath = scanl (\(i, j) (x, v) -> if x == 0 then (v, j) else (i, v)) (0, 0) path
    thick e = if or [e == [u, v] | (u, v) <- zip gpath (drop 1 gpath)] then ",draw=black,thick" else ""
    last' p = intercalate "" [(if x == 0 then "a" else "b") ++ (if v == 1 then "^-" else "^+") | (x, v) <- p]
    lab w = "$" ++ w ++ "$"

main :: IO ()
main = do
  args <- getArgs
  case args of
    [dir] -> do
      writeFile (dir ++ "/F6-Nstates.tex") figN
      writeFile (dir ++ "/F7-runtree.tex") figTree
      putStrLn ("states of N: " ++ show (length [() | s <- replicateM 4 [0, 1, 2 :: Int], isState [(0, 1), (2, 3), (0, 3)] s]))
    _ -> putStrLn "usage: paper-figs DIR"
