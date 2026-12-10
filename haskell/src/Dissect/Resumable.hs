{-# LANGUAGE LambdaCase, AllowAmbiguousTypes, ScopedTypeVariables, TypeApplications #-}
-- | Resumable interpretations (Lean `Fold.lean`, `Factor.lean`, `Sched.lean`, `LogsFail.lean`,
-- `StepLogs.lean`, `KeyedLogs.lean`). An interpretation folds SP terms; it is /resumable/ when
-- its split relation holds of @(fold t, d, p)@ exactly for the syntactic splits of @t@: the folds of
-- @t@ restricted to a configuration and to its complement ('foldSplit'). A split relation that
-- works exists iff equal folds have equal split images ('factors').
-- Checkpoints are generic: 'VT' is a term with values in place, 'moves' are the enabled steps
-- (the scheduler's choice), and every run reaches the fold ('resume' . 'checkpoint').
module Dissect.Resumable
  ( Term (..), Resumable (..), fold, posInfo, configs, restrict, splitImage, terms, keyed
  , factors, foldSplit, VT (..), load, moves, checkpoint, resume
  , Pom, Forest (..), Tree (..), Sums (..), Logs (..), KLogs (..), StepLogs (..)
  ) where

import Control.Monad (replicateM)
import Data.List (permutations, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

-- | SP terms with labelled actions (a leaf's label, or a root's)
data Term = Nil | Leaf Int | Seq Term Term | Par Term Term | Rule Int Term
  deriving (Eq, Ord, Show, Read)

class Resumable m where
  unit :: m
  leaf :: Int -> m
  seqM, parM :: m -> m -> m
  rootM :: Int -> m -> m
  -- | @split whole done pending@
  split :: m -> m -> m -> Bool

fold :: Resumable m => Term -> m
fold = \case
  Nil -> unit; Leaf k -> leaf k; Seq a b -> seqM (fold a) (fold b)
  Par a b -> parM (fold a) (fold b); Rule r a -> rootM r (fold a)

-- | positions (leaves and roots, premises before their root): count, labels, strict order
posInfo :: Term -> (Int, [Int], [(Int, Int)])
posInfo t0 = go t0 0
  where
    go Nil _ = (0, [], [])
    go (Leaf k) _ = (1, [k], [])
    go (Seq a b) o = bin True a b o
    go (Par a b) o = bin False a b o
    go (Rule r a) o = let (n, l, rs) = go a o in (n + 1, l ++ [r], rs ++ [(i, o + n) | i <- [o .. o + n - 1]])
    bin s a b o = let (n1, l1, r1) = go a o; (n2, l2, r2) = go b (o + n1)
                  in (n1 + n2, l1 ++ l2, r1 ++ r2 ++ [(i, j) | s, i <- [o .. o + n1 - 1], j <- [o + n1 .. o + n1 + n2 - 1]])

downsets :: Int -> [(Int, Int)] -> [[Bool]]
downsets n rel = [d | d <- replicateM n [False, True], and [d !! i | (i, j) <- rel, d !! j]]

configs :: Term -> [[Bool]]
configs t = let (n, _, rel) = posInfo t in downsets n rel

-- | the restriction to a mask: a dropped leaf becomes 'Nil', a dropped root leaves its premises
restrict :: Term -> [Bool] -> Term
restrict t0 m0 = fst (go t0 m0)
  where
    go Nil m = (Nil, m)
    go (Leaf k) (b : m) = (if b then Leaf k else Nil, m)
    go (Seq a b) m = let (a', m1) = go a m; (b', m2) = go b m1 in (Seq a' b', m2)
    go (Par a b) m = let (a', m1) = go a m; (b', m2) = go b m1 in (Par a' b', m2)
    go (Rule r a) m = case go a m of
      (a', b : m1) -> (if b then Rule r a' else a', m1)
      _ -> error "restrict"
    go _ [] = error "restrict"

-- | the folded syntactic splits
splitImage :: (Resumable m, Ord m) => Term -> Set.Set (m, m)
splitImage t = Set.fromList [(fold (restrict t d), fold (restrict t (map not d))) | d <- configs t]

-- | every term with at most @n@ nodes, leaves labelled from @ls@, roots from @rs@
terms :: Int -> [Int] -> [Int] -> [Term]
terms n ls rs = concatMap ex [1 .. n]
  where
    ex 1 = Nil : map Leaf ls
    ex k = [c a b | c <- [Seq, Par], i <- [1 .. k - 2], a <- ex i, b <- ex (k - 1 - i)]
           ++ [Rule r a | r <- rs, a <- ex (k - 1)]

-- | relabel every action by its position: keyed terms (no two actions share a label)
keyed :: Term -> Term
keyed t0 = fst (go t0 0)
  where
    go Nil o = (Nil, o)
    go (Leaf _) o = (Leaf o, o + 1)
    go (Seq a b) o = let (a', o1) = go a o; (b', o2) = go b o1 in (Seq a' b', o2)
    go (Par a b) o = let (a', o1) = go a o; (b', o2) = go b o1 in (Par a' b', o2)
    go (Rule _ a) o = let (a', o1) = go a o in (Rule o1 a', o1 + 1)

-- | equal folds have equal split images (else no split relation works): a witness pair, if any
factors :: forall m. (Resumable m, Ord m) => [Term] -> Maybe (Term, Term)
factors ts = go Map.empty ts
  where
    go _ [] = Nothing
    go seen (t : rest) = case Map.lookup v seen of
        Just (t', img') | img' /= img -> Just (t', t)
        Just _ -> go seen rest
        Nothing -> go (Map.insert v (t, img) seen) rest
      where v = fold @m t
            img = splitImage @m t

-- | the fold theorem on @ts@: 'split' holds of the folded syntactic splits, and of no other
-- pair drawn from the split images of @pool@
foldSplit :: forall m. (Resumable m, Ord m) => [Term] -> [Term] -> Bool
foldSplit pool ts = and [split (fold @m t) d p == Set.member (d, p) img | t <- ts, let img = splitImage @m t, (d, p) <- cands]
  where cands = Set.toList (Set.unions (map (splitImage @m) pool))

-- | generic checkpoints: a term with values in place (Lean `Sched.lean`)
data VT m = V m | VLeaf Int | VSeq (VT m) (VT m) | VPar (VT m) (VT m) | VRule Int (VT m)
  deriving (Eq, Show, Read)

load :: Resumable m => Term -> VT m
load = \case
  Nil -> V unit; Leaf k -> VLeaf k; Seq a b -> VSeq (load a) (load b)
  Par a b -> VPar (load a) (load b); Rule r a -> VRule r (load a)

-- | the enabled steps: a leaf, a node whose children are values, or a step inside a child;
-- the right of a 'VSeq' waits for its left
moves :: Resumable m => VT m -> [VT m]
moves = \case
  V _ -> []
  VLeaf k -> [V (leaf k)]
  VSeq (V x) (V y) -> [V (seqM x y)]
  VSeq (V x) b -> VSeq (V x) <$> moves b
  VSeq a b -> (`VSeq` b) <$> moves a
  VPar (V x) (V y) -> [V (parM x y)]
  VPar a b -> [VPar a' b | a' <- moves a] ++ [VPar a b' | b' <- moves b]
  VRule r (V x) -> [V (rootM r x)]
  VRule r a -> VRule r <$> moves a

-- | at most @k@ steps under a scheduler (step number, number of choices ↦ choice)
checkpoint :: Resumable m => (Int -> Int -> Int) -> Int -> VT m -> VT m
checkpoint sched k = go 0
  where go i s | i >= k = s
               | otherwise = case moves s of
                   [] -> s
                   xs -> go (i + 1) (xs !! (sched i (length xs) `mod` length xs))

-- | run to the end (leftmost) and read off the value
resume :: Resumable m => VT m -> m
resume s = case moves s of
  [] -> case s of V v -> v; _ -> error "resume: stuck"
  (s' : _) -> resume s'

---------------------------------------------------------------------------------------------
-- Instances

-- | labelled pomsets, compared up to isomorphism (canonical form by brute force)
data Pom = Pom Int [Int] [(Int, Int)] ([Int], [(Int, Int)])

mkPom :: Int -> [Int] -> [(Int, Int)] -> Pom
mkPom n ls rel = Pom n ls rel (minimum [key ps | ps <- permutations [0 .. n - 1]])
  where key ps = let inv = Map.fromList (zip ps [0 ..]) in
                   (map (ls !!) ps, sort [(inv Map.! i, inv Map.! j) | (i, j) <- rel])

instance Eq Pom where Pom _ _ _ a == Pom _ _ _ b = a == b
instance Ord Pom where compare (Pom _ _ _ a) (Pom _ _ _ b) = compare a b
instance Show Pom where show (Pom _ _ _ k) = show k

resP :: Pom -> [Bool] -> Pom
resP (Pom _ ls rel _) d = mkPom (length keep) [ls !! i | i <- keep] [(ix i, ix j) | (i, j) <- rel, d !! i, d !! j]
  where keep = [i | (i, True) <- zip [0 ..] d]
        ix i = length (takeWhile (/= i) keep)

instance Resumable Pom where
  unit = mkPom 0 [] []
  leaf k = mkPom 1 [k] []
  seqM = combine True
  parM = combine False
  rootM r x = seqM x (leaf r)
  split m@(Pom n _ rel _) d p = or [resP m e == d && resP m (map not e) == p | e <- downsets n rel]

combine :: Bool -> Pom -> Pom -> Pom
combine s (Pom n1 l1 r1 _) (Pom n2 l2 r2 _) = mkPom (n1 + n2) (l1 ++ l2)
  (r1 ++ [(i + n1, j + n1) | (i, j) <- r2] ++ [(i, j + n1) | s, i <- [0 .. n1 - 1], j <- [0 .. n2 - 1]])

-- | planar forests, the demo's fold (CK; laws on the par/rule fragment, Lean `Bridges/CK.lean`)
newtype Forest = Forest [Tree] deriving (Eq, Ord, Show, Read)
data Tree = Node Int Forest deriving (Eq, Ord, Show, Read)

cuts :: [Tree] -> [([Tree], [Tree])]
cuts [] = [([], [])]
cuts (Node a (Forest f) : rest) =
  [(d1 ++ d2, p1 ++ p2) | (d1, p1) <- ([Node a (Forest f)], []) : [(d, [Node a (Forest p)]) | (d, p) <- cuts f]
                        , (d2, p2) <- cuts rest]

instance Resumable Forest where
  unit = Forest []
  leaf k = Forest [Node k (Forest [])]
  seqM (Forest a) (Forest b) = Forest (a ++ b)
  parM (Forest a) (Forest b) = Forest (a ++ b)
  rootM r f = Forest [Node r f]
  split (Forest m) (Forest d) (Forest p) = (d, p) `elem` cuts m

-- | sums of the labels (no split relation works: @1 ∥ 4@ and @2 ∥ 3@ both fold to 5)
newtype Sums = Sums Int deriving (Eq, Ord, Show, Read)
instance Resumable Sums where
  unit = Sums 0; leaf = Sums; seqM (Sums a) (Sums b) = Sums (a + b); parM = seqM
  rootM r (Sums a) = Sums (a + r); split (Sums m) (Sums d) (Sums p) = d + p == m

shuffles :: [a] -> [a] -> [[a]]
shuffles [] ys = [ys]
shuffles xs [] = [xs]
shuffles (x : xs) (y : ys) = map (x :) (shuffles xs (y : ys)) ++ map (y :) (shuffles (x : xs) ys)

-- | sets of interleaving logs (no split relation works: autoconcurrency)
newtype Logs = Logs (Set.Set [Int]) deriving (Eq, Ord, Show)
instance Resumable Logs where
  unit = Logs (Set.singleton []); leaf k = Logs (Set.singleton [k])
  seqM (Logs a) (Logs b) = Logs (Set.fromList [x ++ y | x <- Set.toList a, y <- Set.toList b])
  parM (Logs a) (Logs b) = Logs (Set.fromList [z | x <- Set.toList a, y <- Set.toList b, z <- shuffles x y])
  rootM r (Logs a) = Logs (Set.map (++ [r]) a)
  split _ _ _ = False

-- | keyed interleaving logs: the logs determine the order (`lin_determines`), and the split
-- relation reads the configurations off the logs (`keyed_split`); use on 'keyed' terms
newtype KLogs = KLogs (Set.Set [Int]) deriving (Eq, Ord, Show)
instance Resumable KLogs where
  unit = KLogs (Set.singleton []); leaf k = KLogs (Set.singleton [k])
  seqM (KLogs a) (KLogs b) = let Logs c = seqM (Logs a) (Logs b) in KLogs c
  parM (KLogs a) (KLogs b) = let Logs c = parM (Logs a) (Logs b) in KLogs c
  rootM r (KLogs a) = KLogs (Set.map (++ [r]) a)
  split (KLogs m) (KLogs d) (KLogs p) =
    or [res e == d && res (filter (`notElem` e) ks) == p | e <- downs]
    where
      ks = case Set.toList m of (l : _) -> sort l; [] -> []
      before x y = all (\l -> index x l < index y l) (Set.toList m)
      index x l = length (takeWhile (/= x) l)
      downs = [e | bits <- replicateM (length ks) [False, True], let e = [k | (k, True) <- zip ks bits]
                 , and [x `elem` e | y <- e, x <- ks, x /= y, before x y]]
      res e = Set.map (filter (`elem` e)) m

-- | sets of step logs (a step: the sorted labels fired together); no split relation works
newtype StepLogs = StepLogs (Set.Set [[Int]]) deriving (Eq, Ord, Show)

sshuffles :: [[Int]] -> [[Int]] -> [[[Int]]]
sshuffles [] ys = [ys]
sshuffles xs [] = [xs]
sshuffles (x : xs) (y : ys) = map (x :) (sshuffles xs (y : ys)) ++ map (y :) (sshuffles (x : xs) ys)
  ++ map (sort (x ++ y) :) (sshuffles xs ys)

instance Resumable StepLogs where
  unit = StepLogs (Set.singleton []); leaf k = StepLogs (Set.singleton [[k]])
  seqM (StepLogs a) (StepLogs b) = StepLogs (Set.fromList [x ++ y | x <- Set.toList a, y <- Set.toList b])
  parM (StepLogs a) (StepLogs b) =
    StepLogs (Set.fromList [z | x <- Set.toList a, y <- Set.toList b, z <- sshuffles x y])
  rootM r (StepLogs a) = StepLogs (Set.map (++ [[r]]) a)
  split _ _ _ = False
