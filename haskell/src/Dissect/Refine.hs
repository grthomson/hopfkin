-- | Refinement (Lean `Replace.lean`, Δ8 item 2). @subst s t@ replaces every action of @t@ by
-- the term @s@ gives its label: a leaf by @s k@, and @Rule r a@ by @subst a ; s r@. The positions
-- of @subst s t@ are blocks, one per position of @t@ and in its order. A cell of @subst s t@ is
-- an outer cell of @t@ with, at each position, a block cell of the matching class (done blocks
-- all done, pending blocks all pending, active blocks proper): 'coarsen' and 'refine' are the two
-- directions, inverse when no replacement is empty.
module Dissect.Refine (P, subst, cells, cls, coarsen, refine, validPair) where

import Dissect.Core (Prog (..), isDone, isPend)
import Dissect.Resumable (Term (..), posInfo)

type P = Prog () () ()

subst :: (Int -> Term) -> Term -> Term
subst s = go
  where
    go Nil = Nil
    go (Leaf k) = s k
    go (Seq a b) = Seq (go a) (go b)
    go (Par a b) = Par (go a) (go b)
    go (Rule r a) = Seq (go a) (s r)

-- | the cells of a term: below a started position everything is done
cells :: Term -> [[P]]
cells t = [c | c <- mapM (const [Done (), Act (), Pend ()]) [1 .. n]
             , and [isDone (c !! i) | (i, j) <- rel, not (isPend (c !! j))]]
  where (n, _, rel) = posInfo t

-- | the class of a block: all done, all pending, or started
cls :: [P] -> P
cls b | all isDone b = Done ()
      | all isPend b = Pend ()
      | otherwise = Act ()

blocks :: (Int -> Term) -> Term -> [Int]
blocks s t = [let (m, _, _) = posInfo (s l) in m | l <- labs]
  where (_, labs, _) = posInfo t

-- | a cell of @subst s t@ ↦ (outer cell of @t@, block cells)
coarsen :: (Int -> Term) -> Term -> [P] -> ([P], [[P]])
coarsen s t c = (map cls bs, bs)
  where bs = chop (blocks s t) c
        chop [] _ = []
        chop (m : ms) xs = take m xs : chop ms (drop m xs)

-- | (outer cell, block cells) ↦ a cell of @subst s t@
refine :: ([P], [[P]]) -> [P]
refine = concat . snd

-- | an outer cell of @t@ with block cells of the replacements, of matching classes
validPair :: (Int -> Term) -> Term -> ([P], [[P]]) -> Bool
validPair s t (o, bs) = o `elem` cells t && length bs == length labs
  && and [b `elem` cells (s l) && cls b == x | (l, b, x) <- zip3 labs bs o]
  where (_, labs, _) = posInfo t
