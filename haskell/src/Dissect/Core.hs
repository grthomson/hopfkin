{-# LANGUAGE DeriveTraversable, EmptyCase, TypeOperators, LambdaCase #-}
-- | Positions, their order, and labellings.  Follows hopfkin's Lean definitions
-- (`Hopfkin/Dissect/Poset.lean`, `Cell.lean`): a functor built from GHC.Generics
-- (V1, U1, K1, Par1, :+:, :*: = sequential, :.: = composition) and the new
-- parallel product ':||:' has positions (its 'Par1' leaves, in traversal order) and
-- a strict order on them: ':*:' puts every left position before every right one,
-- ':||:' adds no cross order, ':.:' is lexicographic (block order, then inner order).
-- A labelling assigns each position a progress 'Prog'; it is a /cell/ when every
-- position below a started (non-pending) one is done ('isCell').
module Dissect.Core
  ( Prog (..), (:||:) (..)
  , Positions (..), Enum1 (..), Finite (..)
  , order, isCell, allDone, allPend, setAt, isDone, isAct, isPend, progs
  ) where

import Data.Foldable (toList)
import Data.List (mapAccumL)
import GHC.Generics

-- | progress of a position: done (payload @d@), active (@a@), pending (@p@)
data Prog d a p = Done d | Act a | Pend p
  deriving (Eq, Ord, Show, Read)

-- | the parallel product: no order between the two sides
data (f :||: g) x = f x :||: g x
  deriving (Eq, Ord, Show, Read, Functor, Foldable, Traversable)
infixr 6 :||:

-- | structures with a strict order on their positions
class Traversable f => Positions f where
  -- | from an offset: number of positions and the strict-order pairs (transitive)
  ordFrom :: f x -> Int -> (Int, [(Int, Int)])

-- | finitely enumerable structures (for the exhaustive checks)
class Positions f => Enum1 f where
  -- | every structure, with payloads drawn from the list
  fill :: [x] -> [f x]

instance Positions V1 where ordFrom v _ = case v of {}
instance Positions U1 where ordFrom _ _ = (0, [])
instance Positions (K1 i c) where ordFrom _ _ = (0, [])
instance Positions Par1 where ordFrom _ _ = (1, [])

instance (Positions f, Positions g) => Positions (f :+: g) where
  ordFrom (L1 l) = ordFrom l
  ordFrom (R1 r) = ordFrom r

instance (Positions f, Positions g) => Positions (f :*: g) where
  ordFrom (l :*: r) o =
    let (n1, r1) = ordFrom l o
        (n2, r2) = ordFrom r (o + n1)
    in (n1 + n2, r1 ++ r2 ++ [(i, j) | i <- [o .. o + n1 - 1], j <- [o + n1 .. o + n1 + n2 - 1]])

instance (Positions f, Positions g) => Positions (f :||: g) where
  ordFrom (l :||: r) o =
    let (n1, r1) = ordFrom l o
        (n2, r2) = ordFrom r (o + n1)
    in (n1 + n2, r1 ++ r2)

instance (Positions f, Positions g) => Positions (f :.: g) where
  ordFrom (Comp1 x) o =
    let (end, blocks) = mapAccumL (\off b -> let (n, rs) = ordFrom b off in (off + n, (off, n, rs))) o x
        bs = toList blocks
        (_, outer) = ordFrom x 0
        range k = let (off, n, _) = bs !! k in [off .. off + n - 1]
    in ( end - o
       , concat [rs | (_, _, rs) <- bs] ++ [(i, j) | (bi, bj) <- outer, i <- range bi, j <- range bj] )

-- | finite constant types (for 'K1' in enumerations)
class Finite c where elems :: [c]
instance Finite () where elems = [()]
instance Finite Bool where elems = [False, True]

instance Enum1 V1 where fill _ = []
instance Enum1 U1 where fill _ = [U1]
instance Finite c => Enum1 (K1 i c) where fill _ = map K1 elems
instance Enum1 Par1 where fill = map Par1
instance (Enum1 f, Enum1 g) => Enum1 (f :+: g) where fill xs = map L1 (fill xs) ++ map R1 (fill xs)
instance (Enum1 f, Enum1 g) => Enum1 (f :*: g) where fill xs = [l :*: r | l <- fill xs, r <- fill xs]
instance (Enum1 f, Enum1 g) => Enum1 (f :||: g) where fill xs = [l :||: r | l <- fill xs, r <- fill xs]
instance (Enum1 f, Enum1 g) => Enum1 (f :.: g) where fill xs = map Comp1 (fill (fill xs))

-- | the strict order of a structure's positions
order :: Positions f => f x -> [(Int, Int)]
order x = snd (ordFrom x 0)

isDone, isAct, isPend :: Prog d a p -> Bool
isDone = \case Done _ -> True; _ -> False
isAct = \case Act _ -> True; _ -> False
isPend = \case Pend _ -> True; _ -> False

-- | the Lean predicate `IsCell`: below a started position everything is done
isCell :: Positions f => f (Prog d a p) -> Bool
isCell l = and [isDone (ls !! i) | (i, j) <- order l, not (isPend (ls !! j))]
  where ls = toList l

allDone :: Traversable f => f (Prog d a p) -> Maybe (f d)
allDone = traverse (\case Done d -> Just d; _ -> Nothing)

allPend :: Traversable f => f (Prog d a p) -> Maybe (f p)
allPend = traverse (\case Pend p -> Just p; _ -> Nothing)

-- | update the @i@-th position (traversal order): the face maps are such updates
setAt :: Traversable f => Int -> x -> f x -> f x
setAt i v = snd . mapAccumL (\k x -> (k + 1, if k == i then v else x)) 0

-- | every progress label with payloads from the lists
progs :: [d] -> [a] -> [p] -> [Prog d a p]
progs ds as ps = map Done ds ++ map Act as ++ map Pend ps
