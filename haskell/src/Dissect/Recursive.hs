{-# LANGUAGE LambdaCase, FlexibleContexts, TypeOperators #-}
-- | Recursion in the standard framing (P17 Δ15; Lean @Hopfkin/Dissect/Recursive*.lean@).
--
-- A base functor @f@ is the bifunctor F(A, –) at a fixed element type: elements are 'K1'
-- constants, recursive positions are 'Par1' leaves, ordered by ':*:' (sequential) and ':||:'
-- (parallel). 'Mu' is the least fixpoint and 'cata' the unique algebra morphism. A run of a
-- catamorphism on @v@ has one event per node, the algebra application there; it comes after
-- the node's positions, which are ordered as the shape says (Lean @dep@). The state of a run
-- in progress is a 'Frame' (Lean @Fr@):
--
-- > Frame = μZ. F(A, B) × R  +  Σ_s F⁺_s(μF, Z, B)
--
-- an application running with every position done, or a node not started whose positions
-- form a cell, not all pending: pending positions hold subtrees, done ones results, active
-- ones frames. 'serialise' / 'deserialise' convert to the keyed labelling of the events
-- (Lean @frEquiv@, @stateEquiv@). With one running application on a parallel-free functor a
-- frame is McBride's stack of dissections (Lean @oneEquiv@); under ':||:' frames are trees.
module Dissect.Recursive
  ( ListF, TreeF, nil, cons, leaf, node
  , Frame (..), State (..), begin, stepS, results, reachableR
  , nodes, depOrder, flatCells, serialise, deserialise, toFlat
  , running, isPath, mapSaved
  ) where

import Data.Foldable (toList)
import Data.List (mapAccumL)
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set
import GHC.Generics
import Dissect.Core
import Dissect.Cell
import Dissect.Fold (Mu (..))
import Dissect.Machine (Move (..), next)

-- | lists: one recursive position
type ListF a = U1 :+: (K1 R a :*: Par1)
-- | binary trees: the two subtrees in parallel
type TreeF a = U1 :+: ((Par1 :||: Par1) :*: K1 R a)

nil :: Mu (ListF a)
nil = In (L1 U1)

cons :: a -> Mu (ListF a) -> Mu (ListF a)
cons a t = In (R1 (K1 a :*: Par1 t))

leaf :: Mu (TreeF a)
leaf = In (L1 U1)

node :: Mu (TreeF a) -> a -> Mu (TreeF a) -> Mu (TreeF a)
node l a r = In (R1 ((Par1 l :||: Par1 r) :*: K1 a))

-- | a frame: an application running (input and payload), or a node waiting on its positions
data Frame f b r = Run (f b) r | Wait (Cel f b (Frame f b r) (Mu f))

-- | the state of a whole run: not started, in progress, or finished
data State f b r = Fresh (Mu f) | Busy (Frame f b r) | Result b

-- | the frames one step after a subtree starts (a leaf starts its application; otherwise a
-- minimal position starts)
begin :: CellF f => r -> Mu f -> [Frame f b r]
begin r (In x) = case traverse (const Nothing) x of
  Just fb -> [Run fb r]
  Nothing -> [Wait (k f) | Start _ t k <- next c0, f <- begin r t]
  where c0 = fromMaybe (error "begin") (fromC (fmap Pend x))

stepF :: CellF f => (f b -> b) -> r -> Frame f b r -> [Either b (Frame f b r)]
stepF alg _ (Run fb _) = [Left (alg fb)]
stepF alg r (Wait c) = case allDone (toC c) of
  Just fb -> [Right (Run fb r)]
  Nothing -> concatMap mv (next c)
  where
    mv (Start _ t k) = [Right (Wait (k f)) | f <- begin r t]
    mv (Finish _ ch fin upd) = [Right (Wait (either fin upd e)) | e <- stepF alg r ch]

-- | one step of the parallel catamorphism: start or finish one event
stepS :: CellF f => (f b -> b) -> r -> State f b r -> [State f b r]
stepS alg r = \case
  Fresh t -> map Busy (begin r t)
  Busy f -> map (either Result Busy) (stepF alg r f)
  Result _ -> []

-- The caller supplies an algebra morphism. Rebuild the cells with the
-- same statuses, without descending into any pending subtree.
mapSaved :: CellF f => (b -> c) -> State f b r -> Maybe (State f c r)
mapSaved g state = case state of
  Fresh t  -> Just (Fresh t)
  Result b -> Just (Result (g b))
  Busy f   -> Busy <$> frame f
  where
    frame (Run args token) = Just (Run (fmap g args) token)
    frame (Wait slots) = Wait <$> (traverse slot (toC slots) >>= fromC)
    slot (Pend t) = Just (Pend t)
    slot (Done b) = Just (Done (g b))
    slot (Act f)  = Act <$> frame f

-- | the results of all complete runs (every schedule)
results :: CellF f => (f b -> b) -> r -> State f b r -> [b]
results _ _ (Result b) = [b]
results alg r s = concatMap (results alg r) (stepS alg r s)

-- | the reachable states of a run on @v@, as keyed labellings
reachableR :: (CellF f, Ord b) => (f b -> b) -> Mu f -> Set.Set [Prog (Maybe b) () ()]
reachableR alg v = go Set.empty [Fresh v]
  where
    go seen [] = seen
    go seen (s : rest)
      | key `Set.member` seen = go seen rest
      | otherwise = go (Set.insert key seen) (stepS alg () s ++ rest)
      where key = serialise v s

-- | the number of events (nodes) of a value
nodes :: Foldable f => Mu f -> Int
nodes (In x) = 1 + sum (map nodes (toList x))

-- | the dependency order on events (preorder keys), computed from the shapes: a node after its
-- subtree, and subtree before subtree as the shape orders its positions
depOrder :: Positions f => Mu f -> [(Int, Int)]
depOrder = snd . go 0
  where
    go o (In x) =
      let (end, cs) = mapAccumL (\off t -> let (n, rs) = go off t in (off + n, (off, n, rs))) (o + 1) x
          bs = toList cs
          range k = let (off, n, _) = bs !! k in [off .. off + n - 1]
      in ( end - o
         , [(d, o) | d <- [o + 1 .. end - 1]] ++ concat [rs | (_, _, rs) <- bs]
           ++ [(i, j) | (p, q) <- order x, i <- range p, j <- range q] )

-- | the cells of the dependency order, by enumeration
flatCells :: Positions f => Mu f -> [[Prog () () ()]]
flatCells v = filter ok (mapM (const [Done (), Act (), Pend ()]) [1 .. nodes v])
  where ok l = and [isDone (l !! i) | (i, j) <- depOrder v, not (isPend (l !! j))]

-- | the keyed labelling of a state: each event's status, with the result at the root of each
-- maximal finished subtree
serialise :: CellF f => Mu f -> State f b r -> [Prog (Maybe b) () ()]
serialise v (Fresh _) = replicate (nodes v) (Pend ())
serialise v (Result b) = doneBlock v b
serialise (In x) (Busy (Run fb _)) = Act () : concat (zipWith doneBlock (toList x) (toList fb))
serialise (In x) (Busy (Wait c)) = Pend () : concat (zipWith blk (toList x) (toList (toC c)))
  where
    blk t (Done b) = doneBlock t b
    blk t (Pend _) = replicate (nodes t) (Pend ())
    blk t (Act f) = serialise t (Busy f)

doneBlock :: Foldable f => Mu f -> b -> [Prog (Maybe b) () ()]
doneBlock t b = Done (Just b) : replicate (nodes t - 1) (Done Nothing)

-- | the flat labelling
toFlat :: CellF f => Mu f -> State f b r -> [Prog () () ()]
toFlat v = map (\case Done _ -> Done (); Act _ -> Act (); Pend _ -> Pend ()) . serialise v

-- | rebuild a state from its keyed labelling (Nothing if it is not a cell)
deserialise :: CellF f => Mu f -> [Prog (Maybe b) () ()] -> Maybe (State f b ())
deserialise v@(In x) ls
  | all isPend ls = Just (Fresh v)
  | all isDone ls = Result <$> rootResult ls
  | otherwise = case ls of
      Act () : rest -> (\fb -> Busy (Run fb ())) <$> (traverse doneOf =<< chunks rest)
      Pend () : rest -> Busy . Wait <$> (fromC =<< traverse slot =<< chunks rest)
      _ -> Nothing
  where
    chunks rest = case mapAccumL (\l t -> let (h, l') = splitAt (nodes t) l in (l', (t, h))) rest x of
      ([], ys) -> Just ys
      _ -> Nothing
    doneOf (_, h) = if all isDone h then rootResult h else Nothing
    slot (t, h) = deserialise t h >>= \case
      Fresh t' -> Just (Pend t')
      Result b -> Just (Done b)
      Busy f -> Just (Act f)
    rootResult (Done (Just b) : _) = Just b
    rootResult _ = Nothing

-- | the number of running applications of a frame
running :: CellF f => Frame f b r -> Int
running (Run _ _) = 1
running (Wait c) = sum [running f | Act f <- toList (toC c)]

-- | at most one active position in every waiting node: a stack, not a tree
isPath :: CellF f => Frame f b r -> Bool
isPath (Run _ _) = True
isPath (Wait c) = case [f | Act f <- toList (toC c)] of
  [] -> True
  [f] -> isPath f
  _ -> False
