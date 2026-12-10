{-# LANGUAGE TypeFamilies, TypeOperators, EmptyCase, KindSignatures, ScopedTypeVariables,
             FlexibleContexts, UndecidableInstances #-}
-- | Cells (Lean `Cell.lean`, `CellLaws.lean`, `Comp.lean`): the types are data families over
-- the generic constructors, one equation per Lean law:
--
-- * sum:        @A(f+g) = A f + A g@
-- * ':*:' (seq): @A(f;g) = (A f − f(d))·g(p) + f(d)·A g@                 ('CelND' = not all done)
-- * ':||:' (par): @A(f∥g) = A f · A g@
-- * ':.:' (comp): @A(f∘g) = A_f(g(d), A_g − g(d) − g(p), g(p))@        ('CelMid' = neither)
--
-- 'CelNP' (not all pending) and 'CelMid' are exact when every component under ':.:' has no
-- empty shapes (the Lean hypothesis @q(0) = 0@, `compCell`'s `hne`).
module Dissect.Cell
  ( Cel (..), CelND (..), CelNP (..), CelMid (..), expand, classify
  , CellF (..), CellE (..)
  ) where

import Data.Kind (Type)
import GHC.Generics
import Dissect.Core

data family Cel (f :: Type -> Type) d a p
data family CelND (f :: Type -> Type) d a p
data family CelNP (f :: Type -> Type) d a p
data family CelMid (f :: Type -> Type) d a p

-- | each family as labellings: @to*@ forgets the structure, @from*@ validates
class Positions f => CellF f where
  toC :: Cel f d a p -> f (Prog d a p)
  fromC :: f (Prog d a p) -> Maybe (Cel f d a p)
  toND :: CelND f d a p -> f (Prog d a p)
  fromND :: f (Prog d a p) -> Maybe (CelND f d a p)
  toNP :: CelNP f d a p -> f (Prog d a p)
  fromNP :: f (Prog d a p) -> Maybe (CelNP f d a p)
  toMid :: CelMid f d a p -> f (Prog d a p)
  fromMid :: f (Prog d a p) -> Maybe (CelMid f d a p)

-- | structural enumeration of each family (independent of the labellings)
class (CellF f, Enum1 f) => CellE f where
  enumC :: [d] -> [a] -> [p] -> [Cel f d a p]
  enumND :: [d] -> [a] -> [p] -> [CelND f d a p]
  enumNP :: [d] -> [a] -> [p] -> [CelNP f d a p]
  enumMid :: [d] -> [a] -> [p] -> [CelMid f d a p]

---------------------------------------------------------------------------------------------
-- V1, U1, K1: no positions (all done = all pending; nothing is not-done, not-pending or mid)

data instance Cel V1 d a p
data instance CelND V1 d a p
data instance CelNP V1 d a p
data instance CelMid V1 d a p

instance CellF V1 where
  toC c = case c of {}
  fromC v = case v of {}
  toND c = case c of {}
  fromND v = case v of {}
  toNP c = case c of {}
  fromNP v = case v of {}
  toMid c = case c of {}
  fromMid v = case v of {}

data instance Cel U1 d a p = CU
data instance CelND U1 d a p
data instance CelNP U1 d a p
data instance CelMid U1 d a p

instance CellF U1 where
  toC CU = U1
  fromC U1 = Just CU
  toND c = case c of {}
  fromND _ = Nothing
  toNP c = case c of {}
  fromNP _ = Nothing
  toMid c = case c of {}
  fromMid _ = Nothing

newtype instance Cel (K1 i c) d a p = CK c
data instance CelND (K1 i c) d a p
data instance CelNP (K1 i c) d a p
data instance CelMid (K1 i c) d a p

instance CellF (K1 i c) where
  toC (CK c) = K1 c
  fromC (K1 c) = Just (CK c)
  toND c = case c of {}
  fromND _ = Nothing
  toNP c = case c of {}
  fromNP _ = Nothing
  toMid c = case c of {}
  fromMid _ = Nothing

---------------------------------------------------------------------------------------------
-- Par1: one position

newtype instance Cel Par1 d a p = CP (Prog d a p)
data instance CelND Par1 d a p = NAct a | NPend p
data instance CelNP Par1 d a p = PDone d | PAct a
newtype instance CelMid Par1 d a p = MAct a

instance CellF Par1 where
  toC (CP x) = Par1 x
  fromC (Par1 x) = Just (CP x)
  toND (NAct a) = Par1 (Act a)
  toND (NPend p) = Par1 (Pend p)
  fromND (Par1 (Act a)) = Just (NAct a)
  fromND (Par1 (Pend p)) = Just (NPend p)
  fromND _ = Nothing
  toNP (PDone d) = Par1 (Done d)
  toNP (PAct a) = Par1 (Act a)
  fromNP (Par1 (Done d)) = Just (PDone d)
  fromNP (Par1 (Act a)) = Just (PAct a)
  fromNP _ = Nothing
  toMid (MAct a) = Par1 (Act a)
  fromMid (Par1 (Act a)) = Just (MAct a)
  fromMid _ = Nothing

---------------------------------------------------------------------------------------------
-- sums

data instance Cel (f :+: g) d a p = CL (Cel f d a p) | CR (Cel g d a p)
data instance CelND (f :+: g) d a p = NL (CelND f d a p) | NR (CelND g d a p)
data instance CelNP (f :+: g) d a p = PL (CelNP f d a p) | PR (CelNP g d a p)
data instance CelMid (f :+: g) d a p = ML (CelMid f d a p) | MR (CelMid g d a p)

instance (CellF f, CellF g) => CellF (f :+: g) where
  toC (CL c) = L1 (toC c)
  toC (CR c) = R1 (toC c)
  fromC (L1 l) = CL <$> fromC l
  fromC (R1 r) = CR <$> fromC r
  toND (NL c) = L1 (toND c)
  toND (NR c) = R1 (toND c)
  fromND (L1 l) = NL <$> fromND l
  fromND (R1 r) = NR <$> fromND r
  toNP (PL c) = L1 (toNP c)
  toNP (PR c) = R1 (toNP c)
  fromNP (L1 l) = PL <$> fromNP l
  fromNP (R1 r) = PR <$> fromNP r
  toMid (ML c) = L1 (toMid c)
  toMid (MR c) = R1 (toMid c)
  fromMid (L1 l) = ML <$> fromMid l
  fromMid (R1 r) = MR <$> fromMid r

---------------------------------------------------------------------------------------------
-- sequential: left not all done (right all pending), or left all done

data instance Cel (f :*: g) d a p = CSL (CelND f d a p) (g p) | CSR (f d) (Cel g d a p)
data instance CelND (f :*: g) d a p = NSL (CelND f d a p) (g p) | NSR (f d) (CelND g d a p)
data instance CelNP (f :*: g) d a p = PSL (CelMid f d a p) (g p) | PSR (f d) (Cel g d a p)
data instance CelMid (f :*: g) d a p = MSL (CelMid f d a p) (g p) | MSR (f d) (CelND g d a p)

instance (CellF f, CellF g) => CellF (f :*: g) where
  toC (CSL c gp) = toND c :*: fmap Pend gp
  toC (CSR fd c) = fmap Done fd :*: toC c
  fromC (l :*: r) = case allDone l of
    Just fd -> CSR fd <$> fromC r
    Nothing -> CSL <$> fromND l <*> allPend r
  toND (NSL c gp) = toND c :*: fmap Pend gp
  toND (NSR fd c) = fmap Done fd :*: toND c
  fromND (l :*: r) = case allDone l of
    Just fd -> NSR fd <$> fromND r
    Nothing -> NSL <$> fromND l <*> allPend r
  toNP (PSL c gp) = toMid c :*: fmap Pend gp
  toNP (PSR fd c) = fmap Done fd :*: toC c
  fromNP (l :*: r) = case allDone l of
    Just fd -> PSR fd <$> fromC r
    Nothing -> PSL <$> fromMid l <*> allPend r
  toMid (MSL c gp) = toMid c :*: fmap Pend gp
  toMid (MSR fd c) = fmap Done fd :*: toND c
  fromMid (l :*: r) = case allDone l of
    Just fd -> MSR fd <$> fromND r
    Nothing -> MSL <$> fromMid l <*> allPend r

---------------------------------------------------------------------------------------------
-- parallel: multiplicative

data instance Cel (f :||: g) d a p = CPar (Cel f d a p) (Cel g d a p)
data instance CelND (f :||: g) d a p = NPL (CelND f d a p) (Cel g d a p) | NPR (f d) (CelND g d a p)
data instance CelNP (f :||: g) d a p = PPL (CelNP f d a p) (Cel g d a p) | PPR (f p) (CelNP g d a p)
data instance CelMid (f :||: g) d a p
  = MPM (CelMid f d a p) (Cel g d a p) | MPD (f d) (CelND g d a p) | MPP (f p) (CelNP g d a p)

instance (CellF f, CellF g) => CellF (f :||: g) where
  toC (CPar x y) = toC x :||: toC y
  fromC (l :||: r) = CPar <$> fromC l <*> fromC r
  toND (NPL x y) = toND x :||: toC y
  toND (NPR fd y) = fmap Done fd :||: toND y
  fromND (l :||: r) = case allDone l of
    Just fd -> NPR fd <$> fromND r
    Nothing -> NPL <$> fromND l <*> fromC r
  toNP (PPL x y) = toNP x :||: toC y
  toNP (PPR fp y) = fmap Pend fp :||: toNP y
  fromNP (l :||: r) = case allPend l of
    Just fp -> PPR fp <$> fromNP r
    Nothing -> PPL <$> fromNP l <*> fromC r
  toMid (MPM x y) = toMid x :||: toC y
  toMid (MPD fd y) = fmap Done fd :||: toND y
  toMid (MPP fp y) = fmap Pend fp :||: toNP y
  fromMid (l :||: r) = case (allDone l, allPend l) of
    (Just fd, _) -> MPD fd <$> fromND r
    (_, Just fp) -> MPP fp <$> fromNP r
    _ -> MPM <$> fromMid l <*> fromC r

---------------------------------------------------------------------------------------------
-- composition: an outer cell whose done / active / pending positions hold a done block, a
-- started-not-done block, a pending block

newtype instance Cel ((f :: Type -> Type) :.: g) d a p = CC (Cel f (g d) (CelMid g d a p) (g p))
newtype instance CelND ((f :: Type -> Type) :.: g) d a p = NC (CelND f (g d) (CelMid g d a p) (g p))
newtype instance CelNP ((f :: Type -> Type) :.: g) d a p = PC (CelNP f (g d) (CelMid g d a p) (g p))
newtype instance CelMid ((f :: Type -> Type) :.: g) d a p = MC (CelMid f (g d) (CelMid g d a p) (g p))

-- | a block's labels from its class
expand :: CellF g => Prog (g d) (CelMid g d a p) (g p) -> g (Prog d a p)
expand (Done gd) = fmap Done gd
expand (Act m) = toMid m
expand (Pend gp) = fmap Pend gp

-- | a block's class: done, pending, or started-not-done
classify :: CellF g => g (Prog d a p) -> Maybe (Prog (g d) (CelMid g d a p) (g p))
classify l = case (allDone l, allPend l) of
  (Just gd, _) -> Just (Done gd)
  (_, Just gp) -> Just (Pend gp)
  _ -> Act <$> fromMid l

instance (CellF f, CellF g) => CellF (f :.: g) where
  toC (CC c) = Comp1 (fmap expand (toC c))
  fromC (Comp1 x) = CC <$> (traverse classify x >>= fromC)
  toND (NC c) = Comp1 (fmap expand (toND c))
  fromND (Comp1 x) = NC <$> (traverse classify x >>= fromND)
  toNP (PC c) = Comp1 (fmap expand (toNP c))
  fromNP (Comp1 x) = PC <$> (traverse classify x >>= fromNP)
  toMid (MC c) = Comp1 (fmap expand (toMid c))
  fromMid (Comp1 x) = MC <$> (traverse classify x >>= fromMid)
