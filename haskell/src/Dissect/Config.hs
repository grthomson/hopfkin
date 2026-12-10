{-# LANGUAGE TypeFamilies, TypeOperators, EmptyCase, KindSignatures, FlexibleContexts,
             UndecidableInstances #-}
-- | Configurations (Lean `Poset.lean`, `SP.lean`, `Comp.lean`): down-closed done sets.
--
-- * ':*:' (seq): Loday–Ronco, @σ(f;g) = σf·g(p) + f(d)·(σg − g(p))@     ('CfgNE' = something done)
-- * ':||:' (par): @σ(f∥g) = σf·σg@
-- * ':.:' (comp): @σ(f∘g) = A_f(g(d), σg − g(d) − g(p), g(p))@ — a /cell/ of the outer functor:
--   configurations are not closed under composition without cells (`compConfig`).
--
-- 'CfgND' (something pending) and 'CfgMid' are exact when components have no empty shapes.
module Dissect.Config
  ( Cfg (..), CfgNE (..), CfgND (..), CfgMid (..), classifyF, expandF
  , CfgF (..), CfgE (..)
  ) where

import Data.Kind (Type)
import GHC.Generics
import Dissect.Core
import Dissect.Cell

data family Cfg (f :: Type -> Type) d p
data family CfgNE (f :: Type -> Type) d p
data family CfgND (f :: Type -> Type) d p
data family CfgMid (f :: Type -> Type) d p

class Positions f => CfgF f where
  toF :: Cfg f d p -> f (Prog d a p)
  fromF :: f (Prog d a p) -> Maybe (Cfg f d p)
  toNE :: CfgNE f d p -> f (Prog d a p)
  fromNE :: f (Prog d a p) -> Maybe (CfgNE f d p)
  toFND :: CfgND f d p -> f (Prog d a p)
  fromFND :: f (Prog d a p) -> Maybe (CfgND f d p)
  toFMid :: CfgMid f d p -> f (Prog d a p)
  fromFMid :: f (Prog d a p) -> Maybe (CfgMid f d p)

class (CfgF f, Enum1 f) => CfgE f where
  enumF :: [d] -> [p] -> [Cfg f d p]
  enumNE :: [d] -> [p] -> [CfgNE f d p]
  enumFND :: [d] -> [p] -> [CfgND f d p]
  enumFMid :: [d] -> [p] -> [CfgMid f d p]

---------------------------------------------------------------------------------------------

data instance Cfg V1 d p
data instance CfgNE V1 d p
data instance CfgND V1 d p
data instance CfgMid V1 d p

instance CfgF V1 where
  toF c = case c of {}
  fromF v = case v of {}
  toNE c = case c of {}
  fromNE v = case v of {}
  toFND c = case c of {}
  fromFND v = case v of {}
  toFMid c = case c of {}
  fromFMid v = case v of {}

data instance Cfg U1 d p = FU
data instance CfgNE U1 d p
data instance CfgND U1 d p
data instance CfgMid U1 d p

instance CfgF U1 where
  toF FU = U1
  fromF U1 = Just FU
  toNE c = case c of {}
  fromNE _ = Nothing
  toFND c = case c of {}
  fromFND _ = Nothing
  toFMid c = case c of {}
  fromFMid _ = Nothing

newtype instance Cfg (K1 i c) d p = FK c
data instance CfgNE (K1 i c) d p
data instance CfgND (K1 i c) d p
data instance CfgMid (K1 i c) d p

instance CfgF (K1 i c) where
  toF (FK c) = K1 c
  fromF (K1 c) = Just (FK c)
  toNE c = case c of {}
  fromNE _ = Nothing
  toFND c = case c of {}
  fromFND _ = Nothing
  toFMid c = case c of {}
  fromFMid _ = Nothing

data instance Cfg Par1 d p = FDone d | FPend p
newtype instance CfgNE Par1 d p = EDone d
newtype instance CfgND Par1 d p = GPend p
data instance CfgMid Par1 d p

instance CfgF Par1 where
  toF (FDone d) = Par1 (Done d)
  toF (FPend p) = Par1 (Pend p)
  fromF (Par1 (Done d)) = Just (FDone d)
  fromF (Par1 (Pend p)) = Just (FPend p)
  fromF _ = Nothing
  toNE (EDone d) = Par1 (Done d)
  fromNE (Par1 (Done d)) = Just (EDone d)
  fromNE _ = Nothing
  toFND (GPend p) = Par1 (Pend p)
  fromFND (Par1 (Pend p)) = Just (GPend p)
  fromFND _ = Nothing
  toFMid c = case c of {}
  fromFMid _ = Nothing

data instance Cfg (f :+: g) d p = FL (Cfg f d p) | FR (Cfg g d p)
data instance CfgNE (f :+: g) d p = EL (CfgNE f d p) | ER (CfgNE g d p)
data instance CfgND (f :+: g) d p = GL (CfgND f d p) | GR (CfgND g d p)
data instance CfgMid (f :+: g) d p = HL (CfgMid f d p) | HR (CfgMid g d p)

instance (CfgF f, CfgF g) => CfgF (f :+: g) where
  toF (FL c) = L1 (toF c)
  toF (FR c) = R1 (toF c)
  fromF (L1 l) = FL <$> fromF l
  fromF (R1 r) = FR <$> fromF r
  toNE (EL c) = L1 (toNE c)
  toNE (ER c) = R1 (toNE c)
  fromNE (L1 l) = EL <$> fromNE l
  fromNE (R1 r) = ER <$> fromNE r
  toFND (GL c) = L1 (toFND c)
  toFND (GR c) = R1 (toFND c)
  fromFND (L1 l) = GL <$> fromFND l
  fromFND (R1 r) = GR <$> fromFND r
  toFMid (HL c) = L1 (toFMid c)
  toFMid (HR c) = R1 (toFMid c)
  fromFMid (L1 l) = HL <$> fromFMid l
  fromFMid (R1 r) = HR <$> fromFMid r

-- sequential: right all pending, or left all done and something on the right done
data instance Cfg (f :*: g) d p = FSL (Cfg f d p) (g p) | FSR (f d) (CfgNE g d p)
data instance CfgNE (f :*: g) d p = ESL (CfgNE f d p) (g p) | ESR (f d) (CfgNE g d p)
data instance CfgND (f :*: g) d p = GSL (Cfg f d p) (g p) | GSR (f d) (CfgMid g d p)
data instance CfgMid (f :*: g) d p = HSL (CfgNE f d p) (g p) | HSR (f d) (CfgMid g d p)

instance (CfgF f, CfgF g) => CfgF (f :*: g) where
  toF (FSL c gp) = toF c :*: fmap Pend gp
  toF (FSR fd c) = fmap Done fd :*: toNE c
  fromF (l :*: r) = case allPend r of
    Just gp -> FSL <$> fromF l <*> pure gp
    Nothing -> FSR <$> allDone l <*> fromNE r
  toNE (ESL c gp) = toNE c :*: fmap Pend gp
  toNE (ESR fd c) = fmap Done fd :*: toNE c
  fromNE (l :*: r) = case allPend r of
    Just gp -> ESL <$> fromNE l <*> pure gp
    Nothing -> ESR <$> allDone l <*> fromNE r
  toFND (GSL c gp) = toF c :*: fmap Pend gp
  toFND (GSR fd c) = fmap Done fd :*: toFMid c
  fromFND (l :*: r) = case allPend r of
    Just gp -> GSL <$> fromF l <*> pure gp
    Nothing -> GSR <$> allDone l <*> fromFMid r
  toFMid (HSL c gp) = toNE c :*: fmap Pend gp
  toFMid (HSR fd c) = fmap Done fd :*: toFMid c
  fromFMid (l :*: r) = case allPend r of
    Just gp -> HSL <$> fromNE l <*> pure gp
    Nothing -> HSR <$> allDone l <*> fromFMid r

-- parallel
data instance Cfg (f :||: g) d p = FPar (Cfg f d p) (Cfg g d p)
data instance CfgNE (f :||: g) d p = EPL (CfgNE f d p) (Cfg g d p) | EPR (f p) (CfgNE g d p)
data instance CfgND (f :||: g) d p = GPL (CfgND f d p) (Cfg g d p) | GPR (f d) (CfgND g d p)
data instance CfgMid (f :||: g) d p
  = HPM (CfgMid f d p) (Cfg g d p) | HPD (f d) (CfgND g d p) | HPP (f p) (CfgNE g d p)

instance (CfgF f, CfgF g) => CfgF (f :||: g) where
  toF (FPar x y) = toF x :||: toF y
  fromF (l :||: r) = FPar <$> fromF l <*> fromF r
  toNE (EPL x y) = toNE x :||: toF y
  toNE (EPR fp y) = fmap Pend fp :||: toNE y
  fromNE (l :||: r) = case allPend l of
    Just fp -> EPR fp <$> fromNE r
    Nothing -> EPL <$> fromNE l <*> fromF r
  toFND (GPL x y) = toFND x :||: toF y
  toFND (GPR fd y) = fmap Done fd :||: toFND y
  fromFND (l :||: r) = case allDone l of
    Just fd -> GPR fd <$> fromFND r
    Nothing -> GPL <$> fromFND l <*> fromF r
  toFMid (HPM x y) = toFMid x :||: toF y
  toFMid (HPD fd y) = fmap Done fd :||: toFND y
  toFMid (HPP fp y) = fmap Pend fp :||: toNE y
  fromFMid (l :||: r) = case (allDone l, allPend l) of
    (Just fd, _) -> HPD fd <$> fromFND r
    (_, Just fp) -> HPP fp <$> fromNE r
    _ -> HPM <$> fromFMid l <*> fromF r

-- composition: an outer *cell* of blocks
newtype instance Cfg ((f :: Type -> Type) :.: g) d p = FC (Cel f (g d) (CfgMid g d p) (g p))
newtype instance CfgNE ((f :: Type -> Type) :.: g) d p = EC (CelNP f (g d) (CfgMid g d p) (g p))
newtype instance CfgND ((f :: Type -> Type) :.: g) d p = GC (CelND f (g d) (CfgMid g d p) (g p))
newtype instance CfgMid ((f :: Type -> Type) :.: g) d p = HC (CelMid f (g d) (CfgMid g d p) (g p))

expandF :: CfgF g => Prog (g d) (CfgMid g d p) (g p) -> g (Prog d a p)
expandF (Done gd) = fmap Done gd
expandF (Act m) = toFMid m
expandF (Pend gp) = fmap Pend gp

classifyF :: CfgF g => g (Prog d a p) -> Maybe (Prog (g d) (CfgMid g d p) (g p))
classifyF l = case (allDone l, allPend l) of
  (Just gd, _) -> Just (Done gd)
  (_, Just gp) -> Just (Pend gp)
  _ -> Act <$> fromFMid l

instance (CellF f, CfgF g) => CfgF (f :.: g) where
  toF (FC c) = Comp1 (fmap expandF (toC c))
  fromF (Comp1 x) = FC <$> (traverse classifyF x >>= fromC)
  toNE (EC c) = Comp1 (fmap expandF (toNP c))
  fromNE (Comp1 x) = EC <$> (traverse classifyF x >>= fromNP)
  toFND (GC c) = Comp1 (fmap expandF (toND c))
  fromFND (Comp1 x) = GC <$> (traverse classifyF x >>= fromND)
  toFMid (HC c) = Comp1 (fmap expandF (toMid c))
  fromFMid (Comp1 x) = HC <$> (traverse classifyF x >>= fromMid)
