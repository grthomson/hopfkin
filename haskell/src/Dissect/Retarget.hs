{-# LANGUAGE DeriveFunctor, TypeOperators #-}
-- | The first-order syntax example from the saved-state conversion.
module Dissect.Retarget (Term(..), Syntax, syntax, abstract, retarget) where

import GHC.Generics (K1(..), Par1(..), R, (:+:)(..), (:*:)(..))
import Dissect.Core ((:||:)(..))
import Dissect.Fold (Mu(..), cata)

-- McBride's generalisation for first-order terms. Nothing is the fresh
-- variable. Binary function symbols are fixed, independently of the names.
data Term a = Name a | App Char (Term a) (Term a) deriving (Eq, Ord, Functor)
type Syntax a = K1 R a :+: ((Par1 :||: Par1) :*: K1 R Char)

syntax :: Term a -> Mu (Syntax a)
syntax (Name a) = In (L1 (K1 a))
syntax (App f x y) = In (R1 ((Par1 (syntax x) :||: Par1 (syntax y)) :*: K1 f))

abstract :: Eq a => Term a -> Syntax a (Term (Maybe a)) -> Term (Maybe a)
abstract target = build
  where
    wanted = fmap Just target
    mark t | t == wanted = Name Nothing
           | otherwise   = t
    build (L1 (K1 a)) = mark (Name (Just a))
    build (R1 ((Par1 l :||: Par1 r) :*: K1 f)) = mark (App f l r)

-- Apply A_new . E_old in one pass over a completed answer. Every old
-- marker expands to the same term, so share its new abstraction.
retarget :: Eq a => Term a -> Term a -> Term (Maybe a) -> Term (Maybe a)
retarget old new = go
  where
    alg = abstract new
    replacement = cata alg (syntax old)
    go (Name Nothing) = replacement
    go (Name (Just a)) = alg (L1 (K1 a))
    go (App f x y) = alg (R1 ((Par1 (go x) :||: Par1 (go y)) :*: K1 f))
