-- | Faà di Bruno on chain products, the module characterisation, and δ_mod (paper §5).
-- Power series are truncated coefficient lists; a chain product C_{l1}∥…∥C_{lk} pairs with a
-- series s as s_{l1}⋯s_{lk} (∅ ↦ 1). Sym: f = 1 + Σ h_n ξ^n; Faà di Bruno: g = ξ + Σ_{n≥2} b_n ξ^n.
module HopfLaws (hopfChecks, phiConn, phiAll, phiConnUnweighted) where

import qualified Data.Map.Strict as M
import Dissect.Hopf

nMax :: Int
nMax = 6

type Series = [Rational]

mulS :: Series -> Series -> Series
mulS f g = [sum [f !! i * g !! (k - i) | i <- [0 .. k]] | k <- [0 .. nMax]]

-- | f ∘ g for g with zero constant term
compS :: Series -> Series -> Series
compS f g = foldr (zipWith (+)) (replicate (nMax + 1) 0)
  [map (f !! k *) (iterate (mulS g) one !! k) | k <- [0 .. nMax]]
  where one = 1 : replicate nMax 0

pairS :: Series -> Ord' -> Maybe Rational
pairS s o = product . map (s !!) <$> chainLengths o

pairT :: Series -> Series -> Ten -> Maybe Rational
pairT s t m = sum <$> mapM (\((a, b), c) -> (\x y -> c * x * y) <$> pairS s a <*> pairS t b) (M.toList m)

fs, gs :: [Series]
fs = [[1, 2, -1, 3, 1 / 2, -2, 5], [1, -3, 1, 2, -1, 4, 1], [1, 1, 1, 1, 1, 1, 1]]
gs = [[0, 1, 2, -1, 3, 1, -2], [0, 1, -1, 1 / 3, 2, -3, 1], [0, 1, 1, 1, 1, 1, 1]]

chainProducts :: [Ord']
chainProducts = [o | n <- [0 .. nMax], o <- ordersOf n, isChainProduct o]

-- | δ_mod is coassociative
coassocMod :: Ord' -> Bool
coassocMod o = l == r
  where l = tsum [((a, b, c), x * y) | ((q, c), x) <- M.toList (deltaMod o), ((a, b), y) <- M.toList (deltaMod q)]
        r = tsum [((a, b, c), x * y) | ((a, q), x) <- M.toList (deltaMod o), ((b, c), y) <- M.toList (deltaMod q)]

-- | candidate maps (H_ch, ∥, δ) → (H, ∥, δ_mod): C_n ↦ Σ weight(P) P over a class of orders
phiWith :: (Ord' -> Bool) -> (Ord' -> Rational) -> Int -> Vec
phiWith keep w n = vec [(p, w p) | p <- ordersOf n, keep p]

phiConn, phiAll, phiConnUnweighted :: Int -> Vec
phiConn = phiWith connected (\p -> 1 / fromIntegral (autCount p))
phiAll = phiWith (const True) (\p -> 1 / fromIntegral (autCount p))
phiConnUnweighted = phiWith connected (const 1)

-- | is φ a bialgebra map at C_n: δ_mod(φ C_n) = (φ⊗φ)(δ C_n)?
bialgMap :: (Int -> Vec) -> Int -> Bool
bialgMap phi n = lhs == rhs
  where ext o = maybe M.empty (foldr (vpar . phi) (vec [(empty, 1)])) (chainLengths o)
        lhs = tsum [(k, c * d) | (p, c) <- M.toList (phi n), (k, d) <- M.toList (deltaMod p)]
        rhs = tsum [((a', b'), c * x * y) | ((a, b), c) <- M.toList (deltaG (chain n))
                   , (a', x) <- M.toList (ext a), (b', y) <- M.toList (ext b)]

-- | V: a < b, a < c
v3 :: Ord'
v3 = sq point (par point point)

hopfChecks :: [(String, Bool, String)]
hopfChecks =
  [ ( "Δ and δ map chain products (size ≤ 6) to chain products"
    , all (\o -> all (\(a, b) -> isChainProduct a && isChainProduct b) (M.keys (delta o) ++ M.keys (deltaG o))) chainProducts
    , show (length chainProducts) ++ " chain products" )
  , ( "(A) ⟨ΔP, f⊗f'⟩ = ⟨P, f·f'⟩ (Sym, multiplication), chain products ≤ 6"
    , and [pairT f f' (delta o) == pairS (mulS f f') o | o <- chainProducts, f <- fs, f' <- fs], "" )
  , ( "(B) ⟨δP, g⊗g'⟩ = ⟨P, g∘g'⟩ (Faà di Bruno, left factor outer), chain products ≤ 6"
    , and [pairT g g' (deltaG o) == pairS (compS g g') o | o <- chainProducts, g <- gs, g' <- gs], "" )
  , ( "(B) the flipped convention ⟨δP, g'⊗g⟩ = ⟨P, g∘g'⟩ fails (fails, as expected)"
    , not (and [pairT g' g (deltaG o) == pairS (compS g g') o | o <- chainProducts, g <- gs, g' <- gs]), "" )
  , ( "(B) δ[x] = [x]⊗[x], δ∅ = ∅⊗∅; ε_Δ[x] = 0 ≠ 1 = ε_Δ∅"
    , deltaG point == M.fromList [((point, point), 1)] && deltaG empty == M.fromList [((empty, empty), 1)], "" )
  , ( "(C) ⟨δP, f⊗g⟩ = ⟨P, f∘g⟩ (Sym ⊗ Faà di Bruno, composition), chain products ≤ 6"
    , and [pairT f g (deltaG o) == pairS (compS f g) o | o <- chainProducts, f <- fs, g <- gs], "" )
  , ( "(D) every grouping has module classes ⇔ ∥-product of chains, orders ≤ 6"
    , and [allModular o == isChainProduct o | n <- [0 .. 6], o <- ordersOf n]
    , show (sum [length (ordersOf n) | n <- [0 .. 6]]) ++ " orders" )
  , ( "antipode by groupings = recursive antipode, orders ≤ 5"
    , and [antipodeG o == antipodeRec o | n <- [0 .. 5], o <- ordersOf n], "" )
  , ( "cointeraction (Δ⊗id)δ = m13(δ⊗δ)Δ, orders ≤ 5"
    , and [uncurry (==) (coint o) | n <- [0 .. 5], o <- ordersOf n], "" )
  , ( "worked examples on V: Δ(V), δ(V), S(V) as stated"
    , delta v3 == tsum [((empty, v3), 1), ((point, par point point), 1), ((chain 2, point), 2), ((v3, empty), 1)]
      && deltaG v3 == tsum [((v3, parAll [point, point, point]), 1), ((chain 2, par (chain 2) point), 2), ((point, v3), 1)]
      && antipodeRec v3 == vec [(v3, -1), (par (chain 2) point, 2), (parAll [point, point, point], -1)]
    , "" )
  , ( "(E) δ_mod coassociative, orders ≤ 5", and [coassocMod o | n <- [0 .. 5], o <- ordersOf n], "" )
  , ( "(E) δ_mod ∥-multiplicative, |P|+|Q| ≤ 5"
    , and [ deltaMod (par p q) == tsum [((par a c, par b d), x * y) | ((a, b), x) <- M.toList (deltaMod p), ((c, d), y) <- M.toList (deltaMod q)]
          | n <- [1 .. 4], m <- [1 .. 5 - n], p <- ordersOf n, q <- ordersOf m ], "" )
  , ( "(E) C_n ↦ Σ_{P connected} P/|Aut P| is a bialgebra map into (H, ∥, δ_mod), n ≤ 5"
    , all (bialgMap phiConn) [1 .. 5], "" )
  , ( "(E) with all orders (incl. disconnected) it fails at n = 2 (fails, as expected)"
    , not (bialgMap phiAll 2), "" )
  , ( "(E) with connected orders, unweighted, it fails at n = 4 (fails, as expected)"
    , all (bialgMap phiConnUnweighted) [1 .. 3] && not (bialgMap phiConnUnweighted 4), "" )
  ]
