-- | Worked examples on V (a<b, a<c), the cointeraction on V expanded, and two searches:
--   (E) maps C_n ↦ Σ_P w(P) P from (H_ch, ∥, δ) to (H, ∥, δ_mod): the affine space of w at each n;
--   (F) graded ∥-multiplicative maps Ψ: H → H_ch compatible with Δ and δ, with Ψ[x] = [x].
-- Both reduce, degree by degree, to linear systems over Q (the new unknowns occur linearly).
module Main (main) where

import qualified Data.Map.Strict as M
import System.IO (hSetEncoding, stdout, utf8)
import Dissect.Hopf

-- linear algebra over Q ------------------------------------------------------------------------

echelon :: [[Rational]] -> [[Rational]]
echelon rs = case filter (any (/= 0)) rs of
  [] -> []
  nz -> let c = minimum (map lead nz)
            (pre, p : post) = break ((== c) . lead) nz
            elim r = if r !! c == 0 then r else zipWith (\x y -> x - (r !! c / p !! c) * y) r p
        in p : echelon (map elim (pre ++ post))
  where lead = length . takeWhile (== 0)

-- | solve A u = b: (rank A, consistent, one solution with free variables 0)
solve :: Int -> [([Rational], Rational)] -> (Int, Bool, [Rational])
solve m eqs = (length ea, length ea == length eab, sol)
  where ea = echelon [a | (a, _) <- eqs]
        eab = echelon [a ++ [b] | (a, b) <- eqs]
        sol = foldr step (replicate m 0) eab
        step row x = let c = length (takeWhile (== 0) row) in
          if c >= m then x else
            let v = (last row - sum [row !! j * x !! j | j <- [c + 1 .. m - 1]]) / row !! c
            in take c x ++ [v] ++ drop (c + 1) x

-- | an affine map Q^m → (Map k Q), given as a function; returns the system r(u) = 0
system :: Ord k => Int -> ([Rational] -> M.Map k Rational) -> [([Rational], Rational)]
system m r = [([M.findWithDefault 0 k (cols !! j) | j <- [0 .. m - 1]], negate (M.findWithDefault 0 k r0)) | k <- keys]
  where r0 = r (replicate m 0)
        cols = [M.filter (/= 0) (M.unionWith (+) (r (unit j)) (M.map negate r0)) | j <- [0 .. m - 1]]
        unit j = [if i == j then 1 else 0 | i <- [0 .. m - 1]]
        keys = M.keys (M.unions (r0 : cols))

tsub :: Ord k => M.Map k Rational -> M.Map k Rational -> M.Map k Rational
tsub a b = M.filter (/= 0) (M.unionWith (+) a (M.map negate b))

applyT :: (Ord' -> Ten) -> Vec -> Ten
applyT f v = tsum [(k, c * d) | (p, c) <- M.toList v, (k, d) <- M.toList (f p)]

tensorV :: (Ord' -> Vec) -> Ten -> Ten
tensorV phi t = tsum [((a', b'), c * x * y) | ((a, b), c) <- M.toList t, (a', x) <- M.toList (phi a), (b', y) <- M.toList (phi b)]

-- (E) ------------------------------------------------------------------------------------------

-- | φ on chain products, from its values on chains
extCh :: M.Map Int Vec -> Ord' -> Vec
extCh phi o = maybe M.empty (foldr (vpar . (phi M.!)) (vec [(empty, 1)])) (chainLengths o)

-- | the candidate: C_n ↦ Σ_{P connected, n events} P / |Aut P|
phiConn :: Int -> Vec
phiConn n = vec [(p, 1 / fromIntegral (autCount p)) | p <- ordersOf n, connected p]

-- | with φ(C_k) = phiConn k for k < n, the solutions φ(C_n): dimension, whether phiConn n is one,
-- whether every solution vanishes on disconnected orders, and the number of prime connected
-- orders (whose only module groupings are the two trivial ones)
searchE :: Int -> IO ()
searchE top = mapM_ step [2 .. top]
  where
    step n = do
      let ps = ordersOf n
          m = length ps
          phi u = M.insert n (vec (zip ps u)) (M.fromList [(k, phiConn k) | k <- [0 .. n - 1]])
          r u = tsub (applyT deltaMod (phi u M.! n)) (tensorV (extCh (phi u)) (deltaG (chain n)))
          eqs = system m r
          (rk, ok, _) = solve m eqs
          candOk = M.null (r [M.findWithDefault 0 p (phiConn n) | p <- ps])
          -- disconnected coordinates are forced to 0: adding e_p as an equation does not raise the rank
          forced p = let (rk', _, _) = solve m (eqs ++ [([if q == p then 1 else 0 | q <- ps], 0)]) in rk' == rk
          primes = length [p | p <- ps, connected p, M.size (deltaMod p) == 2]
      putStrLn ("  n=" ++ show n ++ ": " ++ show m ++ " orders, consistent " ++ show ok
                ++ ", solution space dim " ++ show (m - rk) ++ ", prime connected orders " ++ show primes
                ++ ", 1/|Aut| on connected is a solution " ++ show candOk
                ++ ", disconnected weights forced 0 " ++ show (all forced (filter (not . connected) ps)))

-- (F) ------------------------------------------------------------------------------------------

searchF :: Int -> IO ()
searchF top = go 2 (M.fromList [(point, vec [(point, 1)])])
  where
    psiOf psi o = foldr vpar (vec [(empty, 1)]) [psi M.! restrictO o c | c <- components o]
    go n psi | n > top = putStrLn ("  consistent up to n=" ++ show top)
    go n psi = do
      let ps = filter connected (ordersOf n)
          lam = filter isChainProduct (ordersOf n)
          m = length ps * length lam
          cand u = foldr (\(i, p) -> M.insert p (vec (zip lam (take (length lam) (drop (i * length lam) u)))))
                         psi (zip [0 ..] ps)
          r u = let ps' = cand u; f = psiOf ps' in
                tsum (concat
                  [ [((0 :: Int, i, k), c) | (k, c) <- M.toList (tsub (applyT delta (f p)) (tensorV f (delta p)))]
                    ++ [((1, i, k), c) | (k, c) <- M.toList (tsub (applyT deltaG (f p)) (tensorV f (deltaG p)))]
                  | (i, p) <- zip [0 :: Int ..] ps ])
          (rk, ok, sol) = solve m (system m r)
      putStrLn ("  n=" ++ show n ++ ": " ++ show (length ps) ++ " connected orders × " ++ show (length lam)
                ++ " chain products = " ++ show m ++ " unknowns, rank " ++ show rk ++ ", consistent " ++ show ok
                ++ ", solution space dim " ++ show (m - rk))
      if ok then go (n + 1) (cand sol) else putStrLn ("  no solution at n=" ++ show n)

-- main -----------------------------------------------------------------------------------------

v :: Ord'
v = sq point (par point point)

main :: IO ()
main = do
  hSetEncoding stdout utf8
  putStrLn "V = [a];([b]∥[c]) (a<b, a<c)"
  putStrLn ("Δ(V) = " ++ showT (delta v))
  putStrLn ("δ(V) = " ++ showT (deltaG v))
  putStrLn ("S(V) by groupings = " ++ showV (antipodeG v))
  putStrLn ("S(V) recursive    = " ++ showV (antipodeRec v))
  putStrLn "groupings of V (classes, quotient, blocks, all classes modules?):"
  mapM_ (\(p, q, b) -> putStrLn ("  " ++ show p ++ "  " ++ showO q ++ " ⊗ " ++ showO b ++ "  " ++ show (all (isModule v) p)))
        (groupings v)
  let (l, r) = coint v
      sh m = mapM_ (\((a, b, c), k) -> putStrLn ("    " ++ showQ k ++ "  " ++ showO a ++ " ⊗ " ++ showO b ++ " ⊗ " ++ showO c)) (M.toList m)
  putStrLn "cointeraction on V, (Δ⊗id)δ(V):" >> sh l
  putStrLn "  m13(δ⊗δ)Δ(V):" >> sh r
  putStrLn ("  equal: " ++ show (l == r) ++ ", " ++ showQ (sum (M.elems l)) ++ " terms with multiplicity")
  putStrLn "  by cut D of V, m13(δ⊗δ)(V|D ⊗ V|Dᶜ):"
  mapM_ (\((a, b), c) -> putStrLn ("    D: " ++ showQ c ++ " × " ++ showO a ++ " | " ++ showO b ++ "  ↦  "
          ++ showQ (sum [x * y | (_, x) <- M.toList (deltaG a), (_, y) <- M.toList (deltaG b)]) ++ " terms"))
        (M.toList (delta v))
  putStrLn "(E) weights w with C_n ↦ Σ w(P) P a bialgebra map (H_ch, ∥, δ) → (H, ∥, δ_mod):"
  searchE 5
  putStrLn "(F) graded double-bialgebra maps Ψ: H → H_ch with Ψ[x] = [x]:"
  searchF 5
