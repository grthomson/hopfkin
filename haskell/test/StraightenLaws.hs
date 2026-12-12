-- | Δ11 C: checks for 'Dissect.Straighten'. Normal-form counts per rung, and straightening as the
-- pointer-ST equivalence checker (it preserves pointer-ST logs; it decides their equality).
module StraightenLaws (straightenChecks) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Dissect.Straighten

type Check = (String, Bool, String)

normalForms :: [Pattern] -> Int -> Int
normalForms pats n = Set.size (Set.unions [Map.keysSet (straighten pats p) | p <- posets n])

-- | pointer-ST logs of a linear combination
logsOf :: NormalForm -> Map.Map [Either Int Int] Integer
logsOf nf = Map.filter (/= 0) (Map.unionsWith (+) [Map.map (c *) (pstWords p) | (p, c) <- Map.toList nf])

straightenChecks :: [Check]
straightenChecks =
  [ let got = map (normalForms [twoTwo]) [0 .. 5]
    in ("straighten [2+2]: normal forms are interval orders", got == [1, 1, 2, 5, 15, 53], show got)
  , let got = map (normalForms [twoTwo, threeOne]) [0 .. 5]
    in ("straighten [2+2, 3+1]: normal forms are semiorders (Catalan)", got == [1, 1, 2, 5, 14, 42], show got)
  , let ps = concatMap posets [0 .. 5]
    in ( "straighten [2+2] preserves pointer-ST logs, all posets <= 5"
       , all (\p -> logsOf (straighten [twoTwo] p) == pstWords p) ps, show (length ps) ++ " posets" )
  , let ps = concatMap posets [0 .. 4]
        pairs = [(p, q) | p <- ps, q <- ps]
    in ( "stEquiv decides pointer-ST equality, all pairs <= 4"
       , all (\(p, q) -> stEquiv p q == (pstWords p == pstWords q)) pairs, show (length pairs) ++ " pairs" )
  ]
