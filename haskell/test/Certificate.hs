-- Print the finite tables used in RefinementCounts. Lean checks every
-- transition again against its own masks and rejects missing entries.
module Main where
import OrderOracle
import Data.Bits (bit)
import qualified Data.Set as S
import qualified Data.Map.Strict as M

certificate :: Order Int -> [[(Integer,Integer)]]
certificate p = reverse [map row (M.keys layer) | layer <- frontiers graph]
  where graph = split p
        row d = (sum [bit (i + if u == Finish then M.size p else 0)
                     | (i,u) <- M.keys r], extensions r)
          where r = residual graph d

main :: IO ()
main = do
  mapM_ print refinementChecks
  print (M.toAscList (byBreaks p7))
  mapM_ (print . certificate) [p4,q4,p7,q7]
