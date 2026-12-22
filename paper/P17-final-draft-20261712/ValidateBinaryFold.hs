-- ghc -ignore-dot-ghci BinaryFold.hs ValidateBinaryFold.hs -e ValidateBinaryFold.validate
module ValidateBinaryFold where
import Main hiding (main)
import Control.Monad (unless, forM_)
import Data.List (nub, subsequences, (\\))

type Path = [Bool]
type Endpoint = (Path, Bool)  -- False starts a node, True finishes it
type Cut = [Endpoint]

tree :: Tree
tree = T (Bin Times (add 2 3) (add 4 5))
  where add x y = T (Bin Plus (T (Lit x)) (T (Lit y)))

endpoints :: [Endpoint]
endpoints = [(p,f) | n <- [0..2], p <- sequence (replicate n [False,True]), f <- [False,True]]

requires :: Endpoint -> [Endpoint]
requires (p,True) = [(p,False)]
requires (p,False) = [(p ++ [d], True) | length p < 2, d <- [False,True]]

enabled :: Cut -> [Endpoint]
enabled c = [e | e <- endpoints \\ c, all (flip elem c) (requires e)]

cuts :: [Cut]
cuts = [c | c <- subsequences endpoints, all (all (flip elem c) . requires) c]

-- Interpret each ideal directly, without executing the machine.
view :: Cut -> State Integer
view c = go [] tree
  where
    go p t@(T l)
      | elem (p,True) c = Done (eval args)
      | elem (p,False) c = Active args
      | otherwise = case l of
          Lit _ -> Fresh t
          Bin op x y -> case (go (p++[False]) x, go (p++[True]) y) of
            (Fresh _,Fresh _) -> Fresh t
            (a,b) -> Children op a b
      where args = fmapLayer value l
    value (T l) = eval (fmapLayer value l)

fmapLayer :: (a -> b) -> Layer a -> Layer b
fmapLayer _ (Lit n) = Lit n
fmapLayer f (Bin op x y) = Bin op (f x) (f y)

-- Antichain case. A variable holds a result or a running application.
data Term x = Var x | Node (Layer (Term x)) deriving (Eq,Show)

bindTerm :: Term x -> (x -> Term y) -> Term y
bindTerm (Var x) f = f x
bindTerm (Node l) f = Node (fmapLayer (flip bindTerm f) l)

-- Project onto the quiet siblings used by a single-running-call stack.
quiet :: Term (Either b (Layer b)) -> Maybe (Term b)
quiet (Var (Left b)) = Just (Var b)
quiet (Var (Right _)) = Nothing
quiet (Node (Lit n)) = Just (Node (Lit n))
quiet (Node (Bin op x y)) = (\l r -> Node (Bin op l r)) <$> quiet x <*> quiet y

encode :: State b -> Term (Either b (Layer b))
encode (Done b) = Var (Left b)
encode (Active l) = Var (Right l)
encode (Children op l r) = Node (Bin op (encode l) (encode r))
encode (Fresh (T l)) = Node (fmapLayer (encode . Fresh) l)

decode :: Term (Either b (Layer b)) -> State b
decode (Var (Left b)) = Done b
decode (Var (Right l)) = Active l
decode (Node (Lit n)) = Fresh (T (Lit n))
decode (Node (Bin op l r)) = case (decode l, decode r) of
  (Fresh x, Fresh y) -> Fresh (T (Bin op x y))
  (x,y) -> Children op x y

same :: Eq a => [a] -> [a] -> Bool
same xs ys = null (xs \\ ys) && null (ys \\ xs)

runs :: State Integer -> Integer
runs (Done 45) = 1
runs m = case moves eval m of
  [] -> error ("bad terminal state " ++ show m)
  ms -> sum (map runs ms)

validate :: IO ()
validate = do
  let check label ok = unless ok (error label)
      states = map view cuts
      bit = convert (flip mod 2)
  check "state count" (length cuts == 123 && length (nub (map (convert (const ())) states)) == 123)
  forM_ cuts $ \c -> do
    let m = view c
        es = enabled c
        test label = check (label ++ " at " ++ show c)
    forM_ [0..length endpoints + 1] $ \k -> do
      let expected = [view (ds ++ c) | ds <- subsequences es, length ds == k]
      test ("steps " ++ show k) (same (steps eval k m) expected)
      test ("fusion " ++ show k) (same (steps parity k (bit m)) (map bit expected))
      test ("erasure " ++ show k) (same (steps (const ()) k (convert (const ()) m))
                                          (map (convert (const ())) expected))
    test "independent" (same (pairs eval m) (steps eval 2 m))
    test "causal" (same (exposing eval m)
      [(view (e:c), view (f:e:c)) | e <- es, f <- enabled (e:c) \\ es])
    test "free terms" (decode (encode m) == m)
    let closed = all (\(p,_) -> elem (p,True) c) c
    case quiet (encode m) of
      Nothing -> test "running application" (not closed)
      Just t -> do
        test "quiet round trip" (closed && decode (bindTerm t (Var . Left)) == m)
        let f b = Node (Bin Plus (Var b) (Node (Lit 0)))
            g b = Var (b * 2)
        test "substitution" (bindTerm t Var == t &&
          bindTerm (bindTerm t f) g == bindTerm t (\b -> bindTerm (f b) g))
    test "resume" (finish eval m == Just 45 && finish parity (bit m) == Just 1)
  let n = runs (Fresh tree)
  check ("unexpected run count " ++ show n) (n == 33264)
  putStrLn ("OK: 123 cuts, step sizes 0..15, fusion, erasure, pairs, enabling, terms, resumption, "
            ++ show n ++ " maximal runs")
