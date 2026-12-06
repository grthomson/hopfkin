-- Static instance sets I(u): executable definitions and checks (theorems: InstancesThm.lean)
import Hopfkin.Core.Eval

namespace Hopfkin

/-- a copy chain: the duplication sites one runtime copy passes through, innermost first -/
abbrev Chain := List Site

/-- instances of hole `u` occurring in a term (syntactic) -/
def instances (u : Nat) : Tm → List Inst
  | .pair a b       => instances u a ++ instances u b
  | .box t          => instances u t
  | .letbox _ _ t s => instances u t ++ instances u s
  | .ite _ t s      => instances u t ++ instances u s
  | .hole w i       => if w = u then [i] else []
  | .eff _ t        => instances u t
  | .rep _ _ t      => instances u t
  | _               => []

/-- the iteration sites of a `rep` node with k iterations: one single-site chain per run -/
def iters (b k : Nat) : List Chain := (List.range k).map fun i => [(b, i)]

/-- nesting δ on chains: a copy at an inner site, then a copy at the enclosing site -/
def join (A B : List Chain) : List Chain := B.flatMap fun b => A.map (· ++ b)

/-- `I × C`: every instance extended by every copy chain -/
def cross (I : List Inst) (C : List Chain) : List Inst := C.flatMap fun c => I.map (·.union c)

/-- Copy chains of a value bound to `x` at the let-box with node id `b`: one per runtime copy
(so the count is `grade x`, see `chains_length`). An occurrence inside the bound term of
`letbox y = t in u` is copied again at each site of `y` (promotion). -/
def chains (x b : Nat) : Nat → Tm → List Chain
  | k, .var y          => if x = y then [[(b, k)]] else []
  | k, .pair a c       => chains x b k a ++ chains x b (k + occ x a) c
  | k, .box t          => chains x b k t
  | k, .letbox c y t u =>
      join (chains x b k t) (chains y c 0 u) ++ (if x = y then [] else chains x b (k + occ x t) u)
  | k, .ite _ t u      => chains x b k t ++ chains x b (k + occ x t) u
  | k, .eff _ t        => chains x b k t
  | k, .rep c n t      => join (chains x b k t) (iters c n)
  | _, _               => []

/-- static instance set, following the rules table (direction.md §3.1) -/
def staticInst (u : Nat) : Tm → List Inst
  | .pair a b       => staticInst u a ++ staticInst u b                  -- contraction
  | .box t          => staticInst u t
  | .letbox b y t s => cross (staticInst u t) (chains y b 0 s) ++ staticInst u s  -- I × [n]
  | .ite _ t s      => staticInst u t ++ staticInst u s                  -- conditional
  | .hole w i       => if w = u then [i] else []                         -- source hole
  | .eff _ t        => staticInst u t
  | .rep b k t      => cross (staticInst u t) (iters b k)                -- I × [k]
  | _               => []

/-! ### Executable checks (terms are built with `number`, so binder ids are positions) -/

private def ex1 : Tm := number (.letbox 0 0 (.box (.hole 0 [])) (.pair (.var 0) (.var 0)))
#guard (eval 10 ex1).map (instances 0 ·.1) == some [[(0, 0)], [(0, 1)]]
#guard staticInst 0 ex1 == [[(0, 0)], [(0, 1)]]

-- conditional: occurrences in the two branches get disjoint indices (branch-tagged)
private def ex3 : Tm :=
  number (.letbox 0 0 (.box (.hole 0 [])) (.ite false (.pair (.var 0) (.var 0)) (.var 0)))
#guard (eval 10 ex3).map (instances 0 ·.1) == some [[(0, 2)]]
#guard staticInst 0 ex3 == [[(0, 0)], [(0, 1)], [(0, 2)]]

-- weakening: the hole disappears
#guard (eval 10 (number (.letbox 0 0 (.box (.hole 0 [])) (.const 7)))).map
  (instances 0 ·.1) == some []

-- site-keyed names do not depend on the order sites are added
#guard Inst.add (0, 0) (Inst.add (1, 0) []) == Inst.add (1, 0) (Inst.add (0, 0) [])

/-- Counterexample to the naive syntactic count:
`letbox x = box(?u) in letbox y = box(x) in (y, y)`. `x` occurs once, but the box around it
is used twice, so `?u` gets two instances. The graded grade is 1 × 2 = 2. -/
def cexBody : Tm := .letbox 0 1 (.box (.var 0)) (.pair (.var 1) (.var 1))
def cex : Tm := number (.letbox 0 0 (.box (.hole 0 [])) cexBody)
#guard occ 0 cexBody == 1                                       -- naive count: one instance
#guard grade 0 cexBody == 2                                     -- graded: two
#guard (eval 10 cex).map (instances 0 ·.1 |>.length) == some 2  -- runtime: two
#guard (eval 10 cex).map (instances 0 ·.1) == some [[(0, 0), (1, 0)], [(0, 0), (1, 1)]]
#guard staticInst 0 cex == [[(0, 0), (1, 0)], [(0, 0), (1, 1)]]

/-- Shadowing: `letbox x = box(?u) in letbox x = box((x, x)) in (x, x)`. With binders keyed by
variable name the four runtime instances would collapse to three names; keyed by node id
they stay distinct. -/
def shadow : Tm := number (.letbox 0 0 (.box (.hole 0 []))
  (.letbox 0 0 (.box (.pair (.var 0) (.var 0))) (.pair (.var 0) (.var 0))))
#guard (eval 20 shadow).map (fun r => (instances 0 r.1).length) == some 4
#guard (eval 20 shadow).map (fun r => (instances 0 r.1).eraseDups.length) == some 4
#guard (staticInst 0 shadow).eraseDups.length == 4

/-- `rep`: a hole in a body run k times gets k instances, keyed by iteration site -/
private def repHole : Tm := number (.rep 0 3 (.hole 0 []))
#guard (eval 10 repHole).map (instances 0 ·.1) == some [[(0, 0)], [(0, 1)], [(0, 2)]]
#guard staticInst 0 repHole == [[(0, 0)], [(0, 1)], [(0, 2)]]

/-- promotion through `rep`: `letbox x = box(?u) in rep 2 ((x, x))`, grade of x = 2 × 2 -/
private def repLet : Tm :=
  number (.letbox 0 0 (.box (.hole 0 [])) (.rep 0 2 (.pair (.var 0) (.var 0))))
#guard grade 0 (.rep 1 2 (.pair (.var 0) (.var 0))) == 4
#guard (eval 10 repLet).map (instances 0 ·.1 |>.length) == some 4
#guard (eval 10 repLet).map (fun r => (instances 0 r.1).eraseDups.length) == some 4
#guard ((eval 10 repLet).map (instances 0 ·.1)).map (·.all (· ∈ staticInst 0 repLet))
  == some true

-- effects in the body run once per iteration
#guard (eval 10 (number (.rep 0 3 (.eff 7 (.const 1))))).map (·.2) == some [7, 7, 7]

end Hopfkin
