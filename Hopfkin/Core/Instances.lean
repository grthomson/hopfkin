-- Static instance sets I(u): executable definitions and checks (theorems: InstancesThm.lean)
import Hopfkin.Core.Eval

namespace Hopfkin

/-- a copy chain: the duplication sites one runtime copy passes through, innermost first -/
abbrev Chain := List Site

/-- holes of name `u` occurring in a term (syntactic) -/
def instances (u : Nat) : Tm → List Inst
  | .pair a b         => instances u a ++ instances u b
  | .box t            => instances u t
  | .letbox _ _ t s   => instances u t ++ instances u s
  | .ite _ t s        => instances u t ++ instances u s
  | .hole w i         => if w = u then [i] else []
  | .eff _ t          => instances u t
  | .rep _ _ _ t      => instances u t
  | .lam _ t          => instances u t
  | .app f a          => instances u f ++ instances u a
  | .beta _ s a       => instances u s ++ instances u a
  | .opn t            => instances u t
  | _                 => []

/-- the iteration sites of a `rep` node with k iterations: one single-site chain per copy -/
def iters (b k : Nat) : List Chain := (List.range k).map fun i => [(b, i)]

/-- nesting δ on chains: a copy at an inner site, then a copy at the enclosing site -/
def join (A B : List Chain) : List Chain := B.flatMap fun b => A.map (· ++ b)

/-- `I × C`: every instance extended by every copy chain -/
def cross (I : List Inst) (C : List Chain) : List Inst := C.flatMap fun c => I.map (·.union c)

/-- Copy chains of a value bound to `x`, whose occurrence j adds the sites `st j` (`bsite b`
for a let-box binder, `lsite` for a linear λ): one chain per runtime copy (count = `grade x`).
An occurrence inside the bound term of `letbox y = t in u` is copied again at each site of
`y`; inside a `rep` body once per iteration; inside the argument of `(λy. s) a` once per
copy of `y` in `s`. -/
def chains (x : Nat) (st : Nat → List Site) : Nat → Tm → List Chain
  | k, .var y            => if x = y then [st k] else []
  | k, .pair a c         => chains x st k a ++ chains x st (k + occ x a) c
  | k, .box t            => chains x st k t
  | k, .letbox c y t u   =>
      join (chains x st k t) (chains y (bsite c) 0 u) ++
        (if x = y then [] else chains x st (k + occ x t) u)
  | k, .ite _ t u        => chains x st k t ++ chains x st (k + occ x t) u
  | k, .eff _ t          => chains x st k t
  | k, .rep c n y t      => if x = y then [] else join (chains x st k t) (iters c n)
  | k, .lam y t          => if x = y then [] else chains x st k t
  | k, .beta y s a       =>
      join (chains x st (k + (if x = y then 0 else occ x s)) a) (chains y lsite 0 s) ++
        (if x = y then [] else chains x st k s)
  | k, .app f a          => chains x st k f ++ chains x st (k + occ x f) a
  | k, .opn t            => chains x st k t
  | _, _                 => []

/-- Static instance set, following the rules table (direction.md §3). Defined on all terms,
so it also predicts the instances of suspended and residual code. Exact for known callees
(β-redexes); an unknown callee's body is not visible, so `app f a` is then only the sum. -/
def staticInst (u : Nat) : Tm → List Inst
  | .pair a b         => staticInst u a ++ staticInst u b                -- contraction
  | .box t            => staticInst u t
  | .letbox b y t s   => cross (staticInst u t) (chains y (bsite b) 0 s) ++ staticInst u s
  | .ite _ t s        => staticInst u t ++ staticInst u s                -- conditional
  | .hole w i         => if w = u then [i] else []                       -- source hole
  | .eff _ t          => staticInst u t
  | .rep b k _ t      => cross (staticInst u t) (iters b k)              -- I × [k]
  | .lam _ t          => staticInst u t
  | .beta y s a       => cross (staticInst u a) (chains y lsite 0 s) ++ staticInst u s
  | .app f a          => staticInst u f ++ staticInst u a
  | .opn t            => staticInst u t
  | _                 => []

/-! ### Executable checks (terms built with `number`, so node ids are positions) -/

private def run (t : Tm) := eval E₀ 40 t
private def insts (t : Tm) := (run t).map (instances 0 ·.1)

private def ex1 : Tm := number (.letbox 0 0 (.box (.hole 0 ∅)) (.pair (.var 0) (.var 0)))
#guard insts ex1 == some [{(0, 0)}, {(0, 1)}]
#guard staticInst 0 ex1 == [{(0, 0)}, {(0, 1)}]

-- conditional: occurrences in the two branches get disjoint indices (branch-tagged)
private def ex3 : Tm :=
  number (.letbox 0 0 (.box (.hole 0 ∅)) (.ite false (.pair (.var 0) (.var 0)) (.var 0)))
#guard insts ex3 == some [{(0, 2)}]
#guard staticInst 0 ex3 == [{(0, 0)}, {(0, 1)}, {(0, 2)}]

/-- `letbox x = box(?u) in letbox y = box(x) in (y, y)`: x occurs once, ?u gets 2 instances -/
def cexBody : Tm := .letbox 0 1 (.box (.var 0)) (.pair (.var 1) (.var 1))
def cex : Tm := number (.letbox 0 0 (.box (.hole 0 ∅)) cexBody)
#guard occ 0 cexBody == 1 && grade 0 cexBody == 2
#guard insts cex == some [{(0, 0), (1, 0)}, {(0, 0), (1, 1)}]
#guard staticInst 0 cex == [{(0, 0), (1, 0)}, {(0, 0), (1, 1)}]

/-- shadowing: keyed by node id the four instances stay distinct -/
def shadow : Tm := number (.letbox 0 0 (.box (.hole 0 ∅))
  (.letbox 0 0 (.box (.pair (.var 0) (.var 0))) (.pair (.var 0) (.var 0))))
#guard (insts shadow).map (·.eraseDups.length) == some 4

-- boxes are suspensions: contents run once per copy, at use; grade 0 runs nothing
#guard (run (number (.letbox 0 0 (.box (.eff 5 (.const 1))) (.pair (.var 0) (.var 0))))).map
  (·.2) == some [5, 5]
#guard (run (number (.letbox 0 0 (.box (.eff 5 (.const 1))) (.const 7)))).map (·.2) == some []

-- rep: one instance per iteration; the index is usable; effects per iteration
#guard insts (number (.rep 0 3 9 (.hole 0 ∅))) == some [{(0, 0)}, {(0, 1)}, {(0, 2)}]
#guard (run (number (.rep 0 3 9 (.var 9)))).map (·.1) ==
  some (tuple [.const 0, .const 1, .const 2])
#guard (run (number (.rep 0 3 9 (.eff 7 (.const 1))))).map (·.2) == some [7, 7, 7]

-- functions: a known callee copying its boxed argument twice
/-- body of `λx. letbox y = x in (y, y)` -/
def dupBody : Tm := .letbox 0 6 (.var 5) (.pair (.var 6) (.var 6))
#guard insts (number (.beta 5 dupBody (.box (.hole 0 ∅)))) == some [{(0, 0)}, {(0, 1)}]
#guard staticInst 0 (number (.beta 5 dupBody (.box (.hole 0 ∅)))) == [{(0, 0)}, {(0, 1)}]
-- an unknown callee computes the same names at runtime (Thm 2 and 3 use runtime names)
#guard insts (number (.app (.lam 5 dupBody) (.box (.hole 0 ∅)))) == some [{(0, 0)}, {(0, 1)}]

-- liveness (Hazel): a stuck scrutinee with an empty footprint does not block the body
#guard (run (number (.letbox 0 0 (.hole 0 ∅) (.pair (.const 1) (.var 0))))).map (·.1) ==
  some (.pair (.const 1) (.opn (.hole 0 {(0, 0)})))
-- but if the scrutinee may still fire effects, the let-box stays residual (no duplication)
private def E₁ : EffCtx := ⟨fun _ => [3], fun _ _ => true⟩
#guard (eval E₁ 40 (number (.letbox 0 0 (.hole 0 ∅) (.pair (.var 0) (.var 0))))).map (·.1) ==
  some (.letbox 0 0 (.hole 0 ∅) (.pair (.var 0) (.var 0)))

end Hopfkin
