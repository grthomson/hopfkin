-- N9: for pure holes, resume and rerun agree only up to the liveness simulation.
import Hopfkin.Core.Fill

namespace Hopfkin

/-- `letbox x = ?u in box x`: with an empty bound, liveness continues past the stuck scrutinee -/
def n9 : Tm := number (.letbox 0 0 (.hole 0 ∅) (.box (.var 0)))

/-- distinguishes the two results: does the box contain an `open`? -/
def boxHasOpn : Tm → Bool
  | .box (.opn _) => true
  | _ => false

/-- **N9. With pure holes, resume equals rerun only up to `opn e ≈ w` (`e ⇓ box w`).**
Liveness leaves `box (opn ?u)`; after filling `?u := box 5`, resume returns
`box (opn (box 5))`, the rerun `box 5`: the same observable behaviour, different values. So the
pure-hole form of Thm 2a must be stated up to this simulation, not syntactic equality. -/
theorem N9_pure_needs_simulation :
    (evalThen E₀ 40 n9 (fillUniform 0 (.box (.const 5)))).map (boxHasOpn ·.1) = some true ∧
    (eval E₀ 40 (fillUniform 0 (.box (.const 5)) n9)).map (boxHasOpn ·.1) = some false := by
  decide

/-- `(λx. box x) ?u` (known callee): with an empty bound the argument has nothing pending, so
β proceeds with the hole as the argument -/
def n9b : Tm := .beta 5 (.box (.var 5)) (.hole 0 ∅)

/-- a filler that is code, not a value: `(λy. y) 5` -/
def n9bFiller : Tm := .beta 7 (.var 7) (.const 5)

def boxConst : Tm → Bool
  | .box (.const _) => true
  | _ => false

/-- **N9b. The simulation must relate filler code to its value, not only `opn e` to `w`.**
Resume leaves the filler unevaluated under the box, `box ((λy. y) 5)`; the rerun evaluates it
first, `box 5`. So the pure-hole Thm 2a is stated up to: closed code that evaluates silently is
related to anything that evaluates silently to a related value. -/
theorem N9b_pure_beta :
    (evalThen E₀ 40 n9b (fillUniform 0 n9bFiller)).map (boxConst ·.1) = some false ∧
    (eval E₀ 40 (fillUniform 0 n9bFiller n9b)).map (boxConst ·.1) = some true := by
  decide

end Hopfkin
