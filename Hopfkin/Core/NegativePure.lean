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

end Hopfkin
