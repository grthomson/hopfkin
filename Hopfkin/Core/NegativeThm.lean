-- Negative results: each obvious design fails, with a minimal counterexample.
-- N3 and N5 (effects) are in FillThm/Trace files once fill and trace equivalence exist.
import Hopfkin.Core.Alt

namespace Hopfkin

/-- **N1. Syntactic use-counting is unsound under nested let-box.**
`letbox x = box(?u) in letbox y = box(x) in (y, y)`: evaluation produces an instance that
the occurrence-counting static set does not contain (`staticInst` is sound: Thm 1). -/
theorem N1_naive_count_unsound :
    ({(0, 0), (1, 1)} : Inst) ∈ ((eval E₀ 30 cex).map (instances 0 ·.1)).getD [] ∧
    ({(0, 0), (1, 1)} : Inst) ∉ staticNaive 0 cex := by decide

/-- the N2 witness: a hole duplicated inside a box that is itself copied -/
def n2 : Tm := number (.letbox 0 0 (.box (.letbox 0 1 (.box (.hole 0 ∅)) (.pair (.var 1) (.var 1))))
  (.pair (.var 0) (.var 0)))

/-- **N2. Positional instance names depend on evaluation order; site-keyed names do not.**
Suspended (outer-first) and eager (inner-first) evaluation of `n2` give different positional
names but the same site-keyed names. -/
theorem N2_positional_not_invariant :
    (evalWith false Inst.addPos 30 n2).map (instances 0) ≠
      (evalWith true Inst.addPos 30 n2).map (instances 0) ∧
    (evalWith false Inst.add 30 n2).map (instances 0) =
      (evalWith true Inst.add 30 n2).map (instances 0) := by decide

/-- the N4 witness: three occurrences across two branches, one taken -/
def n4 : Tm := number (.letbox 0 0 (.box (.hole 0 ∅))
  (.ite false (.pair (.var 0) (.var 0)) (.var 0)))

/-- **N4. With conditionals the static set only over-approximates.** Containment holds
(`instance_sound`) but equality, even as multisets, fails. -/
theorem N4_conditional_strict :
    ∀ r l, eval E₀ 30 n4 = some (r, l) → ¬ List.Perm (instances 0 r) (staticInst 0 n4) := by
  intro r l h hp
  have hv : (eval E₀ 30 n4).map (fun p => (instances 0 p.1).length) = some 1 := by decide
  have hs : (staticInst 0 n4).length = 3 := by decide
  rw [h] at hv
  simp only [Option.map_some, Option.some.injEq] at hv
  have := hp.length_eq
  omega

/-- two callees of the same graded type □₂A ⊸ A ⊗ A (the parameter has grade 2 in both) -/
def callee₁ : Tm := .letbox 0 6 (.var 5) (.pair (.var 6) (.var 6))
def callee₂ : Tm := .letbox 0 7 (.box (.const 0)) (.letbox 0 6 (.var 5) (.pair (.var 6) (.var 6)))

/-- **N7. Grades determine instance counts compositionally; site-keyed identities depend on
the callee's body.** Two callees with the same parameter grade, applied to `box ?u`, give the
same number of instances but different names. So exact static prediction of names needs the
callee (known callees); counts need only its type. -/
theorem N7_names_need_callee :
    grade 5 callee₁ = 2 ∧ grade 5 callee₂ = 2 ∧
    ((eval E₀ 40 (number (.beta 5 callee₁ (.box (.hole 0 ∅))))).map
        (fun r => (instances 0 r.1).length) = some 2) ∧
    ((eval E₀ 40 (number (.beta 5 callee₂ (.box (.hole 0 ∅))))).map
        (fun r => (instances 0 r.1).length) = some 2) ∧
    (eval E₀ 40 (number (.beta 5 callee₁ (.box (.hole 0 ∅))))).map (instances 0 ·.1) ≠
      (eval E₀ 40 (number (.beta 5 callee₂ (.box (.hole 0 ∅))))).map (instances 0 ·.1) := by
  decide

end Hopfkin
