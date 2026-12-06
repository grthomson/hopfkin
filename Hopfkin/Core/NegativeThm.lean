-- Negative results N1–N4: each obvious design fails, with a minimal counterexample.
import Hopfkin.Core.Alt

namespace Hopfkin

/-- **N1. Syntactic use-counting is unsound under nested let-box.**
`letbox x = box(?u) in letbox y = box(x) in (y, y)`: evaluation produces an instance that
the occurrence-counting static set does not contain. (`staticInst`, with promotion, is sound:
`instance_sound`.) -/
theorem N1_naive_count_unsound :
    [(0, 0), (1, 1)] ∈ ((eval 10 cex).map (instances 0 ·.1)).getD [] ∧
    [(0, 0), (1, 1)] ∉ staticNaive 0 cex := by decide

/-- the N2 witness: a hole duplicated inside a box that is itself copied -/
def n2 : Tm := number (.letbox 0 0 (.box (.letbox 0 1 (.box (.hole 0 [])) (.pair (.var 1) (.var 1))))
  (.pair (.var 0) (.var 0)))

/-- **N2. Positional instance names depend on evaluation order; site-keyed names do not.**
Inner-first and outer-first evaluation of `n2` give different positional names but the same
site-keyed names. -/
theorem N2_positional_not_invariant :
    (evalWith false Inst.addPos 20 n2).map (instances 0 ·.1) ≠
      (evalWith true Inst.addPos 20 n2).map (instances 0 ·.1) ∧
    (evalWith false Inst.add 20 n2).map (instances 0 ·.1) =
      (evalWith true Inst.add 20 n2).map (instances 0 ·.1) := by decide

/-- the N3 witness: one hole, duplicated twice, filled with an effectful filler -/
def n3 : Tm := number (.letbox 0 0 (.box (.hole 0 [])) (.pair (.var 0) (.var 0)))
def n3Filler : Tm := .eff 5 (.const 1)

/-- **N3. Effectful uniform fill-and-resume differs from rerunning from scratch.**
The naive extension of Hazel's commutativity theorem to effects is false: resume fires the
filler's effect once per instance (twice here), a fresh run once. -/
theorem N3_uniform_resume_ne_fresh :
    resumeUniform 20 0 n3Filler n3 ≠ freshUniform 20 0 n3Filler n3 := by decide

/-- the N4 witness: three occurrences across two branches, one taken -/
def n4 : Tm := number (.letbox 0 0 (.box (.hole 0 []))
  (.ite false (.pair (.var 0) (.var 0)) (.var 0)))

/-- **N4. With conditionals the static set only over-approximates.** Containment holds
(`instance_sound`) but equality, even as multisets, fails. -/
theorem N4_conditional_strict :
    ∀ v l, eval 10 n4 = some (v, l) → ¬ List.Perm (instances 0 v) (staticInst 0 n4) := by
  intro v l h hp
  have hv : (eval 10 n4).map (fun r => (instances 0 r.1).length) = some 1 := by decide
  have hs : (staticInst 0 n4).length = 3 := by decide
  rw [h] at hv
  simp only [Option.map_some, Option.some.injEq] at hv
  have := hp.length_eq
  omega

end Hopfkin
