-- P15 tests T2–T5 as corollaries of `chain_rule_eval` (resume side). Concrete side conditions
-- and the rerun side (fill before running: copies made after the fill) are kernel computations.
import Hopfkin.Core.DepthChain
import Hopfkin.Core.DepthTests

namespace Hopfkin

namespace DepthTests

/-- the trunk's run: both copies of `?u` are final -/
def rD : Tm := .pair (.hole 0 {(0, 0)}) (.hole 0 {(0, 1)})
/-- the fillers' runs (one and two levels down) -/
def dv1 : Tm := .pair (.hole 1 {(2, 0)}) (.hole 1 {(2, 1)})
def dv2 : Tm := .pair (.hole 2 {(6, 0)}) (.hole 2 {(6, 1)})
def sv1 : Tm := .pair (.hole 1 ∅) (.const 0)

theorem trunk_run : eval E₀ 80 tD = some (rD, []) := by decide +kernel
theorem f1_run : eval E₀ 80 (shiftBy 1 f1) = some (dv1, []) := by decide +kernel
theorem f2_run : eval E₀ 80 (shiftBy 2 f2) = some (dv2, []) := by decide +kernel
theorem single1_run : eval E₀ 80 (shiftBy 1 single1) = some (sv1, []) := by decide +kernel

theorem slots_rD : Slots 0 rD := .pair (.hole _) (.hole _)
theorem slots_dv1 : Slots 1 dv1 := .pair (.hole _) (.hole _)

theorem indep₀ : ∀ e g : Nat, E₀.indep e g = true := fun _ _ => rfl

/-- the four composite names of `?v` -/
def names4 : List Inst := [{(0, 0), (2, 0)}, {(0, 0), (2, 1)}, {(0, 1), (2, 0)}, {(0, 1), (2, 1)}]

/-- **T3.** Every resume of the trunk's result with `f1` has the `2 × 2` names `{j ∪ i}`,
distinct, in bijection with the pairs. -/
theorem T3 : ∀ k res l, eval E₀ k (fillAt 0 0 f1 rD) = some (res, l) →
    instances 1 res = names4 ∧ (instances 1 res).Nodup ∧
      Set.BijOn (fun p : Inst × Inst => p.2 ∪ p.1)
        {p | p.1 ∈ instances 0 rD ∧ p.2 ∈ instances 1 dv1} {n | n ∈ instances 1 res} := by
  intro k res l h
  obtain ⟨-, H⟩ := chain_rule_eval (v := 1) (D := 0) slots_rD f1_run (fun _ _ _ _ => indep₀ _ _)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨heq, hbij, hnd⟩ := H k res l h
  exact ⟨heq.trans (by decide), hnd (by decide) (by decide), hbij⟩

/-- **T2.** Resume (run, then fill) and rerun (fill, then run) give the same names. The resume
side is `T3`; the rerun side, where the trunk copies the filler after the fill, is computed. -/
theorem T2 : ∀ k res l, eval E₀ k (fillAt 0 0 f1 rD) = some (res, l) →
    some (instances 1 res) = names 1 (eval E₀ 80 (fillAt 0 0 f1 tD)) := by
  intro k res l h
  rw [(T3 k res l h).1]; decide +kernel

/-- the per-copy fillers of T4 after running -/
def Φv (i : Inst) : Tm := if i = {(0, 0)} then dv1 else sv1

/-- **T4.** Per-copy fillers: copy `{(0,0)}` gets the duplicating filler, copy `{(0,1)}` a filler
with one `?v`: every resume has 3 distinct names. The lazy-family run (`famOf`/`defer`, fill
before running) is computed to agree. -/
theorem T4 : ∀ k res l, eval E₀ k (fillFamily 0 (fun i => transport i (Φ i)) rD) = some (res, l) →
    instances 1 res = [{(0, 0), (2, 0)}, {(0, 0), (2, 1)}, {(0, 1)}] ∧ (instances 1 res).Nodup ∧
      some (instances 1 res) = names 1 (evalG E₀ (famOf 0 Φ) 80 (defer 0 tD)) := by
  intro k res l h
  have hΦ : ∀ i ∈ instances 0 rD, ∃ m, eval E₀ m (Φ i) = some (Φv i, []) := by
    intro i hi
    simp only [rD, instances, if_true, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨80, by simpa [Φ, Φv] using f1_run⟩
    · exact ⟨80, by rw [show Φ {(0, 1)} = shiftBy 1 single1 by decide,
        show Φv {(0, 1)} = sv1 by decide]; exact single1_run⟩
  obtain ⟨-, H⟩ := chain_rule_eval_family (v := 1) (D := 0) (L := fun _ => []) slots_rD hΦ
    (fun _ _ _ _ _ _ => indep₀ _ _) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨heq, -, hnd⟩ := H k res l h
  have h3 : instances 1 res = [{(0, 0), (2, 0)}, {(0, 0), (2, 1)}, {(0, 1)}] :=
    heq.trans (by decide +kernel)
  exact ⟨h3, hnd (by decide) (by decide +kernel), by rw [h3]; decide +kernel⟩

/-- the eight composite names of `?w` -/
def names8 : List Inst := (instances 0 rD).flatMap fun i =>
  (instances 1 dv1).flatMap fun j => (instances 2 dv2).map fun k => k ∪ (j ∪ i)

/-- **T5.** Three levels. Resume with `f1`, then resume the result with `f2` (one level down):
the second resume equals the trunk filled with the resumed filler, and has 8 distinct names of
3 levels each. Rerun outer-first / inner-first (equal terms, `fillAt_assoc`) is computed to give
the same names. -/
theorem T5 :
    (∀ k q l, eval E₀ k (fillAt 0 0 f1 rD) = some (q, l) → q = fillUniform 0 dv1 rD) ∧
    ∀ k res l, eval E₀ k (fillAt 1 1 f2 (fillUniform 0 dv1 rD)) = some (res, l) →
      res = fillUniform 0 (fillUniform 1 dv2 dv1) rD ∧ instances 2 res = names8 ∧
      names8.length = 8 ∧ (instances 2 res).Nodup ∧ (names8.all fun i => (levels i).length == 3) ∧
      some (instances 2 res) = names 2 (eval E₀ 80 outerFirst) := by
  obtain ⟨⟨q₀, hq₀⟩, ⟨k₀, L₀, hk₀⟩, htri, hnd⟩ :=
    chain_rule_eval₂ (u := 0) (v := 1) (w := 2) (D := 0) (D' := 1) slots_rD slots_dv1 f1_run
      f2_run (fun _ _ _ _ => indep₀ _ _) (fun _ _ _ _ => indep₀ _ _) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  refine ⟨fun k q l h => (Prod.mk.inj (eval_det E₀ h hq₀)).1, fun k res l h => ?_⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj (eval_det E₀ h hk₀)
  refine ⟨rfl, htri, by decide, hnd (by decide) (by decide) (by decide), by decide +kernel, ?_⟩
  rw [htri]; decide +kernel

end DepthTests

end Hopfkin
