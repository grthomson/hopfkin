-- Per-instance composition and diamond: staged per-copy completion = in-place rerun.
import Hopfkin.Core.NestedFamThm

namespace Hopfkin

/-- The joint family of a two-hole completion. Copy `i` of `u` runs `Φ i` with the inner hole `v`
deferred, so the inner copies are keyed `j ∪ i` by transport (the instance operad's key shift);
copy `k` of `v` runs `Ψ k`. -/
def jointFam (u v : Nat) (Φ Ψ : Inst → Tm) : Nat → Inst → Option Tm :=
  fun w i => if w = u then some (defer v (Φ i)) else if w = v then some (Ψ i) else none

/-- the holes `u` and `v` -/
def two (u v : Nat) : Nat → Bool := fun w => w == u || w == v

theorem defer_complete {w : Nat} {d : Tm} (h : Complete d) : defer w d = d := by
  induction d <;> simp_all [Complete, defer]

/-- **Per-instance composition (Thm 2a/3, per-instance, nested fillers).** `t` has effectful
holes `u` and `v`. Run `t`; fill `u`'s copies per instance with fillers `Φ i` that may contain
`v`, and resume (copies made later are keyed when made); then fill `v`'s copies per instance with
`Ψ` and resume. Result and log agree, up to trace equivalence, with an in-place rerun of `t`
using the joint family. Two applications of `resume_family_gen`. -/
theorem resume_family_nested (E : EffCtx) {u v : Nat} (huv : u ≠ v) {Φ Ψ : Inst → Tm}
    (hneu : E.bound u ≠ []) (hnev : E.bound v ≠ [])
    (hΦ : ∀ i, OnlyHole v (Φ i)) (hΦb : ∀ i, ∀ e ∈ footAll E (Φ i), e ∈ E.bound u)
    (hΨc : ∀ i, Complete (Ψ i)) (hΨb : ∀ i, ∀ e ∈ footAll E (Ψ i), e ∈ E.bound v)
    {n n₁ m : Nat} {t r r' val : Tm} {lp l₁ lf : List Nat}
    (ht : HoleFam (two u v) (fun _ => False) t)
    (h₀ : eval E n t = some (r, lp))
    (h₁ : evalG E (famOf u Φ) n₁ (defer u r) = some (r', l₁))
    (hf : evalG E (jointFam u v Φ Ψ) m (deferB (two u v) t) = some (val, lf)) :
    ∃ m₂ l₂, evalG E (jointFam u v Φ Ψ) m₂ (defer v r') = some (val, l₂) ∧
      TraceEq E.indep (lp ++ l₁ ++ l₂) lf := by
  have hJtot : ∀ w, (w = u ∨ w = v) → ∀ i, ∃ d, jointFam u v Φ Ψ w i = some d := by
    rintro w (rfl | rfl) i
    · exact ⟨defer v (Φ i), by simp [jointFam]⟩
    · exact ⟨Ψ i, by simp [jointFam, Ne.symm huv]⟩
  have hJ : ∀ w i d, jointFam u v Φ Ψ w i = some d → FamIn (fun w => w = u ∨ w = v) d := by
    intro w i d h
    simp only [jointFam] at h
    split at h
    · cases h
      have h1 := famIn_deferB (K := (· == v)) (D := fun _ => False)
        (holeFam_of_onlyHole (k := v) (by simp) (hΦ i))
      rw [deferB_eq_defer] at h1
      refine famIn_mono (fun w hw => ?_) h1
      rcases hw with hw | hw
      · exact False.elim hw
      · exact Or.inr (by simpa using hw)
    · split at h
      · cases h; exact famIn_of_complete (hΨc i)
      · cases h
  have hJb : ∀ w i d, jointFam u v Φ Ψ w i = some d → ∀ e ∈ footAll E d, e ∈ E.bound w := by
    intro w i d h e he
    simp only [jointFam] at h
    split at h
    · next hw => cases h; subst hw; rw [footAll_defer] at he; exact hΦb i e he
    · split at h
      · next hw => cases h; subst hw; exact hΨb i e he
      · cases h
  -- stage A: the first partial run, resumed with the joint family
  obtain ⟨m₁, lr, hA, tA⟩ := resume_family_gen E (K := two u v) (D := fun _ => False)
    (DJ := fun w => w = u ∨ w = v) (Ψ := fun _ _ => none) (J := jointFam u v Φ Ψ)
    (by
      intro w hw
      simp only [two, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | rfl
      · exact hneu
      · exact hnev)
    (by intro w i d h; simp at h) (by intro w hw; exact False.elim hw)
    (by intro w hw; exact False.elim hw) hJtot hJ hJb
    (by
      rintro w (hw | hw)
      · exact False.elim hw
      · simpa [two] using hw)
    n ht h₀ m hf
  -- stage B: the run with `u`'s family, resumed with the joint family
  have hr : HoleFam (two u v) (fun _ => False) r :=
    evalG_holeFam E (Ψ := fun _ _ => none) (by intro w i d h; simp at h) n ht h₀
  rw [show deferB (two u v) r = deferB (· == v) (defer u r) from (deferB_defer u v r).symm] at hA
  obtain ⟨m₂, l₂, hB, tB⟩ := resume_family_gen E (K := (· == v)) (D := (· = u))
    (DJ := fun w => w = u ∨ w = v) (Ψ := famOf u Φ) (J := jointFam u v Φ Ψ)
    (by intro w hw; simp only [beq_iff_eq] at hw; subst hw; exact hnev)
    (by
      intro w i d h
      simp only [famOf] at h
      split at h
      · cases h; exact holeFam_of_onlyHole (k := v) (by simp) (hΦ i)
      · cases h)
    (by intro w hw i; subst hw; exact ⟨Φ i, by simp [famOf]⟩)
    (by intro w hw i; subst hw; simp [jointFam, famOf, deferB_eq_defer])
    hJtot hJ hJb (by rintro w (hw | hw); exact Or.inl hw; exact Or.inr (by simpa using hw))
    n₁ (holeFam_defer_uv hr) h₁ m₁ hA
  rw [deferB_eq_defer] at hB
  exact ⟨m₂, l₂, hB, by
    simpa only [List.append_assoc] using ((TraceEq.refl' E.indep lp).append tB).trans' tA⟩

/-- **Per-instance diamond (Thm 3, per-instance).** `t` has independent effectful holes `u` and
`v` with hole-free per-instance families. Filling `u` then `v`, or `v` then `u` (each a partial
per-instance fill and resume), both reach the in-place rerun's value, with logs trace-equivalent
to the rerun's. -/
theorem resume_family_diamond (E : EffCtx) {u v : Nat} (huv : u ≠ v) {Φ Ψ : Inst → Tm}
    (hneu : E.bound u ≠ []) (hnev : E.bound v ≠ [])
    (hΦc : ∀ i, Complete (Φ i)) (hΦb : ∀ i, ∀ e ∈ footAll E (Φ i), e ∈ E.bound u)
    (hΨc : ∀ i, Complete (Ψ i)) (hΨb : ∀ i, ∀ e ∈ footAll E (Ψ i), e ∈ E.bound v)
    {n m : Nat} {t r val : Tm} {lp lf : List Nat}
    (ht : HoleFam (two u v) (fun _ => False) t) (h₀ : eval E n t = some (r, lp))
    {n₁ : Nat} {r₁ : Tm} {l₁ : List Nat} (h₁ : evalG E (famOf u Φ) n₁ (defer u r) = some (r₁, l₁))
    {n₂ : Nat} {r₂ : Tm} {l₂ : List Nat} (h₂ : evalG E (famOf v Ψ) n₂ (defer v r) = some (r₂, l₂))
    (hf : evalG E (jointFam u v Φ Ψ) m (deferB (two u v) t) = some (val, lf)) :
    (∃ m₁₂ l₁₂, evalG E (jointFam u v Φ Ψ) m₁₂ (defer v r₁) = some (val, l₁₂) ∧
      TraceEq E.indep (lp ++ l₁ ++ l₁₂) lf) ∧
    (∃ m₂₁ l₂₁, evalG E (jointFam u v Φ Ψ) m₂₁ (defer u r₂) = some (val, l₂₁) ∧
      TraceEq E.indep (lp ++ l₂ ++ l₂₁) lf) := by
  have honly : ∀ {w : Nat} {d : Tm}, Complete d → OnlyHole w d := fun h => by
    induction ‹Tm› <;> simp_all [Complete, OnlyHole]
  have hJ : jointFam v u Ψ Φ = jointFam u v Φ Ψ := by
    funext w i
    by_cases hu : w = u <;> by_cases hv : w = v <;>
      simp_all [jointFam, defer_complete (hΦc i), defer_complete (hΨc i)]
  have hK : two v u = two u v := funext fun w => Bool.or_comm _ _
  refine ⟨resume_family_nested E huv hneu hnev (fun i => honly (hΦc i)) hΦb hΨc hΨb ht h₀ h₁ hf, ?_⟩
  have := resume_family_nested E (Ne.symm huv) hnev hneu (fun i => honly (hΨc i)) hΨb hΦc hΦb
    (hK ▸ ht) h₀ h₂ (by rw [hJ, hK]; exact hf)
  rwa [hJ] at this

/-! ### Example: `?u` copied twice; each copy's filler contains `?v`, filled per copy -/

private def Ex : EffCtx :=
  ⟨fun w => if w = 0 then [5, 6] else if w = 1 then [6] else [], fun _ _ => true⟩
private def tN : Tm := .letbox 1 2 (.box (.hole 0 ∅)) (.pair (.var 2) (.var 2))
private def ΦN (_ : Inst) : Tm := .pair (.eff 5 (.const 0)) (.hole 1 ∅)
private def ΨN (k : Inst) : Tm := .eff 6 (.const (if (1, 0) ∈ k then 10 else 11))
private def staged : Option (Tm × List Nat) :=
  (eval Ex 40 tN).bind fun p =>
    (evalG Ex (famOf 0 ΦN) 40 (defer 0 p.1)).bind fun q =>
      (evalG Ex (jointFam 0 1 ΦN ΨN) 40 (defer 1 q.1)).map fun s => (s.1, p.2 ++ q.2 ++ s.2)
-- the inner copies are keyed {(1,0)} and {(1,1)} by transport, as in the rerun
#guard staged.map (·.1) == (evalG Ex (jointFam 0 1 ΦN ΨN) 40 (deferB (two 0 1) tN)).map (·.1)
#guard staged.map (·.1) ==
  some (.pair (.pair (.const 0) (.const 10)) (.pair (.const 0) (.const 11)))
-- logs differ only by commuting independent events
#guard staged.map (·.2) == some [5, 5, 6, 6]
#guard (evalG Ex (jointFam 0 1 ΦN ΨN) 40 (deferB (two 0 1) tN)).map (·.2) == some [5, 6, 5, 6]

end Hopfkin
