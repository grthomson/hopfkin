-- T0 (a): preservation and canonical forms for evaluation around holes.
import Hopfkin.Core.Types

namespace Hopfkin

theorem HasType.mapNames {Δ : Nat → Ty} {Γ : Ctx} {t : Tm} {A : Ty} (h : HasType Δ Γ t A)
    (f : Inst → Inst) : HasType Δ Γ (Hopfkin.mapNames f t) A := by
  induction h with
  | const => exact .const
  | var hx => exact .var hx
  | pair _ _ iha ihb => exact .pair iha ihb
  | box _ ih => exact .box ih
  | letbox _ _ iht ihu => exact .letbox iht ihu
  | ite _ _ iht ihu => exact .ite iht ihu
  | hole => exact .hole
  | fam => exact .fam
  | eff _ ih => exact .eff ih
  | rep _ ih => exact .rep ih
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | beta _ _ iha ihs => exact .beta iha ihs
  | opn _ ih => exact .opn ih

/-- head forms evaluation never returns: variables, conditionals, effects, iterations -/
def isRedex : Tm → Bool
  | .var _         => true
  | .ite _ _ _     => true
  | .eff _ _       => true
  | .rep _ _ _ _   => true
  | _              => false

/-- **Preservation** (with the result's head shape). Evaluating a closed well-typed term, with a
family whose fillers have their holes' types, returns a result of the same type whose head is
not a redex. Holds for every partial result, not only completed values. -/
theorem typed_result (E : EffCtx) {Δ : Nat → Ty} {Φ : Nat → Inst → Option Tm}
    (hΦ : ∀ u i d, Φ u i = some d → HasType Δ Ctx.empty d (Δ u)) :
    ∀ (n : Nat) {t r : Tm} {l : List Nat} {A : Ty}, HasType Δ Ctx.empty t A →
      evalG E Φ n t = some (r, l) → HasType Δ Ctx.empty r A ∧ isRedex r = false
  | 0, _, _, _, _, _, h => by simp [evalG] at h
  | n + 1, t, r, l, A, ht, h => by
    cases ht with
    | const => simp only [evalG] at h; cases h; exact ⟨.const, rfl⟩
    | var hx => simp [Ctx.empty] at hx
    | box ht₀ => simp only [evalG] at h; cases h; exact ⟨.box ht₀, rfl⟩
    | lam ht₀ => simp only [evalG] at h; cases h; exact ⟨.lam ht₀, rfl⟩
    | hole => simp only [evalG] at h; cases h; exact ⟨.hole, rfl⟩
    | pair ha hb =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la hra =>
        split at h
        · cases h
        · next rb lb hrb =>
          split at h
          · cases h
            exact ⟨.pair (typed_result E hΦ n ha hra).1 (typed_result E hΦ n hb hrb).1, rfl⟩
          · cases h; exact ⟨.pair (typed_result E hΦ n ha hra).1 hb, rfl⟩
    | @letbox _ b x t₀ u A₀ _ ht₀ hu =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ hr =>
        have hr' := (typed_result E hΦ n ht₀ hr).1
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            cases hr' with
            | box hw =>
              exact typed_result E hΦ n
                (HasType.substG (x := x) (st := bsite b) hw hu Ctx.empty 0 rfl) hs
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h
                exact typed_result E hΦ n
                  (HasType.substG (x := x) (st := bsite b) (.opn hr') hu Ctx.empty 0 rfl) hs
              · cases h
            · cases h; exact ⟨.letbox hr' hu, rfl⟩
          · cases h
    | @app _ f a A₀ _ hf ha =>
      simp only [evalG] at h
      split at h
      · cases h
      · next rf lf hrf =>
        have hf' := (typed_result E hΦ n hf hrf).1
        split at h
        · cases h
        · next ra la hra =>
          have ha' := (typed_result E hΦ n ha hra).1
          split at h
          · split at h
            · next x s hx =>
              rw [unlam_eq_some] at hx; subst hx
              split at h
              · split at h
                · cases h
                · next v lb hs =>
                  cases h
                  cases hf' with
                  | lam hs' =>
                    exact typed_result E hΦ n
                      (HasType.substG (x := x) (st := lsite) ha' hs' Ctx.empty 0 rfl) hs
              · cases h; exact ⟨.app hf' ha', rfl⟩
            · split at h
              · cases h; exact ⟨.app hf' ha', rfl⟩
              · cases h
          · cases h; exact ⟨.app hf' ha, rfl⟩
    | @beta _ x s a A₀ _ ha hs =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la hra =>
        have ha' := (typed_result E hΦ n ha hra).1
        split at h
        · split at h
          · cases h
          · next v lb hv =>
            cases h
            exact typed_result E hΦ n
              (HasType.substG (x := x) (st := lsite) ha' hs Ctx.empty 0 rfl) hv
        · cases h; exact ⟨.beta ha' hs, rfl⟩
    | opn ht₀ =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ hr =>
        have hr' := (typed_result E hΦ n ht₀ hr).1
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l' hv =>
            cases h
            cases hr' with
            | box hw => exact typed_result E hΦ n hw hv
          · cases h
        · split at h
          · cases h; exact ⟨.opn hr', rfl⟩
          · cases h
    | @ite _ c t₀ u₀ _ ht₀ hu₀ =>
      simp only [evalG] at h
      exact typed_result E hΦ n (by cases c <;> simpa) h
    | @fam _ u i =>
      simp only [evalG] at h
      split at h
      · next d hd => exact typed_result E hΦ n ((hΦ u i d hd).mapNames _) h
      · cases h; exact ⟨.fam, rfl⟩
    | eff ht₀ =>
      simp only [evalG] at h
      split at h
      · next v l' hv => cases h; exact typed_result E hΦ n ht₀ hv
      · cases h
    | rep ht₀ =>
      simp only [evalG] at h
      exact typed_result E hΦ n ht₀.copies h

/-- **Preservation.** -/
theorem preservation (E : EffCtx) {Δ : Nat → Ty} {Φ : Nat → Inst → Option Tm}
    (hΦ : ∀ u i d, Φ u i = some d → HasType Δ Ctx.empty d (Δ u)) (n : Nat) {t r : Tm}
    {l : List Nat} {A : Ty} (ht : HasType Δ Ctx.empty t A) (h : evalG E Φ n t = some (r, l)) :
    HasType Δ Ctx.empty r A :=
  (typed_result E hΦ n ht h).1

/-- **Canonical forms (boxes).** A closed result of box type is a box or indeterminate. -/
theorem canonical_box {Δ : Nat → Ty} {r : Tm} {A : Ty} (h : HasType Δ Ctx.empty r (.box A))
    (hr : isRedex r = false) : (∃ w, r = .box w) ∨ isIndet r = true := by
  generalize hT : Ty.box A = T at h
  cases h <;> simp_all [isRedex, isIndet, Ctx.empty]

/-- **Canonical forms (functions).** A closed result of arrow type is a λ or indeterminate. -/
theorem canonical_arr {Δ : Nat → Ty} {r : Tm} {A B : Ty} (h : HasType Δ Ctx.empty r (.arr A B))
    (hr : isRedex r = false) : (∃ x s, r = .lam x s) ∨ isIndet r = true := by
  generalize hT : Ty.arr A B = T at h
  cases h <;> simp_all [isRedex, isIndet, Ctx.empty]

end Hopfkin
