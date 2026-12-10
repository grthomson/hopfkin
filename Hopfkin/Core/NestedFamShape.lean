-- Shape of partial results of runs with a family (placeholders forced when reached).
import Hopfkin.Core.NestedFamDefs

namespace Hopfkin

/-- **Shape, with a family.** With effectful holes (names in `K`) and a family that fills every
placeholder it may meet, every indeterminate or pending partial result contains one of the holes,
and a partial result with nothing pending is a completed value. -/
theorem evalG_shape (E : EffCtx) {Ψ : Nat → Inst → Option Tm} {K : Nat → Bool} {D : Nat → Prop}
    (hne : ∀ w, K w = true → E.bound w ≠ []) (hΨ : ∀ w i d, Ψ w i = some d → HoleFam K D d)
    (hΨdef : ∀ w, D w → ∀ i, ∃ d, Ψ w i = some d) :
    ∀ (n : Nat) {t r : Tm} {l : List Nat}, HoleFam K D t → evalG E Ψ n t = some (r, l) →
      (isIndet r = true → HasHoleP (fun w => K w = true) r) ∧
        (pend E r ≠ [] → HasHoleP (fun w => K w = true) r) ∧ (pend E r = [] → Done r)
  | 0, _, _, _, _, h => by simp [evalG] at h
  | n + 1, t, r, l, ho, h => by
    have rs : ∀ {R : Tm}, pend E R = footAll E R → HasHoleP (fun w => K w = true) R →
        (isIndet R = true → HasHoleP (fun w => K w = true) R) ∧
          (pend E R ≠ [] → HasHoleP (fun w => K w = true) R) ∧ (pend E R = [] → Done R) :=
      fun hpR hh => ⟨fun _ => hh, fun _ => hh, fun h0 => absurd (hpR ▸ h0) (hasHoleP_foot E hne _ hh)⟩
    cases t with
    | pair a c =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_shape E hne hΨ hΨdef n ho.1 ha
        split at h
        · cases h
        · next rc lc hc =>
          have ihc := evalG_shape E hne hΨ hΨdef n ho.2 hc
          split at h
          · cases h
            refine ⟨by simp [isIndet], fun hp => ?_, fun hp => ?_⟩
            · simp only [pend, ne_eq, List.append_eq_nil_iff, not_and_or] at hp
              exact hp.imp iha.2.1 ihc.2.1
            · simp only [pend, List.append_eq_nil_iff] at hp
              exact ⟨iha.2.2 hp.1, ihc.2.2 hp.2⟩
          · next hm =>
            cases h
            have hpa := ne_nil_of_not_mayRunAhead hm
            refine ⟨by simp [isIndet], fun _ => Or.inl (iha.2.1 hpa), fun hp => ?_⟩
            simp only [pend, List.append_eq_nil_iff] at hp; exact absurd hp.1 hpa
    | letbox b x t s =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_shape E hne hΨ hΨdef n ho.1 ht
        have hot := evalG_holeFam E hΨ n ho.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h; exact evalG_shape E hne hΨ hΨdef n (holeFam_subst (w := w) hot 0 ho.2) hs
          · cases h
        · split at h
          · next hi =>
            split at h
            · next he =>
              exfalso; exact hasHoleP_foot E hne _ (iht.1 hi) (List.isEmpty_iff.mp he)
            · cases h; exact rs (by simp [pend]) (Or.inl (iht.1 hi))
          · cases h
    | app f a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := evalG_shape E hne hΨ hΨdef n ho.1 hf
        have hof := evalG_holeFam E hΨ n ho.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := evalG_shape E hne hΨ hΨdef n ho.2 ha
          have hoa := evalG_holeFam E hΨ n ho.2 ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h
                  exact evalG_shape E hne hΨ hΨdef n (holeFam_subst (w := ra) (s := s) hoa 0 hof) hb
              · next he =>
                cases h
                have hpa : pend E ra ≠ [] := fun h0 => he (by simp [h0])
                exact rs (by simp [pend]) (Or.inr (iha.2.1 hpa))
            · split at h
              · next hi => cases h; exact rs (by simp [pend]) (Or.inl (ihf.1 hi))
              · cases h
          · next hm =>
            cases h
            exact rs (by simp [pend]) (Or.inl (ihf.2.1 (ne_nil_of_not_mayRunAhead hm)))
    | beta x s a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_shape E hne hΨ hΨdef n ho.2 ha
        have hoa := evalG_holeFam E hΨ n ho.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hb =>
            cases h; exact evalG_shape E hne hΨ hΨdef n (holeFam_subst hoa 0 ho.1) hb
        · next he =>
          cases h
          have hpa : pend E ra ≠ [] := fun h0 => he (by simp [h0])
          exact rs (by simp [pend]) (Or.inr (iha.2.1 hpa))
    | opn t =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_shape E hne hΨ hΨdef n (t := t) ho ht
        have hot := evalG_holeFam E hΨ n (t := t) ho ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact evalG_shape E hne hΨ hΨdef n (t := w) hot hs
          · cases h
        · split at h
          · next hi => cases h; exact rs (by simp [pend]) (iht.1 hi)
          · cases h
    | ite c t s => cases c <;> exact evalG_shape E hne hΨ hΨdef n (by simp_all [HoleFam]) h
    | eff e t =>
      simp only [evalG] at h; split at h
      · next v l' ht => cases h; exact evalG_shape E hne hΨ hΨdef n (t := t) ho ht
      · cases h
    | rep b j x t =>
      exact evalG_shape E hne hΨ hΨdef n (t := tuple (repCopies b j x t)) (holeFam_copies ho) h
    | hole w i =>
      simp [evalG] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun _ => ho, fun _ => ho, fun hp => ?_⟩
      simp [pend, footAll] at hp; exact absurd hp (hne w ho)
    | fam w i =>
      obtain ⟨d, hd⟩ := hΨdef w ho i
      simp only [evalG, hd] at h
      exact evalG_shape E hne hΨ hΨdef n (holeFam_transport i (hΨ w i d hd)) h
    | var _ => simp [evalG] at h
    | const _ =>
      simp [evalG] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩
    | box _ =>
      simp [evalG] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩
    | lam _ _ =>
      simp [evalG] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩

end Hopfkin
