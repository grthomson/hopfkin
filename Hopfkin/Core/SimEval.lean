-- Pure holes: evaluation respects the simulation (right to left), one step, then chains.
import Hopfkin.Core.Sim

namespace Hopfkin

/-- **Simulation.** If `t₁` is related to `t₂` and `t₂` evaluates, then `t₁` evaluates with the
same log to a result head-related to `t₂`'s. Related terms are complete, so their results are
completed values: nothing is pending, nothing blocks, and only heads decide the next step. -/
theorem sim_eval (E : EffCtx) : ∀ (n : Nat) {t₁ t₂ r₂ : Tm} {l : List Nat}, Sim E t₁ t₂ →
    eval E n t₂ = some (r₂, l) → ∃ m r₁, eval E m t₁ = some (r₁, l) ∧ HS E r₁ r₂
  | 0, _, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t₁, t₂, r₂, l, hS, h => by
    have hc := hS.complete
    cases hS with
    | const k => simp only [eval, evalG] at h; cases h; exact ⟨1, _, rfl, rfl⟩
    | var x => simp [eval, evalG] at h
    | box hab => simp only [eval, evalG] at h; cases h; exact ⟨1, _, rfl, hab⟩
    | lam hab => simp only [eval, evalG] at h; cases h; exact ⟨1, _, rfl, rfl, hab⟩
    | @eff k a₁ a₂ hab =>
      simp only [eval, evalG] at h
      split at h
      · next v l' hv =>
        cases h
        obtain ⟨m, v₁, h₁, hs⟩ := sim_eval E n hab hv
        exact ⟨m + 1, v₁, by simp only [eval, evalG, h₁], hs⟩
      · cases h
    | @ite c a₁ a₂ b₁ b₂ ha hb =>
      simp only [eval, evalG] at h
      cases c
      · obtain ⟨m, v₁, h₁, hs⟩ := sim_eval E n hb (by simpa using h)
        exact ⟨m + 1, v₁, by simpa [eval, evalG] using h₁, hs⟩
      · obtain ⟨m, v₁, h₁, hs⟩ := sim_eval E n ha (by simpa using h)
        exact ⟨m + 1, v₁, by simpa [eval, evalG] using h₁, hs⟩
    | @rep c k x a₁ a₂ hab =>
      simp only [eval, evalG] at h
      obtain ⟨m, v₁, h₁, hs⟩ := sim_eval E n (hab.copies (b := c) (k := k) (x := x)) h
      exact ⟨m + 1, v₁, by simp only [eval, evalG]; exact h₁, hs⟩
    | @pair a₁ a₂ b₁ b₂ ha hb =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la hra =>
        split at h
        · cases h
        · next rb lb hrb =>
          have hda := eval_done E n hc.2.1 hra
          rw [pend_done E hda.1, mayRunAhead_nil] at h
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨m₁, ra₁, h₁, hs₁⟩ := sim_eval E n ha hra
          obtain ⟨m₂, rb₁, h₂, hs₂⟩ := sim_eval E n hb hrb
          have hda₁ := eval_done E m₁ hc.1.1 h₁
          refine ⟨max m₁ m₂ + 1, .pair ra₁ rb₁, ?_, hs₁.sim, hs₂.sim⟩
          simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁,
            eval_le E (Nat.le_max_right _ _) h₂, pend_done E hda₁.1, mayRunAhead_nil, ↓reduceIte]
    | @letbox c y a₁ a₂ u₁ u₂ ha hu =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ hr =>
        have hdr := eval_done E n hc.2.1 hr
        obtain ⟨m₁, r₁', h₁, hs₁⟩ := sim_eval E n ha hr
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          cases r₁' <;> simp only [HS] at hs₁
          next w₁ =>
          split at h
          · next v l₂ hv =>
            cases h
            obtain ⟨m₂, v₁, h₂, hs₂⟩ := sim_eval E n
              (Sim.substG (x := y) (st := bsite c) hs₁ hu 0) hv
            refine ⟨max m₁ m₂ + 1, v₁, ?_, hs₂⟩
            simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, unbox,
              eval_le E (Nat.le_max_right _ _) h₂]
          · cases h
        · split at h
          · next hi => rw [isIndet_done hdr.1] at hi; cases hi
          · cases h
    | @opn a₁ a₂ ha =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ hr =>
        have hdr := eval_done E n (t := a₂) hc.2 hr
        obtain ⟨m₁, r₁', h₁, hs₁⟩ := sim_eval E n ha hr
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          cases r₁' <;> simp only [HS] at hs₁
          next w₁ =>
          split at h
          · next v l₂ hv =>
            cases h
            obtain ⟨m₂, v₁, h₂, hs₂⟩ := sim_eval E n hs₁ hv
            refine ⟨max m₁ m₂ + 1, v₁, ?_, hs₂⟩
            simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, unbox,
              eval_le E (Nat.le_max_right _ _) h₂]
          · cases h
        · split at h
          · next hi => rw [isIndet_done hdr.1] at hi; cases hi
          · cases h
    | @beta x s₁ s₂ a₁ a₂ hs ha =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la hra =>
        have hda := eval_done E n hc.2.2 hra
        rw [pend_done E hda.1] at h
        simp only [List.isEmpty_nil, ↓reduceIte] at h
        split at h
        · cases h
        · next v lb hv =>
          cases h
          obtain ⟨m₁, ra₁, h₁, hs₁⟩ := sim_eval E n ha hra
          have hda₁ := eval_done E m₁ hc.1.2 h₁
          obtain ⟨m₂, v₁, h₂, hs₂⟩ := sim_eval E n
            (Sim.substG (x := x) (st := lsite) hs₁.sim hs 0) hv
          refine ⟨max m₁ m₂ + 1, v₁, ?_, hs₂⟩
          simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, pend_done E hda₁.1,
            List.isEmpty_nil, ↓reduceIte, eval_le E (Nat.le_max_right _ _) h₂]
    | @app f₁ f₂ a₁ a₂ hf ha =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hrf =>
        have hdf := eval_done E n hc.2.1 hrf
        split at h
        · cases h
        · next ra la hra =>
          have hda := eval_done E n hc.2.2 hra
          rw [pend_done E hdf.1, mayRunAhead_nil] at h
          simp only [↓reduceIte] at h
          obtain ⟨m₁, rf₁, h₁, hs₁⟩ := sim_eval E n hf hrf
          obtain ⟨m₂, ra₁, h₂, hs₂⟩ := sim_eval E n ha hra
          have hdf₁ := eval_done E m₁ hc.1.1 h₁
          have hda₁ := eval_done E m₂ hc.1.2 h₂
          split at h
          · next x s hl =>
            rw [unlam_eq_some] at hl; subst hl
            rw [pend_done E hda.1] at h
            simp only [List.isEmpty_nil, ↓reduceIte] at h
            split at h
            · cases h
            · next v lb hv =>
              cases h
              cases rf₁ <;> simp only [HS] at hs₁
              next x₁ s₁ =>
              obtain ⟨rfl, hs₁⟩ := hs₁
              obtain ⟨m₃, v₁, h₃, hs₃⟩ := sim_eval E n
                (Sim.substG (x := x₁) (st := lsite) hs₂.sim hs₁ 0) hv
              refine ⟨max (max m₁ m₂) m₃ + 1, v₁, ?_, hs₃⟩
              simp only [eval, evalG,
                eval_le E (le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ m₃)) h₁,
                eval_le E (le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ m₃)) h₂,
                pend_done E hdf₁.1, mayRunAhead_nil, ↓reduceIte, unlam, pend_done E hda₁.1,
                List.isEmpty_nil, eval_le E (Nat.le_max_right _ _) h₃]
          · split at h
            · next hi => rw [isIndet_done hdf.1] at hi; cases hi
            · cases h
    | evalTo _ _ _ hcv hd hev =>
      obtain ⟨rfl, rfl⟩ := done_eval E (n + 1) hd h
      obtain ⟨m, hm⟩ := hev
      exact ⟨m, _, hm, HS.refl hd hcv⟩
    | @opnBox e w _ _ _ hcw hev =>
      obtain ⟨m, hm⟩ := hev
      have hdr := eval_done E (n + 1) hcw h
      refine ⟨max m (n + 1) + 1, r₂, ?_, HS.refl hdr.1 hdr.2⟩
      simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) hm, unbox,
        eval_le E (Nat.le_max_right _ _) h, List.nil_append]

/-- head-related values are related as terms; along chains -/
theorem HS.simS {E : EffCtx} {r₁ r₂ : Tm} (h : HS E r₁ r₂) : SimS E r₁ r₂ :=
  Relation.ReflTransGen.single h.sim

/-- **Simulation along chains.** -/
theorem simS_eval (E : EffCtx) {t₁ t₂ : Tm} (h : SimS E t₁ t₂) :
    ∀ {n : Nat} {r₂ : Tm} {l : List Nat}, eval E n t₂ = some (r₂, l) →
      ∃ m r₁, eval E m t₁ = some (r₁, l) ∧ SimS E r₁ r₂ := by
  induction h with
  | refl => intro n r₂ l h₂; exact ⟨n, r₂, h₂, .refl⟩
  | tail _ hbc ih =>
    intro n r₂ l h₂
    obtain ⟨m, rb, hb, hs⟩ := sim_eval E n hbc h₂
    obtain ⟨m', r₁, h₁, hs'⟩ := ih hb
    exact ⟨m', r₁, h₁, hs'.trans hs.simS⟩

end Hopfkin
