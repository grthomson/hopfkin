-- Results are normal: re-evaluating a partial result returns it unchanged and fires nothing.
import Hopfkin.Core.EvalFacts

namespace Hopfkin

/-- **Idempotence.** Every result of evaluation (value or residual) re-evaluates, with enough
fuel, to itself with the empty log. -/
theorem eval_idem (E : EffCtx) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    eval E n t = some (r, l) → ∃ m, eval E m r = some (r, [])
  | 0, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, h => by
    cases t with
    | const k => simp only [eval, evalG] at h; cases h; exact ⟨1, rfl⟩
    | var x => simp [eval, evalG] at h
    | box t => simp only [eval, evalG] at h; cases h; exact ⟨1, rfl⟩
    | lam x t => simp only [eval, evalG] at h; cases h; exact ⟨1, rfl⟩
    | hole u i => simp only [eval, evalG] at h; cases h; exact ⟨1, rfl⟩
    | fam u i => simp only [eval, evalG] at h; cases h; exact ⟨1, rfl⟩
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        obtain ⟨m1, h1⟩ := eval_idem E n ha
        split at h
        · cases h
        · next rb lb hb =>
          split at h
          · cases h
            obtain ⟨m2, h2⟩ := eval_idem E n hb
            refine ⟨max m1 m2 + 1, ?_⟩
            simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
              eval_le E (Nat.le_max_right _ _) h2]
            simp [mayRunAhead]
          · next hm =>
            cases h
            refine ⟨max m1 n + 1, ?_⟩
            simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
              eval_le E (Nat.le_max_right _ _) hb, hm, ↓reduceIte]
            rfl
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        split at h
        · split at h
          · next v l₂ hs => cases h; exact eval_idem E n hs
          · cases h
        · next hw =>
          split at h
          · next hi =>
            split at h
            · split at h
              · next v l₂ hs => cases h; exact eval_idem E n hs
              · cases h
            · next he =>
              cases h
              obtain ⟨m1, h1⟩ := eval_idem E n ht
              refine ⟨m1 + 1, ?_⟩
              simp only [eval, evalG, h1, hw, hi, he, ↓reduceIte]
              rfl
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        obtain ⟨m1, h1⟩ := eval_idem E n hf
        split at h
        · cases h
        · next ra la ha =>
          split at h
          · obtain ⟨m2, h2⟩ := eval_idem E n ha
            have hrun : mayRunAhead E (pend E rf) [] = true := by simp [mayRunAhead]
            split at h
            · next x s hl =>
              split at h
              · split at h
                · cases h
                · next v lb hs => cases h; exact eval_idem E n hs
              · next he =>
                cases h
                refine ⟨max m1 m2 + 1, ?_⟩
                simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                  eval_le E (Nat.le_max_right _ _) h2, hrun, hl, he, ↓reduceIte]
                rfl
            · next hl =>
              split at h
              · next hi =>
                cases h
                refine ⟨max m1 m2 + 1, ?_⟩
                simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                  eval_le E (Nat.le_max_right _ _) h2, hrun, hl, hi, ↓reduceIte]
                rfl
              · cases h
          · next hm =>
            cases h
            refine ⟨max m1 n + 1, ?_⟩
            simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
              eval_le E (Nat.le_max_right _ _) ha, hm, ↓reduceIte]
            rfl
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · split at h
          · cases h
          · next v lb hs => cases h; exact eval_idem E n hs
        · next he =>
          cases h
          obtain ⟨m1, h1⟩ := eval_idem E n ha
          refine ⟨m1 + 1, ?_⟩
          simp only [eval, evalG, h1, he, ↓reduceIte]
          rfl
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        split at h
        · split at h
          · next v l' hv => cases h; exact eval_idem E n hv
          · cases h
        · next hw =>
          split at h
          · next hi =>
            cases h
            obtain ⟨m1, h1⟩ := eval_idem E n ht
            refine ⟨m1 + 1, ?_⟩
            simp only [eval, evalG, h1, hw, hi, ↓reduceIte]
          · cases h
    | ite c t s => simp only [eval, evalG] at h; exact eval_idem E n h
    | eff k t =>
      simp only [eval, evalG] at h
      split at h
      · next v l' hv => cases h; exact eval_idem E n hv
      · cases h
    | rep b k x t => simp only [eval, evalG] at h; exact eval_idem E n h

end Hopfkin
