-- Facts about `evalG` with a family (the in-place per-instance reference).
import Hopfkin.Core.Nested

namespace Hopfkin

theorem evalG_succ (E : EffCtx) (Φ : Nat → Inst → Option Tm) : ∀ (n : Nat) {t : Tm} {r : Tm × List Nat},
    evalG E Φ n t = some r → evalG E Φ (n + 1) t = some r
  | 0, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, h => by
    cases t with
    | pair a b =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb => simp only [eval, evalG, evalG_succ E Φ n ha, evalG_succ E Φ n hb]; exact h
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        split at h
        · next w hw =>
          split at h
          · next v l₂ hs => simp only [eval, evalG, evalG_succ E Φ n ht, hw, evalG_succ E Φ n hs]; exact h
          · cases h
        · next hw =>
          split at h
          · next hi =>
            split at h
            · next he =>
              split at h
              · next v l₂ hs =>
                simp only [eval, evalG, evalG_succ E Φ n ht, hw, hi, he, ↓reduceIte, evalG_succ E Φ n hs]
                exact h
              · cases h
            · next he => simp only [eval, evalG, evalG_succ E Φ n ht, hw, hi, he, ↓reduceIte]; exact h
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        split at h
        · cases h
        · next ra la ha =>
          split at h
          · next hm =>
            split at h
            · next x s hl =>
              split at h
              · next he =>
                split at h
                · cases h
                · next v lb hb =>
                  simp only [eval, evalG, evalG_succ E Φ n hf, evalG_succ E Φ n ha, hm, ↓reduceIte, hl, he,
                    evalG_succ E Φ n hb]
                  exact h
              · next he =>
                simp only [eval, evalG, evalG_succ E Φ n hf, evalG_succ E Φ n ha, hm, ↓reduceIte, hl, he]
                exact h
            · next hl =>
              simp only [eval, evalG, evalG_succ E Φ n hf, evalG_succ E Φ n ha, hm, ↓reduceIte, hl]; exact h
          · next hm => simp only [eval, evalG, evalG_succ E Φ n hf, evalG_succ E Φ n ha, hm, ↓reduceIte]; exact h
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · next he =>
          split at h
          · cases h
          · next v lb hb =>
            simp only [eval, evalG, evalG_succ E Φ n ha, he, ↓reduceIte, evalG_succ E Φ n hb]; exact h
        · next he => simp only [eval, evalG, evalG_succ E Φ n ha, he, ↓reduceIte]; exact h
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        split at h
        · next w hw =>
          split at h
          · next v l₂ hs => simp only [eval, evalG, evalG_succ E Φ n ht, hw, evalG_succ E Φ n hs]; exact h
          · cases h
        · next hw => simp only [eval, evalG, evalG_succ E Φ n ht, hw]; exact h
    | eff k t =>
      simp only [eval, evalG] at h
      split at h
      · next v l ht => simp only [eval, evalG, evalG_succ E Φ n ht]; exact h
      · cases h
    | ite c t s => simp only [eval, evalG] at h ⊢; exact evalG_succ E Φ n h
    | rep b k x t => simp only [eval, evalG] at h ⊢; exact evalG_succ E Φ n h
    | fam u i =>
      simp only [evalG] at h
      split at h
      · next d hd => simp only [evalG, hd]; exact evalG_succ E Φ n h
      · next hd => simp only [evalG, hd]; exact h
    | _ => simp only [eval, evalG] at h ⊢; exact h

theorem evalG_le (E : EffCtx) {Φ : Nat → Inst → Option Tm} {m m' : Nat} (hm : m ≤ m') {t : Tm} {r : Tm × List Nat}
    (h : evalG E Φ m t = some r) : evalG E Φ m' t = some r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact h
  | succ k ih => exact evalG_succ E Φ _ (ih (Nat.le_add_right _ _))

theorem evalG_det (E : EffCtx) {Φ : Nat → Inst → Option Tm} {m m' : Nat} {t : Tm} {r r' : Tm × List Nat}
    (h : evalG E Φ m t = some r) (h' : evalG E Φ m' t = some r') : r = r' := by
  have := (evalG_le E (Nat.le_max_left m m') h).symm.trans (evalG_le E (Nat.le_max_right m m') h')
  simpa using this

theorem doneG_eval (E : EffCtx) (Φ : Nat → Inst → Option Tm) : ∀ (m : Nat) {v r : Tm} {l : List Nat},
    Done v → evalG E Φ m v = some (r, l) → r = v ∧ l = []
  | 0, _, _, _, _, h => by simp [eval, evalG] at h
  | m + 1, v, r, l, hv, h => by
    cases v with
    | pair a b =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          obtain ⟨rfl, rfl⟩ := doneG_eval E Φ m hv.1 ha
          obtain ⟨rfl, rfl⟩ := doneG_eval E Φ m hv.2 hb
          rw [pend_done E hv.1, mayRunAhead_nil] at h
          cases h; exact ⟨rfl, rfl⟩
    | const k => simp [eval, evalG] at h; exact ⟨h.1.symm, h.2⟩
    | box t => simp [eval, evalG] at h; exact ⟨h.1.symm, h.2⟩
    | lam x t => simp [eval, evalG] at h; exact ⟨h.1.symm, h.2⟩
    | _ => exact hv.elim

theorem evalG_foot (E : EffCtx) {Φ : Nat → Inst → Option Tm}
    (hΦ : ∀ u i d, Φ u i = some d → ∀ e ∈ footAll E d, e ∈ E.bound u) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    evalG E Φ n t = some (r, l) →
      (∀ e ∈ l, e ∈ footAll E t) ∧ (∀ e ∈ footAll E r, e ∈ footAll E t)
  | 0, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, h => by
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_foot E hΦ n ha
        split at h
        · cases h
        · next rb lb hb =>
          have ihb := evalG_foot E hΦ n hb
          split at h
          · cases h
            constructor <;> intro e he <;> simp only [footAll, List.mem_append] at he ⊢ <;>
              rcases he with he | he
            · exact Or.inl (iha.1 e he)
            · exact Or.inr (ihb.1 e he)
            · exact Or.inl (iha.2 e he)
            · exact Or.inr (ihb.2 e he)
          · cases h
            constructor <;> intro e he
            · simp only [footAll, List.mem_append]; exact Or.inl (iha.1 e he)
            · simp only [footAll, List.mem_append] at he ⊢
              exact he.imp (iha.2 e) id
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_foot E hΦ n ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have ihs := evalG_foot E hΦ n hs
            have hsub : ∀ e ∈ footAll E (subst x b w 0 s), e ∈ footAll E (.letbox b x t s) := by
              intro e he
              rcases footAll_subst E s 0 e he with h | h
              · simp [footAll, h]
              · simp only [footAll, List.mem_append]; exact Or.inl (iht.2 e (by simpa [footAll]))
            constructor <;> intro e he
            · simp only [List.mem_append] at he
              rcases he with he | he
              · simp only [footAll, List.mem_append]; exact Or.inl (iht.1 e he)
              · exact hsub e (ihs.1 e he)
            · exact hsub e (ihs.2 e he)
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h
                have ihs := evalG_foot E hΦ n hs
                have hsub : ∀ e ∈ footAll E (subst x b (.opn r') 0 s),
                    e ∈ footAll E (.letbox b x t s) := by
                  intro e he
                  rcases footAll_subst E s 0 e he with h | h
                  · simp [footAll, h]
                  · simp only [footAll, List.mem_append]; exact Or.inl (iht.2 e (by simpa [footAll]))
                constructor <;> intro e he
                · simp only [List.mem_append] at he
                  rcases he with he | he
                  · simp only [footAll, List.mem_append]; exact Or.inl (iht.1 e he)
                  · exact hsub e (ihs.1 e he)
                · exact hsub e (ihs.2 e he)
              · cases h
            · cases h
              constructor <;> intro e he
              · simp only [footAll, List.mem_append]; exact Or.inl (iht.1 e he)
              · simp only [footAll, List.mem_append] at he ⊢; exact he.imp (iht.2 e) id
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := evalG_foot E hΦ n hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := evalG_foot E hΦ n ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h
                  have ihb := evalG_foot E hΦ n hb
                  have hsub : ∀ e ∈ footAll E (substG x lsite ra 0 s), e ∈ footAll E (.app f a) := by
                    intro e he
                    rcases footAll_subst E s 0 e he with h | h
                    · simp only [footAll, List.mem_append]
                      exact Or.inl (ihf.2 e (by simpa [footAll] using h))
                    · simp only [footAll, List.mem_append]; exact Or.inr (iha.2 e h)
                  constructor <;> intro e he
                  · simp only [List.mem_append] at he
                    rcases he with (he | he) | he
                    · simp only [footAll, List.mem_append]; exact Or.inl (ihf.1 e he)
                    · simp only [footAll, List.mem_append]; exact Or.inr (iha.1 e he)
                    · exact hsub e (ihb.1 e he)
                  · exact hsub e (ihb.2 e he)
              · cases h
                constructor <;> intro e he <;> simp only [footAll, List.mem_append] at he ⊢
                · exact he.imp (ihf.1 e) (iha.1 e)
                · exact he.imp (ihf.2 e) (iha.2 e)
            · split at h
              · cases h
                constructor <;> intro e he <;> simp only [footAll, List.mem_append] at he ⊢
                · exact he.imp (ihf.1 e) (iha.1 e)
                · exact he.imp (ihf.2 e) (iha.2 e)
              · cases h
          · cases h
            constructor <;> intro e he
            · simp only [footAll, List.mem_append]; exact Or.inl (ihf.1 e he)
            · simp only [footAll, List.mem_append] at he ⊢; exact he.imp (ihf.2 e) id
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_foot E hΦ n ha
        split at h
        · split at h
          · cases h
          · next v lb hb =>
            cases h
            have ihb := evalG_foot E hΦ n hb
            have hsub : ∀ e ∈ footAll E (substG x lsite ra 0 s), e ∈ footAll E (.beta x s a) := by
              intro e he
              rcases footAll_subst E s 0 e he with h | h
              · simp [footAll, h]
              · simp only [footAll, List.mem_append]; exact Or.inr (iha.2 e h)
            constructor <;> intro e he
            · simp only [List.mem_append] at he
              rcases he with he | he
              · simp only [footAll, List.mem_append]; exact Or.inr (iha.1 e he)
              · exact hsub e (ihb.1 e he)
            · exact hsub e (ihb.2 e he)
        · cases h
          constructor <;> intro e he
          · simp only [footAll, List.mem_append]; exact Or.inr (iha.1 e he)
          · simp only [footAll, List.mem_append] at he ⊢; exact he.imp id (iha.2 e)
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_foot E hΦ n ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have ihs := evalG_foot E hΦ n hs
            constructor <;> intro e he
            · simp only [List.mem_append] at he
              rcases he with he | he
              · exact iht.1 e he
              · exact iht.2 e (by simpa [footAll] using ihs.1 e he)
            · exact iht.2 e (by simpa [footAll] using ihs.2 e he)
          · cases h
        · split at h
          · cases h; exact ⟨iht.1, iht.2⟩
          · cases h
    | ite c t s =>
      have ih := evalG_foot E hΦ n h
      cases c <;> simp_all [footAll]
    | eff k t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht =>
        cases h
        have ih := evalG_foot E hΦ n ht
        constructor <;> intro e he
        · simp only [List.mem_cons] at he; simp only [footAll, List.mem_cons]
          exact he.imp id (ih.1 e)
        · simp only [footAll, List.mem_cons]; exact Or.inr (ih.2 e he)
      · cases h
    | rep b k x t =>
      have ih := evalG_foot E hΦ n h
      exact ⟨fun e he => footAll_copies E b k x t e (ih.1 e he),
        fun e he => footAll_copies E b k x t e (ih.2 e he)⟩
    | fam u i =>
      simp only [evalG] at h
      split at h
      · next d hd =>
        have ih := evalG_foot E hΦ n h
        constructor <;> intro e he
        · have := ih.1 e he
          simp only [transport, footAll_mapNames] at this
          simpa [footAll] using hΦ u i d hd e this
        · have := ih.2 e he
          simp only [transport, footAll_mapNames] at this
          simpa [footAll] using hΦ u i d hd e this
      · next hd => cases h; exact ⟨by simp, fun e he => he⟩
    | _ => simp [eval, evalG] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

theorem evalG_events_pend (E : EffCtx) {Φ : Nat → Inst → Option Tm}
    (hΦ : ∀ u i d, Φ u i = some d → ∀ e ∈ footAll E d, e ∈ E.bound u) (n : Nat) {t r : Tm} {l : List Nat}
    (h : evalG E Φ n t = some (r, l)) : ∀ e ∈ l, e ∈ pend E t := by
  cases n with
  | zero => simp [eval, evalG] at h
  | succ n =>
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          split at h
          · cases h; intro e he
            simp only [pend, List.mem_append] at he ⊢
            exact he.imp (evalG_events_pend E hΦ n ha e) (evalG_events_pend E hΦ n hb e)
          · cases h; intro e he
            simp only [pend, List.mem_append]; exact Or.inl (evalG_events_pend E hΦ n ha e he)
    | box _ => simp [eval, evalG] at h; rw [h.2]; simp
    | lam _ _ => simp [eval, evalG] at h; rw [h.2]; simp
    | const _ => simp [eval, evalG] at h; rw [h.2]; simp
    | var _ => simp [eval, evalG] at h
    | _ => intro e he; simpa [pend] using (evalG_foot E hΦ (n + 1) h).1 e he

end Hopfkin
