-- Facts about `eval` used by Thm 2a: fuel monotonicity, footprints, residuals contain the hole.
import Hopfkin.Core.ResumeLemmas

namespace Hopfkin

/-! ## Fuel -/

theorem eval_succ (E : EffCtx) : ∀ (n : Nat) {t : Tm} {r : Tm × List Nat},
    eval E n t = some r → eval E (n + 1) t = some r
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
        · next rb lb hb => simp only [eval, evalG, eval_succ E n ha, eval_succ E n hb]; exact h
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        split at h
        · next w hw =>
          split at h
          · next v l₂ hs => simp only [eval, evalG, eval_succ E n ht, hw, eval_succ E n hs]; exact h
          · cases h
        · next hw =>
          split at h
          · next hi =>
            split at h
            · next he =>
              split at h
              · next v l₂ hs =>
                simp only [eval, evalG, eval_succ E n ht, hw, hi, he, ↓reduceIte, eval_succ E n hs]
                exact h
              · cases h
            · next he => simp only [eval, evalG, eval_succ E n ht, hw, hi, he, ↓reduceIte]; exact h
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
                  simp only [eval, evalG, eval_succ E n hf, eval_succ E n ha, hm, ↓reduceIte, hl, he,
                    eval_succ E n hb]
                  exact h
              · next he =>
                simp only [eval, evalG, eval_succ E n hf, eval_succ E n ha, hm, ↓reduceIte, hl, he]
                exact h
            · next hl =>
              simp only [eval, evalG, eval_succ E n hf, eval_succ E n ha, hm, ↓reduceIte, hl]; exact h
          · next hm => simp only [eval, evalG, eval_succ E n hf, eval_succ E n ha, hm, ↓reduceIte]; exact h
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
            simp only [eval, evalG, eval_succ E n ha, he, ↓reduceIte, eval_succ E n hb]; exact h
        · next he => simp only [eval, evalG, eval_succ E n ha, he, ↓reduceIte]; exact h
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        split at h
        · next w hw =>
          split at h
          · next v l₂ hs => simp only [eval, evalG, eval_succ E n ht, hw, eval_succ E n hs]; exact h
          · cases h
        · next hw => simp only [eval, evalG, eval_succ E n ht, hw]; exact h
    | eff k t =>
      simp only [eval, evalG] at h
      split at h
      · next v l ht => simp only [eval, evalG, eval_succ E n ht]; exact h
      · cases h
    | ite c t s => simp only [eval, evalG] at h ⊢; exact eval_succ E n h
    | rep b k x t => simp only [eval, evalG] at h ⊢; exact eval_succ E n h
    | _ => simp only [eval, evalG] at h ⊢; exact h

theorem eval_le (E : EffCtx) {m m' : Nat} (hm : m ≤ m') {t : Tm} {r : Tm × List Nat}
    (h : eval E m t = some r) : eval E m' t = some r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact h
  | succ k ih => exact eval_succ E _ (ih (Nat.le_add_right _ _))

theorem eval_det (E : EffCtx) {m m' : Nat} {t : Tm} {r r' : Tm × List Nat}
    (h : eval E m t = some r) (h' : eval E m' t = some r') : r = r' := by
  have := (eval_le E (Nat.le_max_left m m') h).symm.trans (eval_le E (Nat.le_max_right m m') h')
  simpa using this

/-! ## Completed values evaluate to themselves, silently -/

theorem done_eval (E : EffCtx) : ∀ (m : Nat) {v r : Tm} {l : List Nat},
    Done v → eval E m v = some (r, l) → r = v ∧ l = []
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
          obtain ⟨rfl, rfl⟩ := done_eval E m hv.1 ha
          obtain ⟨rfl, rfl⟩ := done_eval E m hv.2 hb
          rw [pend_done E hv.1, mayRunAhead_nil] at h
          cases h; exact ⟨rfl, rfl⟩
    | const k => simp [eval, evalG] at h; exact ⟨h.1.symm, h.2⟩
    | box t => simp [eval, evalG] at h; exact ⟨h.1.symm, h.2⟩
    | lam x t => simp [eval, evalG] at h; exact ⟨h.1.symm, h.2⟩
    | _ => exact hv.elim

theorem done_fill {u : Nat} {d v : Tm} (h : Done v) : Done (fillUniform u d v) := by
  induction v <;> simp_all [Done, fillUniform]

/-! ## Footprints: a run fires only what its footprint allows -/

theorem footAll_tag (E : EffCtx) (p : Site) (w : Tm) : footAll E (tag p w) = footAll E w := by
  induction w <;> simp_all [footAll, tag]

theorem footAll_tagC (E : EffCtx) (c : List Site) : ∀ w, footAll E (tagC c w) = footAll E w := by
  induction c with
  | nil => intro w; rfl
  | cons p c ih => intro w; simp only [tagC, List.foldl_cons] at *; rw [ih, footAll_tag]

theorem footAll_subst (E : EffCtx) {x : Nat} {st : Nat → List Site} {w : Tm} :
    ∀ (s : Tm) (k : Nat), ∀ e ∈ footAll E (substG x st w k s), e ∈ footAll E s ∨ e ∈ footAll E w := by
  intro s
  induction s with
  | var y =>
    intro k e he
    by_cases hxy : x = y
    · simp [substG, hxy, footAll_tagC] at he; exact Or.inr he
    · simp [substG, hxy, footAll] at he
  | letbox c y t s iht ihs =>
    intro k e he
    by_cases hxy : x = y
    · simp only [substG, if_pos hxy, footAll, List.mem_append] at he ⊢
      rcases he with he | he
      · rcases iht k e he with h | h <;> simp_all
      · exact Or.inl (Or.inr he)
    · simp only [substG, hxy, ↓reduceIte, footAll, List.mem_append] at he ⊢
      rcases he with he | he
      · rcases iht k e he with h | h <;> simp_all
      · rcases ihs _ e he with h | h <;> simp_all
  | beta y s a ihs iha =>
    intro k e he
    by_cases hxy : x = y
    · simp only [substG, if_pos hxy, footAll, List.mem_append] at he ⊢
      rcases he with he | he
      · exact Or.inl (Or.inl he)
      · rcases iha _ e he with h | h <;> simp_all
    · simp only [substG, hxy, ↓reduceIte, footAll, List.mem_append] at he ⊢
      rcases he with he | he
      · rcases ihs _ e he with h | h <;> simp_all
      · rcases iha _ e he with h | h <;> simp_all
  | rep c n y t ih =>
    intro k e he
    by_cases hxy : x = y
    · simp only [substG, hxy, ↓reduceIte, footAll] at he ⊢; exact Or.inl he
    · simp only [substG, hxy, ↓reduceIte, footAll] at he ⊢; exact ih k e he
  | lam y t ih =>
    intro k e he
    by_cases hxy : x = y
    · simp only [substG, hxy, ↓reduceIte, footAll] at he ⊢; exact Or.inl he
    · simp only [substG, hxy, ↓reduceIte, footAll] at he ⊢; exact ih k e he
  | pair a c iha ihc =>
    intro k e he
    simp only [substG, footAll, List.mem_append] at he ⊢
    rcases he with he | he
    · rcases iha _ e he with h | h <;> simp_all
    · rcases ihc _ e he with h | h <;> simp_all
  | ite c a b iha ihb =>
    intro k e he
    simp only [substG, footAll, List.mem_append] at he ⊢
    rcases he with he | he
    · rcases iha _ e he with h | h <;> simp_all
    · rcases ihb _ e he with h | h <;> simp_all
  | app f a ihf iha =>
    intro k e he
    simp only [substG, footAll, List.mem_append] at he ⊢
    rcases he with he | he
    · rcases ihf _ e he with h | h <;> simp_all
    · rcases iha _ e he with h | h <;> simp_all
  | box t ih => intro k e he; simp only [substG, footAll] at he ⊢; exact ih k e he
  | opn t ih => intro k e he; simp only [substG, footAll] at he ⊢; exact ih k e he
  | eff c t ih =>
    intro k e he
    simp only [substG, footAll, List.mem_cons] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl he)
    · rcases ih k e he with h | h <;> simp_all
  | _ => intro k e he; simp_all [substG, footAll]

theorem footAll_tuple (E : EffCtx) : ∀ ts : List Tm, footAll E (tuple ts) = ts.flatMap (footAll E)
  | [] => rfl
  | t :: ts => by simp [tuple, footAll, footAll_tuple E ts]

theorem footAll_copies (E : EffCtx) (b k x : Nat) (t : Tm) :
    ∀ e ∈ footAll E (tuple (repCopies b k x t)), e ∈ footAll E t := by
  intro e he
  simp only [footAll_tuple, repCopies, List.flatMap_map, List.mem_flatMap, footAll_tag] at he
  obtain ⟨i, _, hi⟩ := he
  rcases footAll_subst E t 0 e hi with h | h
  · exact h
  · simp [footAll] at h

/-- events fired, and the footprint of the result, lie within the source's footprint -/
theorem eval_foot (E : EffCtx) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    eval E n t = some (r, l) →
      (∀ e ∈ l, e ∈ footAll E t) ∧ (∀ e ∈ footAll E r, e ∈ footAll E t)
  | 0, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, h => by
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_foot E n ha
        split at h
        · cases h
        · next rb lb hb =>
          have ihb := eval_foot E n hb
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
        have iht := eval_foot E n ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have ihs := eval_foot E n hs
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
                have ihs := eval_foot E n hs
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
        have ihf := eval_foot E n hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := eval_foot E n ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h
                  have ihb := eval_foot E n hb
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
        have iha := eval_foot E n ha
        split at h
        · split at h
          · cases h
          · next v lb hb =>
            cases h
            have ihb := eval_foot E n hb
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
        have iht := eval_foot E n ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have ihs := eval_foot E n hs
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
      have ih := eval_foot E n h
      cases c <;> simp_all [footAll]
    | eff k t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht =>
        cases h
        have ih := eval_foot E n ht
        constructor <;> intro e he
        · simp only [List.mem_cons] at he; simp only [footAll, List.mem_cons]
          exact he.imp id (ih.1 e)
        · simp only [footAll, List.mem_cons]; exact Or.inr (ih.2 e he)
      · cases h
    | rep b k x t =>
      have ih := eval_foot E n h
      exact ⟨fun e he => footAll_copies E b k x t e (ih.1 e he),
        fun e he => footAll_copies E b k x t e (ih.2 e he)⟩
    | _ => simp [eval, evalG] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

theorem pend_sub_footAll (E : EffCtx) (t : Tm) : ∀ e ∈ pend E t, e ∈ footAll E t := by
  induction t with
  | pair a b iha ihb =>
    intro e he; simp only [pend, footAll, List.mem_append] at he ⊢; exact he.imp (iha e) (ihb e)
  | box _ _ => simp [pend]
  | lam _ _ _ => simp [pend]
  | const _ => simp [pend]
  | var _ => simp [pend]
  | _ => intro e he; simpa [pend] using he

/-- membership is monotone under appending (used for footprint bounds) -/
theorem mem_append_imp {A B C D : List Nat} (h₁ : ∀ e ∈ A, e ∈ C) (h₂ : ∀ e ∈ B, e ∈ D) :
    ∀ e ∈ A ++ B, e ∈ C ++ D := by
  intro e he; simp only [List.mem_append] at he ⊢; exact he.imp (h₁ e) (h₂ e)

/-- the events of a run lie within the source's pending footprint -/
theorem eval_events_pend (E : EffCtx) (n : Nat) {t r : Tm} {l : List Nat}
    (h : eval E n t = some (r, l)) : ∀ e ∈ l, e ∈ pend E t := by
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
            exact he.imp (eval_events_pend E n ha e) (eval_events_pend E n hb e)
          · cases h; intro e he
            simp only [pend, List.mem_append]; exact Or.inl (eval_events_pend E n ha e he)
    | box _ => simp [eval, evalG] at h; rw [h.2]; simp
    | lam _ _ => simp [eval, evalG] at h; rw [h.2]; simp
    | const _ => simp [eval, evalG] at h; rw [h.2]; simp
    | var _ => simp [eval, evalG] at h
    | _ => intro e he; simpa [pend] using (eval_foot E (n + 1) h).1 e he

/-! ## Respecting the bound: filling never enlarges the footprint -/

section Respect
variable {E : EffCtx} {u : Nat} {d : Tm} (hd : Complete d)
  (hb : ∀ e ∈ footAll E d, e ∈ E.bound u)
include hd hb

theorem footAll_fill (t : Tm) : ∀ e ∈ footAll E (fillUniform u d t), e ∈ footAll E t := by
  induction t with
  | hole w i =>
    intro e he
    by_cases h : w = u
    · subst h; simp [fillUniform, transport, mapNames_complete hd] at he
      simpa [footAll] using hb e he
    · simpa [fillUniform, h] using he
  | pair a b iha ihb => simpa [fillUniform, footAll] using mem_append_imp iha ihb
  | letbox c x a b iha ihb => simpa [fillUniform, footAll] using mem_append_imp iha ihb
  | ite c a b iha ihb => simpa [fillUniform, footAll] using mem_append_imp iha ihb
  | app a b iha ihb => simpa [fillUniform, footAll] using mem_append_imp iha ihb
  | beta x a b iha ihb => simpa [fillUniform, footAll] using mem_append_imp iha ihb
  | box t ih => simpa [fillUniform, footAll] using ih
  | rep b k x t ih => simpa [fillUniform, footAll] using ih
  | lam x t ih => simpa [fillUniform, footAll] using ih
  | opn t ih => simpa [fillUniform, footAll] using ih
  | eff k t ih =>
    intro e he; simp only [fillUniform, footAll, List.mem_cons] at he ⊢; exact he.imp id (ih e)
  | _ => simp [fillUniform, footAll]

theorem pend_fill (t : Tm) : ∀ e ∈ pend E (fillUniform u d t), e ∈ pend E t := by
  induction t with
  | hole w i =>
    intro e he
    by_cases h : w = u
    · subst h; simp [fillUniform, transport, mapNames_complete hd] at he
      simpa [pend, footAll] using hb e (pend_sub_footAll E d e he)
    · simpa [fillUniform, h] using he
  | pair a b iha ihb =>
    intro e he; simp only [fillUniform, pend, List.mem_append] at he ⊢
    exact he.imp (iha e) (ihb e)
  | box t _ => simp [fillUniform, pend]
  | lam x t _ => simp [fillUniform, pend]
  | const _ => simp [fillUniform, pend]
  | var _ => simp [fillUniform, pend]
  | _ => intro e he; simpa [pend] using footAll_fill hd hb _ e (by simpa [pend] using he)

end Respect

end Hopfkin
