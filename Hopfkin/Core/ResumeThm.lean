-- Thm 2a: effect-correct fill-and-resume (effectful holes, complete fill, hole-free filler).
import Hopfkin.Core.EvalFacts

namespace Hopfkin

/-! ## Residuals contain the hole -/

/-- some hole named `u` occurs -/
def HasHole (u : Nat) : Tm → Prop
  | .hole w _       => w = u
  | .pair a b       => HasHole u a ∨ HasHole u b
  | .box t          => HasHole u t
  | .letbox _ _ t s => HasHole u t ∨ HasHole u s
  | .ite _ t s      => HasHole u t ∨ HasHole u s
  | .eff _ t        => HasHole u t
  | .rep _ _ _ t    => HasHole u t
  | .lam _ t        => HasHole u t
  | .app f a        => HasHole u f ∨ HasHole u a
  | .beta _ s a     => HasHole u s ∨ HasHole u a
  | .opn t          => HasHole u t
  | _               => False

theorem hasHole_foot (E : EffCtx) (u : Nat) :
    ∀ (t : Tm), HasHole u t → ∀ e ∈ E.bound u, e ∈ footAll E t := by
  intro t
  induction t with
  | hole w i => intro h e he; simp only [HasHole] at h; subst h; exact he
  | pair a b iha ihb =>
    intro h e he; simp only [HasHole] at h; simp only [footAll, List.mem_append]
    exact h.imp (fun h => iha h e he) (fun h => ihb h e he)
  | letbox c x a b iha ihb =>
    intro h e he; simp only [HasHole] at h; simp only [footAll, List.mem_append]
    exact h.imp (fun h => iha h e he) (fun h => ihb h e he)
  | ite c a b iha ihb =>
    intro h e he; simp only [HasHole] at h; simp only [footAll, List.mem_append]
    exact h.imp (fun h => iha h e he) (fun h => ihb h e he)
  | app a b iha ihb =>
    intro h e he; simp only [HasHole] at h; simp only [footAll, List.mem_append]
    exact h.imp (fun h => iha h e he) (fun h => ihb h e he)
  | beta x a b iha ihb =>
    intro h e he; simp only [HasHole] at h; simp only [footAll, List.mem_append]
    exact h.imp (fun h => iha h e he) (fun h => ihb h e he)
  | box t ih => intro h e he; exact ih h e he
  | rep b k x t ih => intro h e he; exact ih h e he
  | lam x t ih => intro h e he; exact ih h e he
  | opn t ih => intro h e he; exact ih h e he
  | eff k t ih => intro h e he; simp only [footAll, List.mem_cons]; exact Or.inr (ih h e he)
  | _ => intro h; exact h.elim

theorem foot_ne {E : EffCtx} {u : Nat} (hne : E.bound u ≠ []) {t : Tm} (h : HasHole u t) :
    footAll E t ≠ [] := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  intro h0
  have := hasHole_foot E u t h e he
  rw [h0] at this; simp at this

theorem residual_shape {E : EffCtx} {u : Nat} (hne : E.bound u ≠ []) {R : Tm}
    (hp : pend E R = footAll E R) (hh : HasHole u R) :
    (isIndet R = true → HasHole u R) ∧ (pend E R ≠ [] → HasHole u R) ∧ (pend E R = [] → Done R) :=
  ⟨fun _ => hh, fun _ => hh, fun h0 => absurd (hp ▸ h0) (foot_ne hne hh)⟩

theorem ne_nil_of_not_mayRunAhead {E : EffCtx} {f l : List Nat}
    (h : ¬ mayRunAhead E f l = true) : f ≠ [] := by
  intro h0; rw [h0, mayRunAhead_nil] at h; exact h rfl

/-- With an effectful hole (nonempty bound), every indeterminate or pending partial result
contains the hole, and a partial result with nothing pending is a completed value. -/
theorem eval_shape (E : EffCtx) (u : Nat) (hne : E.bound u ≠ []) :
    ∀ (n : Nat) {t r : Tm} {l : List Nat}, OnlyHole u t → eval E n t = some (r, l) →
      (isIndet r = true → HasHole u r) ∧ (pend E r ≠ [] → HasHole u r) ∧ (pend E r = [] → Done r)
  | 0, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, ho, h => by
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_shape E u hne n ho.1 ha
        split at h
        · cases h
        · next rc lc hc =>
          have ihc := eval_shape E u hne n ho.2 hc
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
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_shape E u hne n ho.1 ht
        have hot := eval_onlyHole E u n ho.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h; exact eval_shape E u hne n (onlyHole_subst (w := w) hot 0 ho.2) hs
          · cases h
        · split at h
          · next hi =>
            split at h
            · next he =>
              exfalso; exact foot_ne hne (iht.1 hi) (List.isEmpty_iff.mp he)
            · cases h; exact residual_shape hne (by simp [pend]) (Or.inl (iht.1 hi))
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := eval_shape E u hne n ho.1 hf
        have hof := eval_onlyHole E u n ho.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := eval_shape E u hne n ho.2 ha
          have hoa := eval_onlyHole E u n ho.2 ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h
                  exact eval_shape E u hne n (onlyHole_subst (w := ra) (s := s) hoa 0 hof) hb
              · next he =>
                cases h
                have hpa : pend E ra ≠ [] := fun h0 => he (by simp [h0])
                exact residual_shape hne (by simp [pend]) (Or.inr (iha.2.1 hpa))
            · split at h
              · next hi => cases h; exact residual_shape hne (by simp [pend]) (Or.inl (ihf.1 hi))
              · cases h
          · next hm =>
            cases h
            exact residual_shape hne (by simp [pend]) (Or.inl (ihf.2.1 (ne_nil_of_not_mayRunAhead hm)))
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_shape E u hne n ho.2 ha
        have hoa := eval_onlyHole E u n ho.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hb => cases h; exact eval_shape E u hne n (onlyHole_subst hoa 0 ho.1) hb
        · next he =>
          cases h
          have hpa : pend E ra ≠ [] := fun h0 => he (by simp [h0])
          exact residual_shape hne (by simp [pend]) (Or.inr (iha.2.1 hpa))
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_shape E u hne n (t := t) ho ht
        have hot := eval_onlyHole E u n (t := t) ho ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_shape E u hne n (t := w) hot hs
          · cases h
        · split at h
          · next hi => cases h; exact residual_shape hne (by simp [pend]) (iht.1 hi)
          · cases h
    | ite c t s => cases c <;> exact eval_shape E u hne n (by simp_all [OnlyHole]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht => cases h; exact eval_shape E u hne n (t := t) ho ht
      · cases h
    | rep b k x t => exact eval_shape E u hne n (t := tuple (repCopies b k x t)) (onlyHole_copies ho) h
    | hole w i =>
      simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun _ => ho, fun _ => ho, fun hp => ?_⟩
      simp only [OnlyHole] at ho; subst ho
      simp [pend, footAll] at hp; exact absurd hp hne
    | fam _ _ => exact ho.elim
    | var _ => simp [eval, evalG] at h
    | const _ => simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩
    | box _ => simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩
    | lam _ _ => simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩

/-! ## Thm 2a -/

/-- **Thm 2a (effect-correct fill-and-resume, effectful holes).** Let `u` be the only hole of
`t`, with a nonempty effect bound, and fill it with a closed, hole-free `d` that respects the
bound. If the partial run gives `(r, lp)` and the rerun `eval (fill t)` gives `(v, lf)`, then
resuming `fill r` gives the same value `v` and a log `lr` with `lp ++ lr` trace-equivalent to
`lf`: the partial run's events form a downset of the rerun's trace. -/
theorem resume_effectful (E : EffCtx) (u : Nat) (d : Tm) (hd : Complete d) (hdc : Closed d)
    (hb : ∀ e ∈ footAll E d, e ∈ E.bound u) (hne : E.bound u ≠ []) :
    ∀ (n : Nat) {t r : Tm} {lp : List Nat}, OnlyHole u t → eval E n t = some (r, lp) →
      ∀ (m : Nat) {v : Tm} {lf : List Nat}, eval E m (fillUniform u d t) = some (v, lf) →
        ∃ m₁ lr, eval E m₁ (fillUniform u d r) = some (v, lr) ∧ TraceEq E.indep (lp ++ lr) lf
  | 0, _, _, _, _, hp, _, _, _, _ => by simp [eval, evalG] at hp
  | n + 1, t, r, lp, ho, hp, m, v, lf, hf => by
    have IH : ∀ {t r : Tm} {lp : List Nat}, OnlyHole u t → eval E n t = some (r, lp) →
        ∀ (m : Nat) {v : Tm} {lf : List Nat}, eval E m (fillUniform u d t) = some (v, lf) →
          ∃ m₁ lr, eval E m₁ (fillUniform u d r) = some (v, lr) ∧
            TraceEq E.indep (lp ++ lr) lf :=
      fun {_ _ _} ho hp m {_ _} hf => resume_effectful E u d hd hdc hb hne n ho hp m hf
    cases m with
    | zero => simp [eval, evalG] at hf
    | succ m =>
    cases t with
    | const k =>
      simp [eval, evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | box w =>
      simp [eval, evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | lam x w =>
      simp [eval, evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | hole w i =>
      simp [eval, evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | fam _ _ => exact ho.elim
    | var _ => simp [eval, evalG] at hp
    | eff k t0 =>
      simp only [eval, evalG] at hp; split at hp
      · next r0 l0 hp0 =>
        cases hp
        simp only [fillUniform, eval, evalG] at hf; split at hf
        · next v' LT hT =>
          cases hf
          obtain ⟨m₁, lr, h1, t1⟩ := IH (t := t0) ho hp0 m hT
          exact ⟨m₁, lr, h1, by simpa using (TraceEq.refl' E.indep [k]).append t1⟩
        · cases hf
      · cases hp
    | ite c a b =>
      cases c
      · simp only [eval, evalG, fillUniform, Bool.false_eq_true, ↓reduceIte] at hp hf
        exact IH ho.2 hp m hf
      · simp only [eval, evalG, fillUniform, ↓reduceIte] at hp hf
        exact IH ho.1 hp m hf
    | rep b k x t0 =>
      simp only [eval, evalG] at hp
      simp only [fillUniform, eval, evalG] at hf
      rw [← fill_copies hd hdc] at hf
      exact IH (t := tuple (repCopies b k x t0)) (onlyHole_copies ho) hp m hf
    | pair a c =>
      obtain ⟨hoa, hoc⟩ := ho
      simp only [fillUniform, eval, evalG] at hf
      split at hf
      · cases hf
      · next va LA hA =>
        split at hf
        · cases hf
        · next vc LC hC =>
          have hva := eval_done E m (complete_fill hd hoa) hA
          rw [pend_done E hva.1, mayRunAhead_nil] at hf
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          simp only [eval, evalG] at hp
          split at hp
          · cases hp
          · next ra la hpa =>
            obtain ⟨m₁, la', h1, t1⟩ := IH hoa hpa m hA
            split at hp
            · cases hp
            · next rc lc hpc =>
              split at hp
              · next hm =>
                cases hp
                obtain ⟨m₂, lc', h2, t2⟩ := IH hoc hpc m hC
                refine ⟨max m₁ m₂ + 1, la' ++ lc', ?_, ?_⟩
                · show eval E (max m₁ m₂ + 1) (.pair (fillUniform u d ra) (fillUniform u d rc)) = _
                  simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                    eval_le E (Nat.le_max_right _ _) h2, pend_done E hva.1, mayRunAhead_nil,
                    ↓reduceIte]
                · have hind : ∀ e ∈ lc, ∀ g ∈ la', E.indep e g = true := by
                    intro e he g hg
                    have hg' := pend_fill hd hb ra g (eval_events_pend E m₁ h1 g hg)
                    simp only [mayRunAhead, List.all_eq_true] at hm
                    exact hm e he g hg'
                  have hsw : TraceEq E.indep (lc ++ (la' ++ lc')) (la' ++ (lc ++ lc')) := by
                    simpa only [List.append_assoc] using
                      (TraceEq.comm_blocks hind).append (TraceEq.refl' E.indep lc')
                  have e2 : TraceEq E.indep (la ++ (la' ++ (lc ++ lc'))) (LA ++ LC) := by
                    simpa only [List.append_assoc] using t1.append t2
                  simpa only [List.append_assoc] using
                    ((TraceEq.refl' E.indep la).append hsw).trans' e2
              · cases hp
                refine ⟨max m₁ m + 1, la' ++ LC, ?_, by
                  simpa only [List.append_assoc] using t1.append (TraceEq.refl' E.indep LC)⟩
                show eval E (max m₁ m + 1) (.pair (fillUniform u d ra) (fillUniform u d c)) = _
                simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                  eval_le E (Nat.le_max_right _ _) hC, pend_done E hva.1, mayRunAhead_nil,
                  ↓reduceIte]
    | letbox b x t0 s =>
      obtain ⟨ho0, hos⟩ := ho
      simp only [fillUniform, eval, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := eval_done E m (complete_fill hd ho0) hF0
        split at hf
        · next W hW =>
          rw [unbox_eq_some] at hW; subst hW
          split at hf
          · next v' LF2 hF2 =>
            cases hf
            simp only [eval, evalG] at hp
            split at hp
            · cases hp
            · next r' l1 hp0 =>
              obtain ⟨m₁, l1', h1, t1⟩ := IH ho0 hp0 m hF0
              have hor := eval_onlyHole E u n ho0 hp0
              split at hp
              · next w hw =>
                rw [unbox_eq_some] at hw; subst hw
                obtain ⟨hR, rfl⟩ := done_eval E m₁ (done_fill (show Done (Tm.box w) from trivial)) h1
                simp only [fillUniform, Tm.box.injEq] at hR
                subst hR
                split at hp
                · next v0 l2 hp2 =>
                  cases hp
                  have hF2' : eval E m (fillUniform u d (substG x (bsite b) w 0 s)) =
                      some (v, LF2) := by
                    rw [fill_substG hd hdc]; exact hF2
                  obtain ⟨m₂, lr, h2, t2⟩ := IH (onlyHole_subst (w := w) hor 0 hos) hp2 m hF2'
                  have e1 : TraceEq E.indep l1 LF1 := by simpa using t1
                  exact ⟨m₂, lr, h2, by simpa only [List.append_assoc] using e1.append t2⟩
                · cases hp
              · split at hp
                · next hi =>
                  split at hp
                  · next he =>
                    exfalso
                    exact foot_ne hne ((eval_shape E u hne n ho0 hp0).1 hi) (List.isEmpty_iff.mp he)
                  · cases hp
                    refine ⟨max m₁ m + 1, l1' ++ LF2, ?_, by
                      simpa only [List.append_assoc] using t1.append (TraceEq.refl' E.indep LF2)⟩
                    show eval E (max m₁ m + 1)
                      (.letbox b x (fillUniform u d r') (fillUniform u d s)) = _
                    simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1, unbox,
                      eval_le E (Nat.le_max_right _ _) hF2]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | opn t0 =>
      simp only [fillUniform, eval, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := eval_done E m (complete_fill hd (t := t0) ho) hF0
        split at hf
        · next W hW =>
          rw [unbox_eq_some] at hW; subst hW
          split at hf
          · next v' LW hFW =>
            cases hf
            simp only [eval, evalG] at hp
            split at hp
            · cases hp
            · next r' l1 hp0 =>
              obtain ⟨m₁, l1', h1, t1⟩ := IH (t := t0) ho hp0 m hF0
              split at hp
              · next w hw =>
                rw [unbox_eq_some] at hw; subst hw
                obtain ⟨hR, rfl⟩ := done_eval E m₁ (done_fill (show Done (Tm.box w) from trivial)) h1
                simp only [fillUniform, Tm.box.injEq] at hR
                subst hR
                split at hp
                · next v0 l2 hp2 =>
                  cases hp
                  have how : OnlyHole u w := eval_onlyHole E u n (t := t0) (r := .box w) ho hp0
                  obtain ⟨m₂, lr, h2, t2⟩ := IH how hp2 m hFW
                  have e1 : TraceEq E.indep l1 LF1 := by simpa using t1
                  exact ⟨m₂, lr, h2, by simpa only [List.append_assoc] using e1.append t2⟩
                · cases hp
              · split at hp
                · cases hp
                  refine ⟨max m₁ m + 1, l1' ++ LW, ?_, by
                    simpa only [List.append_assoc] using t1.append (TraceEq.refl' E.indep LW)⟩
                  show eval E (max m₁ m + 1) (.opn (fillUniform u d r')) = _
                  simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1, unbox,
                    eval_le E (Nat.le_max_right _ _) hFW]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | beta x s a =>
      obtain ⟨hos, hoa⟩ := ho
      simp only [fillUniform, eval, evalG] at hf
      split at hf
      · cases hf
      · next RA LA hRA =>
        have hRAd := eval_done E m (complete_fill hd hoa) hRA
        rw [pend_done E hRAd.1] at hf
        simp only [List.isEmpty_nil, ↓reduceIte] at hf
        split at hf
        · cases hf
        · next v' LB hB =>
          cases hf
          simp only [eval, evalG] at hp
          split at hp
          · cases hp
          · next ra la hpa =>
            obtain ⟨m₂, la', h2, t2⟩ := IH hoa hpa m hRA
            have hora := eval_onlyHole E u n hoa hpa
            split at hp
            · next he =>
              split at hp
              · cases hp
              · next vb lb hpb =>
                cases hp
                have hDra : Done ra := (eval_shape E u hne n hoa hpa).2.2 (List.isEmpty_iff.mp he)
                obtain ⟨hRA', rfl⟩ := done_eval E m₂ (done_fill hDra) h2
                subst hRA'
                have hB' : eval E m (fillUniform u d (substG x lsite ra 0 s)) = some (v, LB) := by
                  rw [fill_substG hd hdc]; exact hB
                obtain ⟨m₃, lr, h3, t3⟩ := IH (onlyHole_subst hora 0 hos) hpb m hB'
                have e2 : TraceEq E.indep la LA := by simpa using t2
                exact ⟨m₃, lr, h3, by simpa only [List.append_assoc] using e2.append t3⟩
            · next he =>
              cases hp
              refine ⟨max m₂ m + 1, la' ++ LB, ?_, by
                simpa only [List.append_assoc] using t2.append (TraceEq.refl' E.indep LB)⟩
              show eval E (max m₂ m + 1) (.beta x (fillUniform u d s) (fillUniform u d ra)) = _
              simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h2, pend_done E hRAd.1,
                List.isEmpty_nil, ↓reduceIte, eval_le E (Nat.le_max_right _ _) hB]
    | app f a =>
      obtain ⟨hof, hoa⟩ := ho
      simp only [fillUniform, eval, evalG] at hf
      split at hf
      · cases hf
      · next RF LF hRF =>
        have hRFd := eval_done E m (complete_fill hd hof) hRF
        split at hf
        · cases hf
        · next RA LA hRA =>
          have hRAd := eval_done E m (complete_fill hd hoa) hRA
          rw [pend_done E hRFd.1, mayRunAhead_nil] at hf
          simp only [↓reduceIte] at hf
          split at hf
          · next x' S hl' =>
            rw [unlam_eq_some] at hl'; subst hl'
            rw [pend_done E hRAd.1] at hf
            simp only [List.isEmpty_nil, ↓reduceIte] at hf
            split at hf
            · cases hf
            · next v' LB hB =>
              cases hf
              simp only [eval, evalG] at hp
              split at hp
              · cases hp
              · next rf lf_ hpf =>
                obtain ⟨m₁, lf', h1, t1⟩ := IH hof hpf m hRF
                have horf := eval_onlyHole E u n hof hpf
                split at hp
                · cases hp
                · next ra la hpa =>
                  obtain ⟨m₂, la', h2, t2⟩ := IH hoa hpa m hRA
                  have hora := eval_onlyHole E u n hoa hpa
                  split at hp
                  · next hm =>
                    split at hp
                    · next x s hl =>
                      rw [unlam_eq_some] at hl; subst hl
                      obtain ⟨hR, rfl⟩ :=
                        done_eval E m₁ (done_fill (show Done (Tm.lam x s) from trivial)) h1
                      simp only [fillUniform, Tm.lam.injEq] at hR
                      obtain ⟨hx, hS⟩ := hR
                      subst hx; subst hS
                      split at hp
                      · next he =>
                        split at hp
                        · cases hp
                        · next vb lb hpb =>
                          cases hp
                          have hDra : Done ra :=
                            (eval_shape E u hne n hoa hpa).2.2 (List.isEmpty_iff.mp he)
                          obtain ⟨hRA', rfl⟩ := done_eval E m₂ (done_fill hDra) h2
                          subst hRA'
                          have hB' : eval E m (fillUniform u d (substG x' lsite ra 0 s)) =
                              some (v, LB) := by
                            rw [fill_substG hd hdc]; exact hB
                          obtain ⟨m₃, lr, h3, t3⟩ :=
                            IH (onlyHole_subst (w := ra) (s := s) hora 0 horf) hpb m hB'
                          refine ⟨m₃, lr, h3, ?_⟩
                          have e1 : TraceEq E.indep lf_ LF := by simpa using t1
                          have e2 : TraceEq E.indep la LA := by simpa using t2
                          simpa only [List.append_assoc] using e1.append (e2.append t3)
                      · next he =>
                        cases hp
                        refine ⟨max (max m₁ m₂) m + 1, la' ++ LB, ?_, ?_⟩
                        · show eval E _ (.app (fillUniform u d (.lam x' s)) (fillUniform u d ra)) = _
                          simp only [eval, evalG,
                            eval_le E (le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ m)) h1,
                            eval_le E (le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ m)) h2,
                            pend_done E hRFd.1, mayRunAhead_nil, ↓reduceIte, unlam,
                            pend_done E hRAd.1, List.isEmpty_nil,
                            eval_le E (Nat.le_max_right _ _) hB, List.nil_append]
                        · have e1 : TraceEq E.indep lf_ LF := by simpa using t1
                          simpa only [List.append_assoc] using
                            e1.append (t2.append (TraceEq.refl' E.indep LB))
                    · next hl =>
                      split at hp
                      · next hi =>
                        cases hp
                        refine ⟨max (max m₁ m₂) m + 1, lf' ++ la' ++ LB, ?_, ?_⟩
                        · show eval E _ (.app (fillUniform u d rf) (fillUniform u d ra)) = _
                          simp only [eval, evalG,
                            eval_le E (le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ m)) h1,
                            eval_le E (le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ m)) h2,
                            pend_done E hRFd.1, mayRunAhead_nil, ↓reduceIte, unlam,
                            pend_done E hRAd.1, List.isEmpty_nil,
                            eval_le E (Nat.le_max_right _ _) hB]
                        · have hind : ∀ e ∈ la, ∀ g ∈ lf', E.indep e g = true := by
                            intro e he g hg
                            have hg' := pend_fill hd hb rf g (eval_events_pend E m₁ h1 g hg)
                            simp only [mayRunAhead, List.all_eq_true] at hm
                            exact hm e he g hg'
                          have hsw : TraceEq E.indep (la ++ (lf' ++ (la' ++ LB)))
                              (lf' ++ (la ++ (la' ++ LB))) := by
                            simpa only [List.append_assoc] using
                              (TraceEq.comm_blocks hind).append (TraceEq.refl' E.indep (la' ++ LB))
                          have e2 : TraceEq E.indep (lf_ ++ (lf' ++ (la ++ (la' ++ LB))))
                              (LF ++ (LA ++ LB)) := by
                            simpa only [List.append_assoc] using
                              t1.append (t2.append (TraceEq.refl' E.indep LB))
                          simpa only [List.append_assoc] using
                            ((TraceEq.refl' E.indep lf_).append hsw).trans' e2
                      · cases hp
                  · next hm =>
                    cases hp
                    refine ⟨max m₁ m + 1, lf' ++ LA ++ LB, ?_, ?_⟩
                    · show eval E _ (.app (fillUniform u d rf) (fillUniform u d a)) = _
                      simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                        eval_le E (Nat.le_max_right _ _) hRA, pend_done E hRFd.1, mayRunAhead_nil,
                        ↓reduceIte, unlam, pend_done E hRAd.1, List.isEmpty_nil,
                        eval_le E (Nat.le_max_right _ _) hB]
                    · simpa only [List.append_assoc] using
                        t1.append (TraceEq.refl' E.indep (LA ++ LB))
          · split at hf
            · next hi => rw [isIndet_done hRFd.1] at hi; cases hi
            · cases hf

end Hopfkin
