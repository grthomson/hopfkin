-- Thm 2a, per-instance: resume with an in-place family = in-place rerun.
import Hopfkin.Core.PerInstanceDefs

namespace Hopfkin

/-- complete-but-for-placeholders programs run with their family to completed values -/
theorem evalG_done (E : EffCtx) (u : Nat) (F : Inst → Tm) (hFc : ∀ i, Complete (F i)) : ∀ (n : Nat) {t v : Tm} {l : List Nat},
    FamOnly u t → evalG E (famOf u F) n t = some (v, l) → Done v ∧ FamOnly u v
  | 0, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, v, l, hc, h => by
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_done E u F hFc n hc.1 ha
        split at h
        · cases h
        · next rb lb hb =>
          have ihb := evalG_done E u F hFc n hc.2 hb
          rw [pend_done E iha.1, mayRunAhead_nil] at h
          cases h; exact ⟨⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_done E u F hFc n hc.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v' l₂ hs => cases h; exact evalG_done E u F hFc n (famOnly_subst (w := w) iht.2 0 hc.2) hs
          · cases h
        · rw [isIndet_done iht.1] at h; cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := evalG_done E u F hFc n hc.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := evalG_done E u F hFc n hc.2 ha
          rw [pend_done E ihf.1, mayRunAhead_nil] at h
          simp only [↓reduceIte] at h
          split at h
          · next x s hl =>
            rw [unlam_eq_some] at hl; subst hl
            rw [pend_done E iha.1] at h
            simp only [List.isEmpty_nil, ↓reduceIte] at h
            split at h
            · cases h
            · next v' lb hb =>
              cases h; exact evalG_done E u F hFc n (famOnly_subst (w := ra) (s := s) iha.2 0 ihf.2) hb
          · rw [isIndet_done ihf.1] at h; cases h
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_done E u F hFc n hc.2 ha
        rw [pend_done E iha.1] at h
        simp only [List.isEmpty_nil, ↓reduceIte] at h
        split at h
        · cases h
        · next v' lb hb =>
          cases h; exact evalG_done E u F hFc n (famOnly_subst iha.2 0 hc.1) hb
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_done E u F hFc n (t := t) hc ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v' l₂ hs => cases h; exact evalG_done E u F hFc n (t := w) iht.2 hs
          · cases h
        · rw [isIndet_done iht.1] at h; cases h
    | ite c t s => cases c <;> exact evalG_done E u F hFc n (by simp_all [FamOnly]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v' l' ht => cases h; exact evalG_done E u F hFc n (t := t) hc ht
      · cases h
    | rep b k x t => exact evalG_done E u F hFc n (t := tuple (repCopies b k x t)) (famOnly_copies hc) h
    | hole _ _ => exact hc.elim
    | fam w i =>
      simp only [FamOnly] at hc; rw [hc] at h
      simp [evalG, famOf, transport, mapNames_complete (hFc i)] at h
      exact evalG_done E u F hFc n (famOnly_of_complete (hFc i)) h
    | var _ => simp [eval, evalG] at h
    | const k => simp [eval, evalG] at h; rw [← h.1]; exact ⟨trivial, trivial⟩
    | box t => simp [eval, evalG] at h; rw [← h.1]; exact ⟨trivial, hc⟩
    | lam x t => simp [eval, evalG] at h; rw [← h.1]; exact ⟨trivial, hc⟩

/-- **Thm 2a, per-instance (in-place families).** Let `u` be the only hole of `t`, with a
nonempty effect bound, and `F` a family of closed, hole-free fillers within the bound, keyed by
site. The reference is a rerun of `t` in which each copy of `?u` runs `F key` at the moment it
is reached (`evalG (famOf u F)` on `defer u t`); per-instance resume runs the partial result the
same way (keys of copies not yet made are only fixed when they are made). If the reference gives
`(v, lf)`, resume gives `v` and a log `lr` with `lp ++ lr` trace-equivalent to `lf`. -/
theorem resume_family (E : EffCtx) (u : Nat) (F : Inst → Tm) (hFc : ∀ i, Complete (F i))
    (hFcl : ∀ i, Closed (F i)) (hb : ∀ i, ∀ e ∈ footAll E (F i), e ∈ E.bound u)
    (hne : E.bound u ≠ []) :
    ∀ (n : Nat) {t r : Tm} {lp : List Nat}, OnlyHole u t → eval E n t = some (r, lp) →
      ∀ (m : Nat) {v : Tm} {lf : List Nat}, evalG E (famOf u F) m (defer u t) = some (v, lf) →
        ∃ m₁ lr, evalG E (famOf u F) m₁ (defer u r) = some (v, lr) ∧
          TraceEq E.indep (lp ++ lr) lf
  | 0, _, _, _, _, hp, _, _, _, _ => by simp [eval, evalG] at hp
  | n + 1, t, r, lp, ho, hp, m, v, lf, hf => by
    have IH : ∀ {t r : Tm} {lp : List Nat}, OnlyHole u t → eval E n t = some (r, lp) →
        ∀ (m : Nat) {v : Tm} {lf : List Nat}, evalG E (famOf u F) m (defer u t) = some (v, lf) →
          ∃ m₁ lr, evalG E (famOf u F) m₁ (defer u r) = some (v, lr) ∧
            TraceEq E.indep (lp ++ lr) lf :=
      fun {_ _ _} ho hp m {_ _} hf => resume_family E u F hFc hFcl hb hne n ho hp m hf
    have hΦ : ∀ w i d, famOf u F w i = some d → ∀ e ∈ footAll E d, e ∈ E.bound w := by
      intro w i d h e he
      simp only [famOf] at h
      split at h
      · next hw => subst hw; cases h; exact hb i e he
      · cases h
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
        simp only [defer, evalG] at hf; split at hf
        · next v' LT hT =>
          cases hf
          obtain ⟨m₁, lr, h1, t1⟩ := IH (t := t0) ho hp0 m hT
          exact ⟨m₁, lr, h1, by simpa using (TraceEq.refl' E.indep [k]).append t1⟩
        · cases hf
      · cases hp
    | ite c a b =>
      cases c
      · simp only [eval, evalG, defer, Bool.false_eq_true, ↓reduceIte] at hp hf
        exact IH ho.2 hp m hf
      · simp only [eval, evalG, defer, ↓reduceIte] at hp hf
        exact IH ho.1 hp m hf
    | rep b k x t0 =>
      simp only [eval, evalG] at hp
      simp only [defer, evalG] at hf
      rw [← defer_copies] at hf
      exact IH (t := tuple (repCopies b k x t0)) (onlyHole_copies ho) hp m hf
    | pair a c =>
      obtain ⟨hoa, hoc⟩ := ho
      simp only [defer, evalG] at hf
      split at hf
      · cases hf
      · next va LA hA =>
        split at hf
        · cases hf
        · next vc LC hC =>
          have hva := evalG_done E u F hFc m (famOnly_defer hoa) hA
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
                · show evalG E (famOf u F) (max m₁ m₂ + 1) (.pair (defer u ra) (defer u rc)) = _
                  simp only [eval, evalG, evalG_le E (Nat.le_max_left _ _) h1,
                    evalG_le E (Nat.le_max_right _ _) h2, pend_done E hva.1, mayRunAhead_nil,
                    ↓reduceIte]
                · have hind : ∀ e ∈ lc, ∀ g ∈ la', E.indep e g = true := by
                    intro e he g hg
                    have hg' := pend_defer_le ra g (evalG_events_pend E hΦ m₁ h1 g hg)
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
                show evalG E (famOf u F) (max m₁ m + 1) (.pair (defer u ra) (defer u c)) = _
                simp only [eval, evalG, evalG_le E (Nat.le_max_left _ _) h1,
                  evalG_le E (Nat.le_max_right _ _) hC, pend_done E hva.1, mayRunAhead_nil,
                  ↓reduceIte]
    | letbox b x t0 s =>
      obtain ⟨ho0, hos⟩ := ho
      simp only [defer, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := evalG_done E u F hFc m (famOnly_defer ho0) hF0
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
                obtain ⟨hR, rfl⟩ := doneG_eval E (famOf u F) m₁ (done_defer (show Done (Tm.box w) from trivial)) h1
                simp only [defer, Tm.box.injEq] at hR
                subst hR
                split at hp
                · next v0 l2 hp2 =>
                  cases hp
                  have hF2' : evalG E (famOf u F) m (defer u (substG x (bsite b) w 0 s)) =
                      some (v, LF2) := by
                    rw [defer_substG]; exact hF2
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
                    show evalG E (famOf u F) (max m₁ m + 1)
                      (.letbox b x (defer u r') (defer u s)) = _
                    simp only [eval, evalG, evalG_le E (Nat.le_max_left _ _) h1, unbox,
                      evalG_le E (Nat.le_max_right _ _) hF2]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | opn t0 =>
      simp only [defer, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := evalG_done E u F hFc m (famOnly_defer (t := t0) ho) hF0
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
                obtain ⟨hR, rfl⟩ := doneG_eval E (famOf u F) m₁ (done_defer (show Done (Tm.box w) from trivial)) h1
                simp only [defer, Tm.box.injEq] at hR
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
                  show evalG E (famOf u F) (max m₁ m + 1) (.opn (defer u r')) = _
                  simp only [eval, evalG, evalG_le E (Nat.le_max_left _ _) h1, unbox,
                    evalG_le E (Nat.le_max_right _ _) hFW]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | beta x s a =>
      obtain ⟨hos, hoa⟩ := ho
      simp only [defer, evalG] at hf
      split at hf
      · cases hf
      · next RA LA hRA =>
        have hRAd := evalG_done E u F hFc m (famOnly_defer hoa) hRA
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
                obtain ⟨hRA', rfl⟩ := doneG_eval E (famOf u F) m₂ (done_defer hDra) h2
                subst hRA'
                have hB' : evalG E (famOf u F) m (defer u (substG x lsite ra 0 s)) = some (v, LB) := by
                  rw [defer_substG]; exact hB
                obtain ⟨m₃, lr, h3, t3⟩ := IH (onlyHole_subst hora 0 hos) hpb m hB'
                have e2 : TraceEq E.indep la LA := by simpa using t2
                exact ⟨m₃, lr, h3, by simpa only [List.append_assoc] using e2.append t3⟩
            · next he =>
              cases hp
              refine ⟨max m₂ m + 1, la' ++ LB, ?_, by
                simpa only [List.append_assoc] using t2.append (TraceEq.refl' E.indep LB)⟩
              show evalG E (famOf u F) (max m₂ m + 1) (.beta x (defer u s) (defer u ra)) = _
              simp only [eval, evalG, evalG_le E (Nat.le_max_left _ _) h2, pend_done E hRAd.1,
                List.isEmpty_nil, ↓reduceIte, evalG_le E (Nat.le_max_right _ _) hB]
    | app f a =>
      obtain ⟨hof, hoa⟩ := ho
      simp only [defer, evalG] at hf
      split at hf
      · cases hf
      · next RF LF hRF =>
        have hRFd := evalG_done E u F hFc m (famOnly_defer hof) hRF
        split at hf
        · cases hf
        · next RA LA hRA =>
          have hRAd := evalG_done E u F hFc m (famOnly_defer hoa) hRA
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
                        doneG_eval E (famOf u F) m₁ (done_defer (show Done (Tm.lam x s) from trivial)) h1
                      simp only [defer, Tm.lam.injEq] at hR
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
                          obtain ⟨hRA', rfl⟩ := doneG_eval E (famOf u F) m₂ (done_defer hDra) h2
                          subst hRA'
                          have hB' : evalG E (famOf u F) m (defer u (substG x' lsite ra 0 s)) =
                              some (v, LB) := by
                            rw [defer_substG]; exact hB
                          obtain ⟨m₃, lr, h3, t3⟩ :=
                            IH (onlyHole_subst (w := ra) (s := s) hora 0 horf) hpb m hB'
                          refine ⟨m₃, lr, h3, ?_⟩
                          have e1 : TraceEq E.indep lf_ LF := by simpa using t1
                          have e2 : TraceEq E.indep la LA := by simpa using t2
                          simpa only [List.append_assoc] using e1.append (e2.append t3)
                      · next he =>
                        cases hp
                        refine ⟨max (max m₁ m₂) m + 1, la' ++ LB, ?_, ?_⟩
                        · show evalG E (famOf u F) _ (.app (defer u (.lam x' s)) (defer u ra)) = _
                          simp only [eval, evalG,
                            evalG_le E (le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ m)) h1,
                            evalG_le E (le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ m)) h2,
                            pend_done E hRFd.1, mayRunAhead_nil, ↓reduceIte, unlam,
                            pend_done E hRAd.1, List.isEmpty_nil,
                            evalG_le E (Nat.le_max_right _ _) hB, List.nil_append]
                        · have e1 : TraceEq E.indep lf_ LF := by simpa using t1
                          simpa only [List.append_assoc] using
                            e1.append (t2.append (TraceEq.refl' E.indep LB))
                    · next hl =>
                      split at hp
                      · next hi =>
                        cases hp
                        refine ⟨max (max m₁ m₂) m + 1, lf' ++ la' ++ LB, ?_, ?_⟩
                        · show evalG E (famOf u F) _ (.app (defer u rf) (defer u ra)) = _
                          simp only [eval, evalG,
                            evalG_le E (le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ m)) h1,
                            evalG_le E (le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ m)) h2,
                            pend_done E hRFd.1, mayRunAhead_nil, ↓reduceIte, unlam,
                            pend_done E hRAd.1, List.isEmpty_nil,
                            evalG_le E (Nat.le_max_right _ _) hB]
                        · have hind : ∀ e ∈ la, ∀ g ∈ lf', E.indep e g = true := by
                            intro e he g hg
                            have hg' := pend_defer_le rf g (evalG_events_pend E hΦ m₁ h1 g hg)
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
                    · show evalG E (famOf u F) _ (.app (defer u rf) (defer u a)) = _
                      simp only [eval, evalG, evalG_le E (Nat.le_max_left _ _) h1,
                        evalG_le E (Nat.le_max_right _ _) hRA, pend_done E hRFd.1, mayRunAhead_nil,
                        ↓reduceIte, unlam, pend_done E hRAd.1, List.isEmpty_nil,
                        evalG_le E (Nat.le_max_right _ _) hB]
                    · simpa only [List.append_assoc] using
                        t1.append (TraceEq.refl' E.indep (LA ++ LB))
          · split at hf
            · next hi => rw [isIndet_done hRFd.1] at hi; cases hi
            · cases hf


end Hopfkin
