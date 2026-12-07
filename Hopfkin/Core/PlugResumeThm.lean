-- Thm 2a for parallel fills, the composition lemma, and Thm 3 (diamond).
import Hopfkin.Core.PlugResume

namespace Hopfkin

/-- **Thm 2a, parallel fill.** For a good filling `G` that covers every hole of `t`: if the
partial run gives `(r, lp)` and the rerun `eval (plug G t)` gives `(v, lf)`, then resuming
`plug G r` gives `v` and a log `lr` with `lp ++ lr` trace-equivalent to `lf`. -/
theorem resume_plug (E : EffCtx) (G : Nat → Option Tm) (hG : GoodFill E G) :
    ∀ (n : Nat) {t r : Tm} {lp : List Nat}, HolesOK (Covers G) t → eval E n t = some (r, lp) →
      ∀ (m : Nat) {v : Tm} {lf : List Nat}, eval E m (plug G t) = some (v, lf) →
        ∃ m₁ lr, eval E m₁ (plug G r) = some (v, lr) ∧ TraceEq E.indep (lp ++ lr) lf
  | 0, _, _, _, _, hp, _, _, _, _ => by simp [eval, evalG] at hp
  | n + 1, t, r, lp, ho, hp, m, v, lf, hf => by
    have IH : ∀ {t r : Tm} {lp : List Nat}, HolesOK (Covers G) t → eval E n t = some (r, lp) →
        ∀ (m : Nat) {v : Tm} {lf : List Nat}, eval E m (plug G t) = some (v, lf) →
          ∃ m₁ lr, eval E m₁ (plug G r) = some (v, lr) ∧
            TraceEq E.indep (lp ++ lr) lf :=
      fun {_ _ _} ho hp m {_ _} hf => resume_plug E G hG n ho hp m hf
    have hGc : ∀ w d, G w = some d → Complete d := fun w d h => (hG w d h).1
    have hGcl : ∀ w d, G w = some d → Closed d := fun w d h => (hG w d h).2.1
    have hGb : ∀ w d, G w = some d → ∀ e ∈ footAll E d, e ∈ E.bound w := fun w d h => (hG w d h).2.2.1
    have hq : ∀ w, Covers G w → E.bound w ≠ [] := fun w ⟨d, h⟩ => (hG w d h).2.2.2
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
        simp only [plug, eval, evalG] at hf; split at hf
        · next v' LT hT =>
          cases hf
          obtain ⟨m₁, lr, h1, t1⟩ := IH (t := t0) ho hp0 m hT
          exact ⟨m₁, lr, h1, by simpa using (TraceEq.refl' E.indep [k]).append t1⟩
        · cases hf
      · cases hp
    | ite c a b =>
      cases c
      · simp only [eval, evalG, plug, Bool.false_eq_true, ↓reduceIte] at hp hf
        exact IH ho.2 hp m hf
      · simp only [eval, evalG, plug, ↓reduceIte] at hp hf
        exact IH ho.1 hp m hf
    | rep b k x t0 =>
      simp only [eval, evalG] at hp
      simp only [plug, eval, evalG] at hf
      rw [← plug_copies hGc hGcl] at hf
      exact IH (t := tuple (repCopies b k x t0)) (holesOK_copies ho) hp m hf
    | pair a c =>
      obtain ⟨hoa, hoc⟩ := ho
      simp only [plug, eval, evalG] at hf
      split at hf
      · cases hf
      · next va LA hA =>
        split at hf
        · cases hf
        · next vc LC hC =>
          have hva := eval_done E m (complete_plug hGc hoa) hA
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
                · show eval E (max m₁ m₂ + 1) (.pair (plug G ra) (plug G rc)) = _
                  simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                    eval_le E (Nat.le_max_right _ _) h2, pend_done E hva.1, mayRunAhead_nil,
                    ↓reduceIte]
                · have hind : ∀ e ∈ lc, ∀ g ∈ la', E.indep e g = true := by
                    intro e he g hg
                    have hg' := pend_plug hGc hGb ra g (eval_events_pend E m₁ h1 g hg)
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
                show eval E (max m₁ m + 1) (.pair (plug G ra) (plug G c)) = _
                simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                  eval_le E (Nat.le_max_right _ _) hC, pend_done E hva.1, mayRunAhead_nil,
                  ↓reduceIte]
    | letbox b x t0 s =>
      obtain ⟨ho0, hos⟩ := ho
      simp only [plug, eval, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := eval_done E m (complete_plug hGc ho0) hF0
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
              have hor := eval_holesOK E n ho0 hp0
              split at hp
              · next w hw =>
                rw [unbox_eq_some] at hw; subst hw
                obtain ⟨hR, rfl⟩ := done_eval E m₁ (done_plug (show Done (Tm.box w) from trivial)) h1
                simp only [plug, Tm.box.injEq] at hR
                subst hR
                split at hp
                · next v0 l2 hp2 =>
                  cases hp
                  have hF2' : eval E m (plug G (substG x (bsite b) w 0 s)) =
                      some (v, LF2) := by
                    rw [plug_substG hGc hGcl]; exact hF2
                  obtain ⟨m₂, lr, h2, t2⟩ := IH (holesOK_subst (w := w) hor 0 hos) hp2 m hF2'
                  have e1 : TraceEq E.indep l1 LF1 := by simpa using t1
                  exact ⟨m₂, lr, h2, by simpa only [List.append_assoc] using e1.append t2⟩
                · cases hp
              · split at hp
                · next hi =>
                  split at hp
                  · next he =>
                    exfalso
                    exact hasHoleP_foot E hq _ ((eval_shapeP E hq n ho0 hp0).1 hi) (List.isEmpty_iff.mp he)
                  · cases hp
                    refine ⟨max m₁ m + 1, l1' ++ LF2, ?_, by
                      simpa only [List.append_assoc] using t1.append (TraceEq.refl' E.indep LF2)⟩
                    show eval E (max m₁ m + 1)
                      (.letbox b x (plug G r') (plug G s)) = _
                    simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1, unbox,
                      eval_le E (Nat.le_max_right _ _) hF2]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | opn t0 =>
      simp only [plug, eval, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := eval_done E m (complete_plug hGc (t := t0) ho) hF0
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
                obtain ⟨hR, rfl⟩ := done_eval E m₁ (done_plug (show Done (Tm.box w) from trivial)) h1
                simp only [plug, Tm.box.injEq] at hR
                subst hR
                split at hp
                · next v0 l2 hp2 =>
                  cases hp
                  have how : HolesOK (Covers G) w := eval_holesOK E n (t := t0) (r := .box w) ho hp0
                  obtain ⟨m₂, lr, h2, t2⟩ := IH how hp2 m hFW
                  have e1 : TraceEq E.indep l1 LF1 := by simpa using t1
                  exact ⟨m₂, lr, h2, by simpa only [List.append_assoc] using e1.append t2⟩
                · cases hp
              · split at hp
                · cases hp
                  refine ⟨max m₁ m + 1, l1' ++ LW, ?_, by
                    simpa only [List.append_assoc] using t1.append (TraceEq.refl' E.indep LW)⟩
                  show eval E (max m₁ m + 1) (.opn (plug G r')) = _
                  simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1, unbox,
                    eval_le E (Nat.le_max_right _ _) hFW]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | beta x s a =>
      obtain ⟨hos, hoa⟩ := ho
      simp only [plug, eval, evalG] at hf
      split at hf
      · cases hf
      · next RA LA hRA =>
        have hRAd := eval_done E m (complete_plug hGc hoa) hRA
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
            have hora := eval_holesOK E n hoa hpa
            split at hp
            · next he =>
              split at hp
              · cases hp
              · next vb lb hpb =>
                cases hp
                have hDra : Done ra := (eval_shapeP E hq n hoa hpa).2.2 (List.isEmpty_iff.mp he)
                obtain ⟨hRA', rfl⟩ := done_eval E m₂ (done_plug hDra) h2
                subst hRA'
                have hB' : eval E m (plug G (substG x lsite ra 0 s)) = some (v, LB) := by
                  rw [plug_substG hGc hGcl]; exact hB
                obtain ⟨m₃, lr, h3, t3⟩ := IH (holesOK_subst hora 0 hos) hpb m hB'
                have e2 : TraceEq E.indep la LA := by simpa using t2
                exact ⟨m₃, lr, h3, by simpa only [List.append_assoc] using e2.append t3⟩
            · next he =>
              cases hp
              refine ⟨max m₂ m + 1, la' ++ LB, ?_, by
                simpa only [List.append_assoc] using t2.append (TraceEq.refl' E.indep LB)⟩
              show eval E (max m₂ m + 1) (.beta x (plug G s) (plug G ra)) = _
              simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h2, pend_done E hRAd.1,
                List.isEmpty_nil, ↓reduceIte, eval_le E (Nat.le_max_right _ _) hB]
    | app f a =>
      obtain ⟨hof, hoa⟩ := ho
      simp only [plug, eval, evalG] at hf
      split at hf
      · cases hf
      · next RF LF hRF =>
        have hRFd := eval_done E m (complete_plug hGc hof) hRF
        split at hf
        · cases hf
        · next RA LA hRA =>
          have hRAd := eval_done E m (complete_plug hGc hoa) hRA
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
                have horf := eval_holesOK E n hof hpf
                split at hp
                · cases hp
                · next ra la hpa =>
                  obtain ⟨m₂, la', h2, t2⟩ := IH hoa hpa m hRA
                  have hora := eval_holesOK E n hoa hpa
                  split at hp
                  · next hm =>
                    split at hp
                    · next x s hl =>
                      rw [unlam_eq_some] at hl; subst hl
                      obtain ⟨hR, rfl⟩ :=
                        done_eval E m₁ (done_plug (show Done (Tm.lam x s) from trivial)) h1
                      simp only [plug, Tm.lam.injEq] at hR
                      obtain ⟨hx, hS⟩ := hR
                      subst hx; subst hS
                      split at hp
                      · next he =>
                        split at hp
                        · cases hp
                        · next vb lb hpb =>
                          cases hp
                          have hDra : Done ra :=
                            (eval_shapeP E hq n hoa hpa).2.2 (List.isEmpty_iff.mp he)
                          obtain ⟨hRA', rfl⟩ := done_eval E m₂ (done_plug hDra) h2
                          subst hRA'
                          have hB' : eval E m (plug G (substG x' lsite ra 0 s)) =
                              some (v, LB) := by
                            rw [plug_substG hGc hGcl]; exact hB
                          obtain ⟨m₃, lr, h3, t3⟩ :=
                            IH (holesOK_subst (w := ra) (s := s) hora 0 horf) hpb m hB'
                          refine ⟨m₃, lr, h3, ?_⟩
                          have e1 : TraceEq E.indep lf_ LF := by simpa using t1
                          have e2 : TraceEq E.indep la LA := by simpa using t2
                          simpa only [List.append_assoc] using e1.append (e2.append t3)
                      · next he =>
                        cases hp
                        refine ⟨max (max m₁ m₂) m + 1, la' ++ LB, ?_, ?_⟩
                        · show eval E _ (.app (plug G (.lam x' s)) (plug G ra)) = _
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
                        · show eval E _ (.app (plug G rf) (plug G ra)) = _
                          simp only [eval, evalG,
                            eval_le E (le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ m)) h1,
                            eval_le E (le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ m)) h2,
                            pend_done E hRFd.1, mayRunAhead_nil, ↓reduceIte, unlam,
                            pend_done E hRAd.1, List.isEmpty_nil,
                            eval_le E (Nat.le_max_right _ _) hB]
                        · have hind : ∀ e ∈ la, ∀ g ∈ lf', E.indep e g = true := by
                            intro e he g hg
                            have hg' := pend_plug hGc hGb rf g (eval_events_pend E m₁ h1 g hg)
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
                    · show eval E _ (.app (plug G rf) (plug G a)) = _
                      simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h1,
                        eval_le E (Nat.le_max_right _ _) hRA, pend_done E hRFd.1, mayRunAhead_nil,
                        ↓reduceIte, unlam, pend_done E hRAd.1, List.isEmpty_nil,
                        eval_le E (Nat.le_max_right _ _) hB]
                    · simpa only [List.append_assoc] using
                        t1.append (TraceEq.refl' E.indep (LA ++ LB))
          · split at hf
            · next hi => rw [isIndet_done hRFd.1] at hi; cases hi
            · cases hf

