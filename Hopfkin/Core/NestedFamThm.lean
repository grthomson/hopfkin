-- Thm 2a, per-instance, with nested fillers: resume after a run that itself used a family.
import Hopfkin.Core.NestedFamShape

namespace Hopfkin

/-- **Thm 2a, per-instance, general form.** The partial run may itself use a family `Ψ`
(placeholders at names in `D` are forced when reached, and `Ψ`'s fillers may contain the
effectful hole `k`). The reference is an in-place rerun with a family `J` that agrees with `Ψ`
on `D` (with `k` deferred) and fills `k`'s copies when they are reached; `J`'s fillers may
contain placeholders of further names (nested fillers). If the reference gives `(v, lf)`,
resuming the deferred partial result with `J` gives `v` and a log `lr` with `lp ++ lr`
trace-equivalent to `lf`. `resume_family` is the case `Ψ = ∅`, `J = famOf k F`. -/
theorem resume_family_gen (E : EffCtx) {K : Nat → Bool} {D DJ : Nat → Prop}
    {Ψ J : Nat → Inst → Option Tm} (hne : ∀ w, K w = true → E.bound w ≠ [])
    (hΨ : ∀ w i d, Ψ w i = some d → HoleFam K D d)
    (hΨdef : ∀ w, D w → ∀ i, ∃ d, Ψ w i = some d)
    (hJD : ∀ w, D w → ∀ i, J w i = (Ψ w i).map (deferB K))
    (hJtot : ∀ w, DJ w → ∀ i, ∃ d, J w i = some d)
    (hJ : ∀ w i d, J w i = some d → FamIn DJ d)
    (hJb : ∀ w i d, J w i = some d → ∀ e ∈ footAll E d, e ∈ E.bound w)
    (hsub : ∀ w, D w ∨ K w = true → DJ w) :
    ∀ (n : Nat) {t r : Tm} {lp : List Nat}, HoleFam K D t → evalG E Ψ n t = some (r, lp) →
      ∀ (m : Nat) {v : Tm} {lf : List Nat}, evalG E J m (deferB K t) = some (v, lf) →
        ∃ m₁ lr, evalG E J m₁ (deferB K r) = some (v, lr) ∧ TraceEq E.indep (lp ++ lr) lf
  | 0, _, _, _, _, hp, _, _, _, _ => by simp [evalG] at hp
  | n + 1, t, r, lp, ho, hp, m, v, lf, hf => by
    have IH : ∀ {t r : Tm} {lp : List Nat}, HoleFam K D t → evalG E Ψ n t = some (r, lp) →
        ∀ (m : Nat) {v : Tm} {lf : List Nat}, evalG E J m (deferB K t) = some (v, lf) →
          ∃ m₁ lr, evalG E J m₁ (deferB K r) = some (v, lr) ∧ TraceEq E.indep (lp ++ lr) lf :=
      fun {_ _ _} ho hp m {_ _} hf =>
        resume_family_gen E hne hΨ hΨdef hJD hJtot hJ hJb hsub n ho hp m hf
    have fd : ∀ {t : Tm}, HoleFam K D t → FamIn DJ (deferB K t) :=
      fun h => famIn_mono hsub (famIn_deferB h)
    cases m with
    | zero => simp [evalG] at hf
    | succ m =>
    cases t with
    | const c =>
      simp [evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | box w =>
      simp [evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | lam x w =>
      simp [evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | hole w i =>
      simp [evalG] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨m + 1, lf, hf, by simpa using TraceEq.refl' E.indep lf⟩
    | fam w i =>
      obtain ⟨d, hd⟩ := hΨdef w ho i
      simp only [evalG, hd] at hp
      have hJw : J w i = some (deferB K d) := by rw [hJD w ho i, hd]; rfl
      simp only [deferB, evalG, hJw] at hf
      rw [← deferB_transport] at hf
      exact IH (holeFam_transport i (hΨ w i d hd)) hp m hf
    | var _ => simp [evalG] at hp
    | eff e t0 =>
      simp only [evalG] at hp; split at hp
      · next r0 l0 hp0 =>
        cases hp
        simp only [deferB, evalG] at hf; split at hf
        · next v' LT hT =>
          cases hf
          obtain ⟨m₁, lr, h1, t1⟩ := IH (t := t0) ho hp0 m hT
          exact ⟨m₁, lr, h1, by simpa using (TraceEq.refl' E.indep [e]).append t1⟩
        · cases hf
      · cases hp
    | ite c a b =>
      cases c
      · simp only [evalG, deferB, Bool.false_eq_true, ↓reduceIte] at hp hf
        exact IH ho.2 hp m hf
      · simp only [evalG, deferB, ↓reduceIte] at hp hf
        exact IH ho.1 hp m hf
    | rep b j x t0 =>
      simp only [evalG] at hp
      simp only [deferB, evalG] at hf
      rw [← deferB_copies] at hf
      exact IH (t := tuple (repCopies b j x t0)) (holeFam_copies ho) hp m hf
    | pair a c =>
      obtain ⟨hoa, hoc⟩ := ho
      simp only [deferB, evalG] at hf
      split at hf
      · cases hf
      · next va LA hA =>
        split at hf
        · cases hf
        · next vc LC hC =>
          have hva := evalG_famIn_done E hJtot hJ m (fd hoa) hA
          rw [pend_done E hva.1, mayRunAhead_nil] at hf
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          simp only [evalG] at hp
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
                · show evalG E J (max m₁ m₂ + 1) (.pair (deferB K ra) (deferB K rc)) = _
                  simp only [evalG, evalG_le E (Nat.le_max_left _ _) h1,
                    evalG_le E (Nat.le_max_right _ _) h2, pend_done E hva.1, mayRunAhead_nil,
                    ↓reduceIte]
                · have hind : ∀ e ∈ lc, ∀ g ∈ la', E.indep e g = true := by
                    intro e he g hg
                    have hg' := pend_deferB_le ra g (evalG_events_pend E hJb m₁ h1 g hg)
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
                show evalG E J (max m₁ m + 1) (.pair (deferB K ra) (deferB K c)) = _
                simp only [evalG, evalG_le E (Nat.le_max_left _ _) h1,
                  evalG_le E (Nat.le_max_right _ _) hC, pend_done E hva.1, mayRunAhead_nil,
                  ↓reduceIte]
    | letbox b x t0 s =>
      obtain ⟨ho0, hos⟩ := ho
      simp only [deferB, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := evalG_famIn_done E hJtot hJ m (fd ho0) hF0
        split at hf
        · next W hW =>
          rw [unbox_eq_some] at hW; subst hW
          split at hf
          · next v' LF2 hF2 =>
            cases hf
            simp only [evalG] at hp
            split at hp
            · cases hp
            · next r' l1 hp0 =>
              obtain ⟨m₁, l1', h1, t1⟩ := IH ho0 hp0 m hF0
              have hor := evalG_holeFam E hΨ n ho0 hp0
              split at hp
              · next w hw =>
                rw [unbox_eq_some] at hw; subst hw
                obtain ⟨hR, rfl⟩ :=
                  doneG_eval E J m₁ (done_deferB (show Done (Tm.box w) from trivial)) h1
                simp only [deferB, Tm.box.injEq] at hR
                subst hR
                split at hp
                · next v0 l2 hp2 =>
                  cases hp
                  have hF2' : evalG E J m (deferB K (substG x (bsite b) w 0 s)) =
                      some (v, LF2) := by
                    rw [deferB_substG]; exact hF2
                  obtain ⟨m₂, lr, h2, t2⟩ := IH (holeFam_subst (w := w) hor 0 hos) hp2 m hF2'
                  have e1 : TraceEq E.indep l1 LF1 := by simpa using t1
                  exact ⟨m₂, lr, h2, by simpa only [List.append_assoc] using e1.append t2⟩
                · cases hp
              · split at hp
                · next hi =>
                  split at hp
                  · next he =>
                    exfalso
                    exact hasHoleP_foot E hne _ ((evalG_shape E hne hΨ hΨdef n ho0 hp0).1 hi)
                      (List.isEmpty_iff.mp he)
                  · cases hp
                    refine ⟨max m₁ m + 1, l1' ++ LF2, ?_, by
                      simpa only [List.append_assoc] using t1.append (TraceEq.refl' E.indep LF2)⟩
                    show evalG E J (max m₁ m + 1) (.letbox b x (deferB K r') (deferB K s)) = _
                    simp only [evalG, evalG_le E (Nat.le_max_left _ _) h1, unbox,
                      evalG_le E (Nat.le_max_right _ _) hF2]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | opn t0 =>
      simp only [deferB, evalG] at hf
      split at hf
      · cases hf
      · next R0 LF1 hF0 =>
        have hR0 := evalG_famIn_done E hJtot hJ m (fd (t := t0) ho) hF0
        split at hf
        · next W hW =>
          rw [unbox_eq_some] at hW; subst hW
          split at hf
          · next v' LW hFW =>
            cases hf
            simp only [evalG] at hp
            split at hp
            · cases hp
            · next r' l1 hp0 =>
              obtain ⟨m₁, l1', h1, t1⟩ := IH (t := t0) ho hp0 m hF0
              split at hp
              · next w hw =>
                rw [unbox_eq_some] at hw; subst hw
                obtain ⟨hR, rfl⟩ :=
                  doneG_eval E J m₁ (done_deferB (show Done (Tm.box w) from trivial)) h1
                simp only [deferB, Tm.box.injEq] at hR
                subst hR
                split at hp
                · next v0 l2 hp2 =>
                  cases hp
                  have how : HoleFam K D w := evalG_holeFam E hΨ n (t := t0) (r := .box w) ho hp0
                  obtain ⟨m₂, lr, h2, t2⟩ := IH how hp2 m hFW
                  have e1 : TraceEq E.indep l1 LF1 := by simpa using t1
                  exact ⟨m₂, lr, h2, by simpa only [List.append_assoc] using e1.append t2⟩
                · cases hp
              · split at hp
                · cases hp
                  refine ⟨max m₁ m + 1, l1' ++ LW, ?_, by
                    simpa only [List.append_assoc] using t1.append (TraceEq.refl' E.indep LW)⟩
                  show evalG E J (max m₁ m + 1) (.opn (deferB K r')) = _
                  simp only [evalG, evalG_le E (Nat.le_max_left _ _) h1, unbox,
                    evalG_le E (Nat.le_max_right _ _) hFW]
                · cases hp
          · cases hf
        · split at hf
          · next hi => rw [isIndet_done hR0.1] at hi; cases hi
          · cases hf
    | beta x s a =>
      obtain ⟨hos, hoa⟩ := ho
      simp only [deferB, evalG] at hf
      split at hf
      · cases hf
      · next RA LA hRA =>
        have hRAd := evalG_famIn_done E hJtot hJ m (fd hoa) hRA
        rw [pend_done E hRAd.1] at hf
        simp only [List.isEmpty_nil, ↓reduceIte] at hf
        split at hf
        · cases hf
        · next v' LB hB =>
          cases hf
          simp only [evalG] at hp
          split at hp
          · cases hp
          · next ra la hpa =>
            obtain ⟨m₂, la', h2, t2⟩ := IH hoa hpa m hRA
            have hora := evalG_holeFam E hΨ n hoa hpa
            split at hp
            · next he =>
              split at hp
              · cases hp
              · next vb lb hpb =>
                cases hp
                have hDra : Done ra :=
                  (evalG_shape E hne hΨ hΨdef n hoa hpa).2.2 (List.isEmpty_iff.mp he)
                obtain ⟨hRA', rfl⟩ := doneG_eval E J m₂ (done_deferB hDra) h2
                subst hRA'
                have hB' : evalG E J m (deferB K (substG x lsite ra 0 s)) = some (v, LB) := by
                  rw [deferB_substG]; exact hB
                obtain ⟨m₃, lr, h3, t3⟩ := IH (holeFam_subst hora 0 hos) hpb m hB'
                have e2 : TraceEq E.indep la LA := by simpa using t2
                exact ⟨m₃, lr, h3, by simpa only [List.append_assoc] using e2.append t3⟩
            · next he =>
              cases hp
              refine ⟨max m₂ m + 1, la' ++ LB, ?_, by
                simpa only [List.append_assoc] using t2.append (TraceEq.refl' E.indep LB)⟩
              show evalG E J (max m₂ m + 1) (.beta x (deferB K s) (deferB K ra)) = _
              simp only [evalG, evalG_le E (Nat.le_max_left _ _) h2, pend_done E hRAd.1,
                List.isEmpty_nil, ↓reduceIte, evalG_le E (Nat.le_max_right _ _) hB]
    | app f a =>
      obtain ⟨hof, hoa⟩ := ho
      simp only [deferB, evalG] at hf
      split at hf
      · cases hf
      · next RF LF hRF =>
        have hRFd := evalG_famIn_done E hJtot hJ m (fd hof) hRF
        split at hf
        · cases hf
        · next RA LA hRA =>
          have hRAd := evalG_famIn_done E hJtot hJ m (fd hoa) hRA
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
              simp only [evalG] at hp
              split at hp
              · cases hp
              · next rf lf_ hpf =>
                obtain ⟨m₁, lf', h1, t1⟩ := IH hof hpf m hRF
                have horf := evalG_holeFam E hΨ n hof hpf
                split at hp
                · cases hp
                · next ra la hpa =>
                  obtain ⟨m₂, la', h2, t2⟩ := IH hoa hpa m hRA
                  have hora := evalG_holeFam E hΨ n hoa hpa
                  split at hp
                  · next hm =>
                    split at hp
                    · next x s hl =>
                      rw [unlam_eq_some] at hl; subst hl
                      obtain ⟨hR, rfl⟩ :=
                        doneG_eval E J m₁ (done_deferB (show Done (Tm.lam x s) from trivial)) h1
                      simp only [deferB, Tm.lam.injEq] at hR
                      obtain ⟨hx, hS⟩ := hR
                      subst hx; subst hS
                      split at hp
                      · next he =>
                        split at hp
                        · cases hp
                        · next vb lb hpb =>
                          cases hp
                          have hDra : Done ra :=
                            (evalG_shape E hne hΨ hΨdef n hoa hpa).2.2 (List.isEmpty_iff.mp he)
                          obtain ⟨hRA', rfl⟩ := doneG_eval E J m₂ (done_deferB hDra) h2
                          subst hRA'
                          have hB' : evalG E J m (deferB K (substG x' lsite ra 0 s)) =
                              some (v, LB) := by
                            rw [deferB_substG]; exact hB
                          obtain ⟨m₃, lr, h3, t3⟩ :=
                            IH (holeFam_subst (w := ra) (s := s) hora 0 horf) hpb m hB'
                          refine ⟨m₃, lr, h3, ?_⟩
                          have e1 : TraceEq E.indep lf_ LF := by simpa using t1
                          have e2 : TraceEq E.indep la LA := by simpa using t2
                          simpa only [List.append_assoc] using e1.append (e2.append t3)
                      · next he =>
                        cases hp
                        refine ⟨max (max m₁ m₂) m + 1, la' ++ LB, ?_, ?_⟩
                        · show evalG E J _ (.app (deferB K (.lam x' s)) (deferB K ra)) = _
                          simp only [evalG,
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
                        · show evalG E J _ (.app (deferB K rf) (deferB K ra)) = _
                          simp only [evalG,
                            evalG_le E (le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ m)) h1,
                            evalG_le E (le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ m)) h2,
                            pend_done E hRFd.1, mayRunAhead_nil, ↓reduceIte, unlam,
                            pend_done E hRAd.1, List.isEmpty_nil,
                            evalG_le E (Nat.le_max_right _ _) hB]
                        · have hind : ∀ e ∈ la, ∀ g ∈ lf', E.indep e g = true := by
                            intro e he g hg
                            have hg' := pend_deferB_le rf g (evalG_events_pend E hJb m₁ h1 g hg)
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
                    · show evalG E J _ (.app (deferB K rf) (deferB K a)) = _
                      simp only [evalG, evalG_le E (Nat.le_max_left _ _) h1,
                        evalG_le E (Nat.le_max_right _ _) hRA, pend_done E hRFd.1, mayRunAhead_nil,
                        ↓reduceIte, unlam, pend_done E hRAd.1, List.isEmpty_nil,
                        evalG_le E (Nat.le_max_right _ _) hB]
                    · simpa only [List.append_assoc] using
                        t1.append (TraceEq.refl' E.indep (LA ++ LB))
          · split at hf
            · next hi => rw [isIndet_done hRFd.1] at hi; cases hi
            · cases hf

end Hopfkin
