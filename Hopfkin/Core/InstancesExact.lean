-- Theorem 1 (exactness): without conditionals the static set is invariant as a multiset.
import Hopfkin.Core.InstancesThm

namespace Hopfkin

theorem noIte_copies {b k x : Nat} {t : Tm} (h : NoIte t) : ∀ c ∈ repCopies b k x t, NoIte c :=
  copies_all (fun p h => noIte_tagC [p] h) (fun _ _ i h => noIte_subst (w := .const i) trivial 0 h) h

/-- **Theorem 1 (exactness).** For a closed, conditional-free program with known callees, the
static set of the result equals that of the source, as a multiset. -/
theorem instance_exact (E : EffCtx) (u : Nat) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    Closed t → Known t → NoIte t → eval E n t = some (r, l) →
      NoIte r ∧ List.Perm (staticInst u r) (staticInst u t)
  | 0, _, _, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, hc, hk, hn, h => by
    cases t with
    | pair a c =>
      rw [closed_pair] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have iha := instance_exact E u n hc.1 hk.1 hn.1 ha
          split at h
          · cases h
            have ihb := instance_exact E u n hc.2 hk.2 hn.2 hb
            exact ⟨⟨iha.1, ihb.1⟩, iha.2.append ihb.2⟩
          · cases h; exact ⟨⟨iha.1, hn.2⟩, iha.2.append (List.Perm.refl _)⟩
    | letbox b x t s =>
      rw [closed_letbox] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := instance_exact E u n hc.1 hk.1 hn.1 ht
        have ck := eval_ck E n hc.1 hk.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have hwc : Closed w := closed_box.mp ck.1
            have ihs := instance_exact E u n (closed_subst hwc hc.2 0)
              (known_subst (w := w) ck.2 0 hk.2) (noIte_subst (w := w) iht.1 0 hn.2) hs
            refine ⟨ihs.1, ihs.2.trans ((staticInst_subst hwc u s 0).trans ?_)⟩
            simp only [staticInst]
            exact ((List.Perm.refl _).append (cross_perm_left iht.2 _)).trans
              List.perm_append_comm
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h
                have hoc : Closed (.opn r') := ck.1
                have ihs := instance_exact E u n (closed_subst hoc hc.2 0)
                  (known_subst (w := .opn r') ck.2 0 hk.2)
                  (noIte_subst (w := .opn r') iht.1 0 hn.2) hs
                refine ⟨ihs.1, ihs.2.trans ((staticInst_subst hoc u s 0).trans ?_)⟩
                simp only [staticInst]
                exact ((List.Perm.refl _).append (cross_perm_left iht.2 _)).trans
                  List.perm_append_comm
              · cases h
            · cases h
              exact ⟨⟨iht.1, hn.2⟩, (cross_perm_left iht.2 _).append (List.Perm.refl _)⟩
          · cases h
    | beta x s a =>
      rw [closed_beta] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := instance_exact E u n hc.2 hk.2 hn.2 ha
        have ck := eval_ck E n hc.2 hk.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hs =>
            cases h
            have ihs := instance_exact E u n (closed_subst ck.1 hc.1 0) (known_subst ck.2 0 hk.1)
              (noIte_subst iha.1 0 hn.1) hs
            refine ⟨ihs.1, ihs.2.trans ((staticInst_subst ck.1 u s 0).trans ?_)⟩
            simp only [staticInst]
            exact ((List.Perm.refl _).append (cross_perm_left iha.2 _)).trans
              List.perm_append_comm
        · cases h
          exact ⟨⟨hn.1, iha.1⟩, (cross_perm_left iha.2 _).append (List.Perm.refl _)⟩
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := instance_exact E u n (t := t) hc hk hn ht
        have ck := eval_ck E n (t := t) hc hk ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have ihs := instance_exact E u n (t := w) ck.1 ck.2 iht.1 hs
            exact ⟨ihs.1, ihs.2.trans (by simpa [staticInst] using iht.2)⟩
          · cases h
        · split at h
          · cases h; exact ⟨iht.1, by simpa [staticInst] using iht.2⟩
          · cases h
    | app f a => exact hk.elim
    | ite c t s => exact absurd hn id
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht =>
        cases h; simpa [staticInst] using instance_exact E u n (t := t) hc hk hn ht
      · cases h
    | rep b k x t =>
      have ih := instance_exact E u n (closed_tuple (closed_copies hc))
        (tuple_all (fun _ _ => Iff.rfl) trivial
          (copies_all (fun p h => known_tag h) (fun x b i h => known_subst (w := .const i)
            trivial 0 h) hk))
        (tuple_all (fun _ _ => Iff.rfl) trivial (noIte_copies hn)) h
      exact ⟨ih.1, ih.2.trans (staticInst_copies u b k x t)⟩
    | _ => simp [eval, evalG] at h <;> (try rw [← h.1]) <;> exact ⟨hn, List.Perm.refl _⟩

/-! ### First-order results: static set = syntactic instances -/

/-- completed first-order data: no suspended, functional or residual code -/
def Flat : Tm → Prop
  | .const _  => True
  | .pair a b => Flat a ∧ Flat b
  | .hole _ _ => True
  | .fam _ _  => True
  | _         => False

theorem staticInst_flat {r : Tm} (h : Flat r) (u : Nat) : staticInst u r = instances u r := by
  induction r <;> simp_all [Flat, staticInst, instances]

/-- **Theorem 1, original form.** For a first-order result, every runtime instance is in the
static set of the source; without conditionals they agree as multisets. -/
theorem instance_sound_flat (E : EffCtx) (u n : Nat) {t r : Tm} {l : List Nat}
    (hc : Closed t) (hk : Known t) (h : eval E n t = some (r, l)) (hf : Flat r) :
    ∀ i ∈ instances u r, i ∈ staticInst u t := by
  rw [← staticInst_flat hf]; exact instance_sound E u n hc hk h

theorem instance_exact_flat (E : EffCtx) (u n : Nat) {t r : Tm} {l : List Nat}
    (hc : Closed t) (hk : Known t) (hn : NoIte t) (h : eval E n t = some (r, l)) (hf : Flat r) :
    List.Perm (instances u r) (staticInst u t) := by
  rw [← staticInst_flat hf]; exact (instance_exact E u n hc hk hn h).2

end Hopfkin
