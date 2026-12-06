-- Theorem 1: the static instance set is invariant under evaluation (exact without
-- conditionals, contained with them). Metatheory about `eval` and `staticInst`.
import Hopfkin.Core.InstancesLemmas

namespace Hopfkin

/-! ### Closedness -/

theorem closed_pair {a b : Tm} : Closed (.pair a b) ↔ Closed a ∧ Closed b := by
  simp only [Closed, occ, Nat.add_eq_zero_iff]
  exact ⟨fun h => ⟨fun y => (h y).1, fun y => (h y).2⟩, fun h y => ⟨h.1 y, h.2 y⟩⟩

theorem closed_ite {c : Bool} {a b : Tm} : Closed (.ite c a b) ↔ Closed a ∧ Closed b := by
  simp only [Closed, occ, Nat.add_eq_zero_iff]
  exact ⟨fun h => ⟨fun y => (h y).1, fun y => (h y).2⟩, fun h y => ⟨h.1 y, h.2 y⟩⟩

theorem closed_box {t : Tm} : Closed (.box t) ↔ Closed t := Iff.rfl
theorem closed_eff {k : Nat} {t : Tm} : Closed (.eff k t) ↔ Closed t := Iff.rfl

theorem closed_letbox {b x : Nat} {t s : Tm} :
    Closed (.letbox b x t s) ↔ Closed t ∧ ∀ y, y ≠ x → occ y s = 0 := by
  constructor
  · intro h
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · have := h y; simp only [occ] at this; omega
    · have := h y; simp only [occ, hy, ↓reduceIte] at this; omega
  · rintro ⟨ht, hs⟩ y
    by_cases hy : y = x
    · subst hy; simp [occ, ht _]
    · simp [occ, hy, ht y, hs y hy]

theorem closed_rep {b k x : Nat} {t : Tm} :
    Closed (.rep b k x t) ↔ ∀ y, y ≠ x → occ y t = 0 := by
  constructor
  · intro h y hy; have := h y; simpa [occ, hy] using this
  · intro h y; by_cases hy : y = x <;> simp [occ, hy, h]

theorem closed_subst {x b : Nat} {w s : Tm} (hw : Closed w) (hs : ∀ y, y ≠ x → occ y s = 0)
    (k : Nat) : Closed (subst x b w k s) := by
  intro y
  by_cases hy : y = x
  · subst hy; exact occ_subst_self hw s k
  · rw [occ_subst hw s y (Ne.symm hy) k]; exact hs y hy

theorem closed_tuple : ∀ {ts : List Tm}, (∀ t ∈ ts, Closed t) → Closed (tuple ts)
  | [], _ => fun _ => rfl
  | t :: ts, h => closed_pair.mpr ⟨h t (by simp), closed_tuple fun s hs => h s (by simp [hs])⟩

theorem closed_copies {b k x : Nat} {t : Tm} (h : Closed (.rep b k x t)) :
    ∀ c ∈ repCopies b k x t, Closed c := by
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  intro y
  rw [occ_tag]
  exact closed_subst (fun _ => rfl) (closed_rep.mp h) 0 y

theorem noIte_tuple : ∀ {ts : List Tm}, (∀ t ∈ ts, NoIte t) → NoIte (tuple ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), noIte_tuple fun s hs => h s (by simp [hs])⟩

theorem noIte_copies {b k x : Nat} {t : Tm} (h : NoIte t) : ∀ c ∈ repCopies b k x t, NoIte c := by
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  have hs := noIte_subst (x := x) (b := b) (w := .const i) trivial 0 h
  clear h; generalize subst x b (.const i) 0 t = s at hs
  induction s <;> simp_all [NoIte, tag]

/-- each `rep` copy has the body's static set, tagged with its iteration site -/
theorem staticInst_copy (u b x i : Nat) (t : Tm) :
    List.Perm (staticInst u (tag (b, i) (subst x b (.const i) 0 t)))
      ((staticInst u t).map (·.add (b, i))) := by
  rw [staticInst_tag]
  have := staticInst_subst (x := x) (b := b) (w := .const i) (fun _ => rfl) u t 0
  simp only [staticInst, cross_nil_left, List.append_nil] at this
  exact this.map _

theorem staticInst_copies (u b k x : Nat) (t : Tm) :
    List.Perm (staticInst u (tuple (repCopies b k x t))) (staticInst u (.rep b k x t)) := by
  rw [staticInst_tuple]
  simp only [staticInst, cross_iters, repCopies, List.flatMap_map]
  exact flatMap_perm _ fun i _ => staticInst_copy u b x i t

theorem eval_closed (E : EffCtx) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    Closed t → eval E n t = some (r, l) → Closed r
  | 0, _, _, _, _, h => by simp [eval] at h
  | n + 1, t, r, l, hc, h => by
    cases t with
    | pair a c =>
      rw [closed_pair] at hc
      simp only [eval] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have hra := eval_closed E n hc.1 ha
          split at h
          · cases h; exact closed_pair.mpr ⟨hra, eval_closed E n hc.2 hb⟩
          · cases h; exact closed_pair.mpr ⟨hra, hc.2⟩
    | letbox b x t s =>
      rw [closed_letbox] at hc
      simp only [eval] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have hr' := eval_closed E n hc.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h; exact eval_closed E n (closed_subst (closed_box.mp hr') hc.2 0) hs
          · cases h
        · split at h
          · cases h; exact closed_letbox.mpr ⟨hr', hc.2⟩
          · cases h
    | ite c t s => cases c <;> exact eval_closed E n (by simp_all [closed_ite]) h
    | eff e t =>
      simp only [eval] at h; split at h
      · next v l' ht => cases h; exact eval_closed E n (t := t) hc ht
      · cases h
    | rep b k x t => exact eval_closed E n (closed_tuple (closed_copies hc)) h
    | _ => simp [eval] at h <;> (try rw [← h.1]) <;> exact hc

/-! ### Theorem 1 -/

/-- **Theorem 1 (soundness).** Evaluation never creates instances outside the static set:
the static set of the result (values, suspended and residual code) is contained in the
static set of the source. -/
theorem instance_sound (E : EffCtx) (u : Nat) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    Closed t → eval E n t = some (r, l) → ∀ i ∈ staticInst u r, i ∈ staticInst u t
  | 0, _, _, _, _, h => by simp [eval] at h
  | n + 1, t, r, l, hc, h => by
    cases t with
    | pair a c =>
      rw [closed_pair] at hc
      simp only [eval] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have iha := instance_sound E u n hc.1 ha
          split at h
          · cases h; intro i hi
            simp only [staticInst, List.mem_append] at hi ⊢
            exact hi.imp (iha i) (instance_sound E u n hc.2 hb i)
          · cases h; intro i hi
            simp only [staticInst, List.mem_append] at hi ⊢
            exact hi.imp (iha i) id
    | letbox b x t s =>
      rw [closed_letbox] at hc
      simp only [eval] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := instance_sound E u n hc.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h; intro i hi
            have hwc : Closed w := closed_box.mp (eval_closed E n hc.1 ht)
            have hm := (staticInst_subst hwc u s 0).mem_iff.mp
              (instance_sound E u n (closed_subst hwc hc.2 0) hs i hi)
            simp only [staticInst, List.mem_append] at hm ⊢
            rcases hm with hm | hm
            · exact Or.inr hm
            · exact Or.inl (cross_subset (fun p hp => iht p (by simpa [staticInst] using hp)) _ i hm)
          · cases h
        · split at h
          · cases h; intro i hi
            simp only [staticInst, List.mem_append] at hi ⊢
            exact hi.imp (cross_subset iht _ i) id
          · cases h
    | ite c t s =>
      intro i hi
      simp only [staticInst, List.mem_append]
      cases c
      · exact Or.inr (instance_sound E u n (closed_ite.mp hc).2 h i hi)
      · exact Or.inl (instance_sound E u n (closed_ite.mp hc).1 h i hi)
    | eff e t =>
      simp only [eval] at h; split at h
      · next v l' ht => cases h; simpa [staticInst] using instance_sound E u n (t := t) hc ht
      · cases h
    | rep b k x t =>
      intro i hi
      exact (staticInst_copies u b k x t).mem_iff.mp
        (instance_sound E u n (closed_tuple (closed_copies hc)) h i hi)
    | _ => simp [eval] at h <;> (try rw [← h.1]) <;> exact fun i hi => hi

/-- **Theorem 1 (exactness).** Without conditionals the static set is invariant under
evaluation, as a multiset. -/
theorem instance_exact (E : EffCtx) (u : Nat) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    Closed t → NoIte t → eval E n t = some (r, l) →
      NoIte r ∧ List.Perm (staticInst u r) (staticInst u t)
  | 0, _, _, _, _, _, h => by simp [eval] at h
  | n + 1, t, r, l, hc, hn, h => by
    cases t with
    | pair a c =>
      rw [closed_pair] at hc
      simp only [eval] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have iha := instance_exact E u n hc.1 hn.1 ha
          split at h
          · cases h
            have ihb := instance_exact E u n hc.2 hn.2 hb
            exact ⟨⟨iha.1, ihb.1⟩, iha.2.append ihb.2⟩
          · cases h; exact ⟨⟨iha.1, hn.2⟩, iha.2.append (List.Perm.refl _)⟩
    | letbox b x t s =>
      rw [closed_letbox] at hc
      simp only [eval] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := instance_exact E u n hc.1 hn.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have hwc : Closed w := closed_box.mp (eval_closed E n hc.1 ht)
            have ihs := instance_exact E u n (closed_subst hwc hc.2 0)
              (noIte_subst (x := x) (b := b) (w := w) iht.1 0 hn.2) hs
            refine ⟨ihs.1, ihs.2.trans ((staticInst_subst hwc u s 0).trans ?_)⟩
            simp only [staticInst]
            exact ((List.Perm.refl _).append (cross_perm_left iht.2 _)).trans
              List.perm_append_comm
          · cases h
        · split at h
          · cases h
            exact ⟨⟨iht.1, hn.2⟩, (cross_perm_left iht.2 _).append (List.Perm.refl _)⟩
          · cases h
    | ite c t s => exact absurd hn id
    | eff e t =>
      simp only [eval] at h; split at h
      · next v l' ht => cases h; simpa [staticInst] using instance_exact E u n (t := t) hc hn ht
      · cases h
    | rep b k x t =>
      have ih := instance_exact E u n (closed_tuple (closed_copies hc))
        (noIte_tuple (noIte_copies hn)) h
      exact ⟨ih.1, ih.2.trans (staticInst_copies u b k x t)⟩
    | _ => simp [eval] at h <;> (try rw [← h.1]) <;> exact ⟨hn, List.Perm.refl _⟩

/-! ### First-order results: static set = syntactic instances -/

/-- completed first-order data: no suspended or residual code -/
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
    (hc : Closed t) (h : eval E n t = some (r, l)) (hf : Flat r) :
    ∀ i ∈ instances u r, i ∈ staticInst u t := by
  rw [← staticInst_flat hf]; exact instance_sound E u n hc h

theorem instance_exact_flat (E : EffCtx) (u n : Nat) {t r : Tm} {l : List Nat}
    (hc : Closed t) (hn : NoIte t) (h : eval E n t = some (r, l)) (hf : Flat r) :
    List.Perm (instances u r) (staticInst u t) := by
  rw [← staticInst_flat hf]; exact (instance_exact E u n hc hn h).2

end Hopfkin
