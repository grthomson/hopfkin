-- Theorem 1: the static instance set is invariant under evaluation (exact without
-- conditionals, contained with them), for closed programs with known callees.
import Hopfkin.Core.SubstLemmas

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
theorem closed_opn {t : Tm} : Closed (.opn t) ↔ Closed t := Iff.rfl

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

theorem closed_beta {x : Nat} {s a : Tm} :
    Closed (.beta x s a) ↔ (∀ y, y ≠ x → occ y s = 0) ∧ Closed a := by
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y => ?_⟩
    · have := h y; simp only [occ, hy, ↓reduceIte] at this; omega
    · have := h y; simp only [occ] at this; omega
  · rintro ⟨hs, ha⟩ y
    by_cases hy : y = x
    · subst hy; simp [occ, ha _]
    · simp [occ, hy, ha y, hs y hy]

theorem closed_rep {b k x : Nat} {t : Tm} :
    Closed (.rep b k x t) ↔ ∀ y, y ≠ x → occ y t = 0 := by
  constructor
  · intro h y hy; have := h y; simpa [occ, hy] using this
  · intro h y; by_cases hy : y = x <;> simp [occ, hy, h]

theorem closed_subst {x : Nat} {st : Nat → List Site} {w s : Tm} (hw : Closed w)
    (hs : ∀ y, y ≠ x → occ y s = 0) (k : Nat) : Closed (substG x st w k s) := by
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

theorem tuple_all {P : Tm → Prop} (hp : ∀ a b, P (.pair a b) ↔ P a ∧ P b) (h0 : P (.const 0)) :
    ∀ {ts : List Tm}, (∀ t ∈ ts, P t) → P (tuple ts)
  | [], _ => h0
  | t :: ts, h => (hp _ _).mpr ⟨h t (by simp), tuple_all hp h0 fun s hs => h s (by simp [hs])⟩

theorem copies_all {P : Tm → Prop} (hp : ∀ {t} (p : Site), P t → P (tag p t))
    (hs : ∀ {t} (x b i : Nat), P t → P (subst x b (.const i) 0 t)) {b k x : Nat} {t : Tm}
    (h : P t) : ∀ c ∈ repCopies b k x t, P c := by
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact hp _ (hs x b i h)

/-- each `rep` copy has the body's static set, tagged with its iteration site -/
theorem staticInst_copy (u b x i : Nat) (t : Tm) :
    List.Perm (staticInst u (tag (b, i) (subst x b (.const i) 0 t)))
      ((staticInst u t).map (·.add (b, i))) := by
  rw [staticInst_tag]
  have := staticInst_subst (x := x) (st := bsite b) (w := .const i) (fun _ => rfl) u t 0
  simp only [staticInst, cross_nil_left, List.append_nil] at this
  exact this.map _

theorem staticInst_copies (u b k x : Nat) (t : Tm) :
    List.Perm (staticInst u (tuple (repCopies b k x t))) (staticInst u (.rep b k x t)) := by
  rw [staticInst_tuple]
  simp only [staticInst, cross_iters, repCopies, List.flatMap_map]
  exact flatMap_perm _ fun i _ => staticInst_copy u b x i t

/-- evaluation preserves closedness and known callees -/
theorem eval_ck (E : EffCtx) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    Closed t → Known t → eval E n t = some (r, l) → Closed r ∧ Known r
  | 0, _, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, hc, hk, h => by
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
          have iha := eval_ck E n hc.1 hk.1 ha
          split at h
          · cases h
            have ihb := eval_ck E n hc.2 hk.2 hb
            exact ⟨closed_pair.mpr ⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
          · cases h; exact ⟨closed_pair.mpr ⟨iha.1, hc.2⟩, iha.2, hk.2⟩
    | letbox b x t s =>
      rw [closed_letbox] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_ck E n hc.1 hk.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            exact eval_ck E n (closed_subst (closed_box.mp iht.1) hc.2 0)
              (known_subst (w := w) iht.2 0 hk.2) hs
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h
                exact eval_ck E n (closed_subst (closed_opn.mpr iht.1) hc.2 0)
                  (known_subst (w := .opn r') iht.2 0 hk.2) hs
              · cases h
            · cases h; exact ⟨closed_letbox.mpr ⟨iht.1, hc.2⟩, iht.2, hk.2⟩
          · cases h
    | beta x s a =>
      rw [closed_beta] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_ck E n hc.2 hk.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hs =>
            cases h; exact eval_ck E n (closed_subst iha.1 hc.1 0) (known_subst iha.2 0 hk.1) hs
        · cases h; exact ⟨closed_beta.mpr ⟨hc.1, iha.1⟩, hk.1, iha.2⟩
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_ck E n (t := t) hc hk ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_ck E n (t := w) iht.1 iht.2 hs
          · cases h
        · split at h
          · cases h; exact iht
          · cases h
    | app f a => exact hk.elim
    | ite c t s =>
      cases c <;> exact eval_ck E n (by simp_all [closed_ite]) (by simp_all [Known]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht => cases h; exact eval_ck E n (t := t) hc hk ht
      · cases h
    | rep b k x t =>
      exact eval_ck E n (closed_tuple (closed_copies hc))
        (tuple_all (fun _ _ => Iff.rfl) trivial
          (copies_all (fun p h => known_tag h) (fun x b i h => known_subst (w := .const i) trivial 0 h) hk)) h
    | _ => simp [eval, evalG] at h <;> (try rw [← h.1]) <;> exact ⟨hc, hk⟩

/-! ### Theorem 1 -/

/-- **Theorem 1 (soundness).** For a closed program with known callees, evaluation never
creates instances outside the static set: the static set of the result (values, suspended
and residual code) is contained in that of the source. -/
theorem instance_sound (E : EffCtx) (u : Nat) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    Closed t → Known t → eval E n t = some (r, l) → ∀ i ∈ staticInst u r, i ∈ staticInst u t
  | 0, _, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, hc, hk, h => by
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
          have iha := instance_sound E u n hc.1 hk.1 ha
          split at h
          · cases h; intro i hi
            simp only [staticInst, List.mem_append] at hi ⊢
            exact hi.imp (iha i) (instance_sound E u n hc.2 hk.2 hb i)
          · cases h; intro i hi
            simp only [staticInst, List.mem_append] at hi ⊢
            exact hi.imp (iha i) id
    | letbox b x t s =>
      rw [closed_letbox] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := instance_sound E u n hc.1 hk.1 ht
        have ck := eval_ck E n hc.1 hk.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h; intro i hi
            have hwc : Closed w := closed_box.mp ck.1
            have hm := (staticInst_subst hwc u s 0).mem_iff.mp
              (instance_sound E u n (closed_subst hwc hc.2 0) (known_subst (w := w) ck.2 0 hk.2) hs i hi)
            simp only [staticInst, List.mem_append] at hm ⊢
            rcases hm with hm | hm
            · exact Or.inr hm
            · exact Or.inl (cross_subset (fun p hp => iht p (by simpa [staticInst] using hp)) _ i hm)
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h; intro i hi
                have hoc : Closed (.opn r') := ck.1
                have hm := (staticInst_subst hoc u s 0).mem_iff.mp
                  (instance_sound E u n (closed_subst hoc hc.2 0)
                    (known_subst (w := .opn r') ck.2 0 hk.2) hs i hi)
                simp only [staticInst, List.mem_append] at hm ⊢
                rcases hm with hm | hm
                · exact Or.inr hm
                · exact Or.inl (cross_subset iht _ i hm)
              · cases h
            · cases h; intro i hi
              simp only [staticInst, List.mem_append] at hi ⊢
              exact hi.imp (cross_subset iht _ i) id
          · cases h
    | beta x s a =>
      rw [closed_beta] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := instance_sound E u n hc.2 hk.2 ha
        have ck := eval_ck E n hc.2 hk.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hs =>
            cases h; intro i hi
            have hm := (staticInst_subst ck.1 u s 0).mem_iff.mp
              (instance_sound E u n (closed_subst ck.1 hc.1 0) (known_subst ck.2 0 hk.1) hs i hi)
            simp only [staticInst, List.mem_append] at hm ⊢
            rcases hm with hm | hm
            · exact Or.inr hm
            · exact Or.inl (cross_subset iha _ i hm)
        · cases h; intro i hi
          simp only [staticInst, List.mem_append] at hi ⊢
          exact hi.imp (cross_subset iha _ i) id
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := instance_sound E u n (t := t) hc hk ht
        have ck := eval_ck E n (t := t) hc hk ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h; intro i hi
            exact iht i (by simpa [staticInst] using instance_sound E u n (t := w) ck.1 ck.2 hs i hi)
          · cases h
        · split at h
          · cases h; simpa [staticInst] using iht
          · cases h
    | app f a => exact hk.elim
    | ite c t s =>
      intro i hi
      simp only [staticInst, List.mem_append]
      cases c
      · exact Or.inr (instance_sound E u n (closed_ite.mp hc).2 hk.2 h i hi)
      · exact Or.inl (instance_sound E u n (closed_ite.mp hc).1 hk.1 h i hi)
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht => cases h; simpa [staticInst] using instance_sound E u n (t := t) hc hk ht
      · cases h
    | rep b k x t =>
      intro i hi
      exact (staticInst_copies u b k x t).mem_iff.mp
        (instance_sound E u n (closed_tuple (closed_copies hc))
          (tuple_all (fun _ _ => Iff.rfl) trivial
            (copies_all (fun p h => known_tag h) (fun x b i h => known_subst (w := .const i) trivial 0 h) hk))
          h i hi)
    | _ => simp [eval, evalG] at h <;> (try rw [← h.1]) <;> exact fun i hi => hi

end Hopfkin
