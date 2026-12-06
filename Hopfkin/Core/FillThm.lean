-- Metatheory of filling: Thm 4(b) (per-instance fresh = resume) and Thm 2, copyable case
-- (Hazel's commutation theorem in the graded calculus).
import Hopfkin.Core.InstancesThm
import Hopfkin.Core.Fill

namespace Hopfkin

/-! ### Fuel monotonicity and values -/

theorem eval_succ : ∀ (n : Nat) {t : Tm} {r : Tm × List Nat},
    eval n t = some r → eval (n + 1) t = some r
  | 0, _, _, h => by simp [eval] at h
  | n + 1, t, r, h => by
    cases t with
    | pair a b =>
      simp only [eval] at h; split at h
      · next va la vb lb ha hb => simpa [eval, eval_succ n ha, eval_succ n hb] using h
      · cases h
    | box t =>
      simp only [eval] at h; split at h
      · next v l ht => simpa [eval, eval_succ n ht] using h
      · cases h
    | letbox b x t s =>
      simp only [eval] at h; split at h
      · next w l₁ ht =>
        split at h
        · next r' l₂ hs => simpa [eval, eval_succ n ht, eval_succ n hs] using h
        · cases h
      · cases h
    | ite c t s => exact eval_succ n h
    | eff k t =>
      simp only [eval] at h; split at h
      · next v l ht => simpa [eval, eval_succ n ht] using h
      · cases h
    | rep b k t =>
      simp only [eval] at h ⊢; split at h
      · next hk => simpa [hk] using h
      · next hk =>
        simp only [hk, ↓reduceIte]
        split at h
        · next v l ht => simpa [eval_succ n ht] using h
        · cases h
    | _ => simpa [eval] using h

theorem eval_le {m m' : Nat} (hm : m ≤ m') {t : Tm} {r : Tm × List Nat}
    (h : eval m t = some r) : eval m' t = some r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact h
  | succ k ih => exact eval_succ _ (ih (Nat.le_add_right _ _))

theorem eval_val {w : Tm} (h : IsVal w) : ∃ m, eval m w = some (w, []) := by
  induction w with
  | const k => exact ⟨1, rfl⟩
  | hole _ _ => exact ⟨1, rfl⟩
  | fam _ _ => exact ⟨1, rfl⟩
  | pair a b iha ihb =>
    obtain ⟨m1, h1⟩ := iha h.1
    obtain ⟨m2, h2⟩ := ihb h.2
    exact ⟨max m1 m2 + 1, by
      simp [eval, eval_le (Nat.le_max_left _ _) h1, eval_le (Nat.le_max_right _ _) h2]⟩
  | box t ih =>
    obtain ⟨m, hm⟩ := ih h
    exact ⟨m + 1, by simp [eval, hm]⟩
  | _ => simp [IsVal] at h

theorem subst_val {v : Tm} (hv : IsVal v) (x b : Nat) (w : Tm) (k : Nat) :
    subst x b w k v = v := by
  induction v generalizing k <;> simp_all [IsVal, subst]

/-! ### Thm 4(b): per-instance fill, fresh = resume -/

/-- no lazy placeholder of hole `u` occurs -/
def NoFam (u : Nat) : Tm → Prop
  | .fam w _        => w ≠ u
  | .pair a b       => NoFam u a ∧ NoFam u b
  | .box t          => NoFam u t
  | .letbox _ _ t s => NoFam u t ∧ NoFam u s
  | .ite _ t s      => NoFam u t ∧ NoFam u s
  | .eff _ t        => NoFam u t
  | .rep _ _ t      => NoFam u t
  | _               => True

theorem defer_tag (u : Nat) (p : Site) (w : Tm) : defer u (tag p w) = tag p (defer u w) := by
  induction w with
  | hole w i => by_cases h : w = u <;> simp [defer, tag, h]
  | _ => simp_all [defer, tag]

theorem occ_defer (u x : Nat) (s : Tm) : occ x (defer u s) = occ x s := by
  induction s with
  | hole w i => by_cases h : w = u <;> simp [defer, occ, h]
  | _ => simp_all [defer, occ]

theorem defer_subst (u x b : Nat) (w : Tm) :
    ∀ (s : Tm) (k : Nat), defer u (subst x b w k s) = subst x b (defer u w) k (defer u s) := by
  intro s
  induction s with
  | var y => intro k; by_cases h : x = y <;> simp [subst, defer, h, defer_tag]
  | hole w' i => intro k; by_cases h : w' = u <;> simp [subst, defer, h]
  | letbox c y t s iht ihs =>
    intro k
    by_cases h : x = y
    · subst h; simp [subst, defer, iht]
    · simp [subst, defer, h, iht, ihs, occ_defer]
  | _ => simp_all [subst, defer, occ_defer]

theorem defer_tuple (u : Nat) : ∀ vs : List Tm, defer u (tuple vs) = tuple (vs.map (defer u))
  | [] => rfl
  | v :: vs => by simp [tuple, defer, defer_tuple u vs]

/-- deferring a hole commutes with evaluation (the placeholder is copied like the hole) -/
theorem eval_defer (u : Nat) :
    ∀ (n : Nat) (t : Tm), eval n (defer u t) = (eval n t).map (fun r => (defer u r.1, r.2))
  | 0, _ => by simp [eval]
  | n + 1, t => by
    cases t with
    | pair a b =>
      simp only [defer, eval, eval_defer u n]
      rcases eval n a with _ | ⟨va, la⟩ <;> rcases eval n b with _ | ⟨vb, lb⟩ <;> simp [defer]
    | box t =>
      simp only [defer, eval, eval_defer u n]
      rcases eval n t with _ | ⟨v, l⟩ <;> simp [defer]
    | eff k t =>
      simp only [defer, eval, eval_defer u n]
      rcases eval n t with _ | ⟨v, l⟩ <;> simp
    | ite c t s => cases c <;> simp [defer, eval, eval_defer u n]
    | letbox b x t s =>
      simp only [defer, eval, eval_defer u n]
      rcases eval n t with _ | ⟨w, l₁⟩
      · rfl
      · cases w with
        | box w =>
          simp only [Option.map_some, defer, ← defer_subst, eval_defer u n]
          rcases eval n (subst x b w 0 s) with _ | ⟨r, l₂⟩ <;> rfl
        | hole w' i => by_cases h : w' = u <;> simp [defer, h]
        | _ => rfl
    | hole w i => by_cases h : w = u <;> simp [defer, eval, h]
    | rep b k t =>
      by_cases hk : k = 0
      · simp [defer, eval, hk]
      · simp only [defer, eval, hk, ↓reduceIte, eval_defer u n]
        rcases eval n t with _ | ⟨v, l⟩
        · rfl
        · simp [defer_tuple, Function.comp_def, defer_tag]
    | _ => simp [defer, eval]

theorem noFam_tag {u : Nat} {w : Tm} (h : NoFam u w) (p : Site) : NoFam u (tag p w) := by
  induction w <;> simp_all [NoFam, tag]

theorem noFam_subst {u x b : Nat} {w : Tm} (hw : NoFam u w) :
    ∀ {s : Tm} (k : Nat), NoFam u s → NoFam u (subst x b w k s) := by
  intro s
  induction s with
  | var y => intro k _; simp only [subst]; split
             · exact noFam_tag hw _
             · trivial
  | letbox c y t s iht ihs =>
    intro k h
    simp only [subst, NoFam]
    refine ⟨iht k h.1, ?_⟩
    split
    · exact h.2
    · exact ihs _ h.2
  | _ => simp_all [subst, NoFam]

theorem noFam_tuple {u : Nat} : ∀ {vs : List Tm}, (∀ v ∈ vs, NoFam u v) → NoFam u (tuple vs)
  | [], _ => trivial
  | v :: vs, h => ⟨h v (by simp), noFam_tuple fun w hw => h w (by simp [hw])⟩

theorem eval_noFam {u : Nat} : ∀ (n : Nat) {t v : Tm} {l : List Nat},
    NoFam u t → eval n t = some (v, l) → NoFam u v
  | 0, _, _, _, _, h => by simp [eval] at h
  | n + 1, t, v, l, hf, h => by
    cases t with
    | pair a b =>
      simp only [eval] at h; split at h
      · next va la vb lb ha hb =>
        cases h; exact ⟨eval_noFam n hf.1 ha, eval_noFam n hf.2 hb⟩
      · cases h
    | box t =>
      simp only [eval] at h; split at h
      · next v' l' ht =>
        cases h; show NoFam u v'; exact eval_noFam n (t := t) (v := v') hf ht
      · cases h
    | letbox b x t s =>
      simp only [eval] at h; split at h
      · next w l₁ ht =>
        split at h
        · next r l₂ hs =>
          cases h
          have hw : NoFam u w := eval_noFam n (v := .box w) hf.1 ht
          exact eval_noFam n (noFam_subst (x := x) (b := b) hw 0 hf.2) hs
        · cases h
      · cases h
    | ite c t s => cases c <;> exact eval_noFam n (by simp_all [NoFam]) h
    | eff e t =>
      simp only [eval] at h; split at h
      · next v' l' ht => cases h; exact eval_noFam n (t := t) hf ht
      · cases h
    | rep b k t =>
      simp only [eval] at h; split at h
      · cases h; trivial
      · split at h
        · next v' l' ht =>
          cases h
          have hv := eval_noFam n (t := t) hf ht
          exact noFam_tuple fun w hw => by
            simp only [List.mem_map] at hw
            obtain ⟨i, _, rfl⟩ := hw
            exact noFam_tag hv _
        · cases h
    | _ => simp [eval] at h <;> (try rw [← h.1]) <;> simp_all [NoFam]

theorem force_defer {u : Nat} (F : Inst → Tm) {v : Tm} (h : NoFam u v) :
    force u F (defer u v) = fillFamily u F v := by
  induction v with
  | hole w i => by_cases hw : w = u <;> simp [defer, force, fillFamily, hw]
  | fam w i => simp_all [NoFam, defer, force, fillFamily]
  | _ => simp_all [NoFam, defer, force, fillFamily]

/-- **Thm 4(b).** Per-instance fill: evaluating with a lazy family placeholder and forcing at
the end gives exactly the same value and effect log as evaluating around the hole and then
filling each instance with its own filler. -/
theorem perInstance_fresh_eq_resume (n u : Nat) (F : Inst → Tm) {t : Tm} (ht : NoFam u t) :
    freshFamily n u F t = resumeFamily n u F t := by
  unfold freshFamily resumeFamily evalThen
  rw [eval_defer]
  rcases h : eval n t with _ | ⟨v, l⟩
  · rfl
  · simp only [Option.map_some]
    rw [force_defer F (eval_noFam n ht h)]

/-! ### Thm 2, copyable case: Hazel's commutation theorem, graded -/

section Copyable
variable {u : Nat} {dv : Tm} (hv : IsVal dv) (htag : ∀ p, tag p dv = dv)
include hv htag

omit hv in
theorem fill_tag (p : Site) (w : Tm) :
    fillUniform u dv (tag p w) = tag p (fillUniform u dv w) := by
  induction w with
  | hole w i => by_cases h : w = u <;> simp [fillUniform, tag, h, htag]
  | _ => simp_all [fillUniform, tag]

omit htag in
theorem occ_fill (x : Nat) (s : Tm) : occ x (fillUniform u dv s) = occ x s := by
  induction s with
  | hole w i => by_cases h : w = u <;> simp [fillUniform, occ, h, occ_of_val hv]
  | _ => simp_all [fillUniform, occ]

theorem fill_subst (x b : Nat) (w : Tm) : ∀ (s : Tm) (k : Nat),
    fillUniform u dv (subst x b w k s) = subst x b (fillUniform u dv w) k (fillUniform u dv s) := by
  intro s
  induction s with
  | var y => intro k; by_cases h : x = y <;> simp [subst, fillUniform, h, fill_tag htag]
  | hole w' i => intro k; by_cases h : w' = u <;> simp [subst, fillUniform, h, subst_val hv]
  | letbox c y t s iht ihs =>
    intro k
    by_cases h : x = y
    · subst h; simp [subst, fillUniform, iht]
    · simp [subst, fillUniform, h, iht, ihs, occ_fill hv]
  | _ => simp_all [subst, fillUniform, occ_fill hv]

omit hv htag in
theorem fill_tuple : ∀ vs : List Tm,
    fillUniform u dv (tuple vs) = tuple (vs.map (fillUniform u dv))
  | [] => rfl
  | v :: vs => by simp [tuple, fillUniform, fill_tuple vs]

/-- **Thm 2, copyable case (Hazel's theorem, graded).** For a filler that is a hole-free value
(so copying it is harmless), filling then evaluating agrees with evaluating then filling:
same value, same effect log. N3 shows this fails for effectful fillers. -/
theorem fill_commutes_copyable :
    ∀ (n : Nat) {t v : Tm} {l : List Nat}, eval n t = some (v, l) →
      ∃ m, eval m (fillUniform u dv t) = some (fillUniform u dv v, l)
  | 0, _, _, _, h => by simp [eval] at h
  | n + 1, t, v, l, h => by
    cases t with
    | const k => simp [eval] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, rfl⟩
    | var _ => simp [eval] at h
    | hole w i =>
      simp [eval] at h; obtain ⟨rfl, rfl⟩ := h
      by_cases hw : w = u
      · obtain ⟨m, hm⟩ := eval_val hv; exact ⟨m, by simpa [fillUniform, hw] using hm⟩
      · exact ⟨1, by simp [fillUniform, hw, eval]⟩
    | fam w i => simp [eval] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, rfl⟩
    | pair a b =>
      simp only [eval] at h; split at h
      · next va la vb lb ha hb =>
        cases h
        obtain ⟨m1, h1⟩ := fill_commutes_copyable n ha
        obtain ⟨m2, h2⟩ := fill_commutes_copyable n hb
        exact ⟨max m1 m2 + 1, by
          simp [eval, fillUniform, eval_le (Nat.le_max_left _ _) h1,
            eval_le (Nat.le_max_right _ _) h2]⟩
      · cases h
    | box t =>
      simp only [eval] at h; split at h
      · next v' l' ht =>
        cases h
        obtain ⟨m, hm⟩ := fill_commutes_copyable n ht
        exact ⟨m + 1, by simp [eval, fillUniform, hm]⟩
      · cases h
    | eff e t =>
      simp only [eval] at h; split at h
      · next v' l' ht =>
        cases h
        obtain ⟨m, hm⟩ := fill_commutes_copyable n ht
        exact ⟨m + 1, by simp [eval, fillUniform, hm]⟩
      · cases h
    | ite c t s =>
      obtain ⟨m, hm⟩ := fill_commutes_copyable n (t := if c then t else s) h
      exact ⟨m + 1, by cases c <;> simpa [eval, fillUniform] using hm⟩
    | rep b k t =>
      simp only [eval] at h; split at h
      · next hk => cases h; exact ⟨1, by simp [eval, fillUniform, hk]⟩
      · next hk =>
        split at h
        · next v' l' ht =>
          cases h
          obtain ⟨m, hm⟩ := fill_commutes_copyable n ht
          exact ⟨m + 1, by
            simp [eval, fillUniform, hk, hm, fill_tuple, Function.comp_def, fill_tag htag]⟩
        · cases h
    | letbox b x t s =>
      simp only [eval] at h; split at h
      · next w l₁ ht =>
        split at h
        · next r l₂ hs =>
          cases h
          obtain ⟨m1, h1⟩ := fill_commutes_copyable n ht
          obtain ⟨m2, h2⟩ := fill_commutes_copyable n hs
          rw [fill_subst hv htag] at h2
          simp only [fillUniform] at h1
          exact ⟨max m1 m2 + 1, by
            simp [eval, fillUniform, eval_le (Nat.le_max_left _ _) h1,
              eval_le (Nat.le_max_right _ _) h2]⟩
        · cases h
      · cases h

end Copyable

end Hopfkin
