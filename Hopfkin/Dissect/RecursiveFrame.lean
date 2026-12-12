-- P17, Δ15 item 3: machine states as a fixpoint. The states of a catamorphism run on `v` in
-- which something has started and the root has not terminated, with a payload `R` at each
-- running event (`InProg R v`), are in bijection with the frames over `v` (`frEquiv`). A frame is
-- either the root application running with every child terminated (`run`), or the root not
-- started with a cell of the shape order on the recursive positions, not all pending (`wait`).
-- Each recursive position is then a `Slot`: a pending subtree, a frame, or a terminated subtree.
-- This is `μZ. R × F(A, B) ⊔ Σ_s F⁺_s(μF, Z, B)` over `v`; `RecursivePrune.lean` forgets `v`.
-- The bijection is explicit: `FrOn.lab` labels the events, `ofLab` rebuilds the frame.
import Hopfkin.Dissect.Recursive

namespace Hopfkin.Dissect
namespace OBif

variable {F : OBif} {A R : Type}

/-- a status, with a payload on running events -/
inductive PLab (R : Type) | done | active (r : R) | pending

def PLab.st : PLab R → Prog
  | .done => .done
  | .active _ => .active
  | .pending => .pending

theorem PLab.st_pending {x : PLab R} : x.st = .pending → x = .pending := by
  cases x <;> simp [PLab.st]

theorem PLab.st_done {x : PLab R} : x.st = .done → x = .done := by
  cases x <;> simp [PLab.st]

/-- in-progress states of a run on `v` (something started, not everything terminated), with a
payload at each running event -/
def InProg (R : Type) (v : F.Mu A) : Type :=
  {l : Ev v → PLab R // IsCell (dep v) (PLab.st ∘ l) ∧ cls (PLab.st ∘ l) = .active}

variable (F A R) in
mutual
/-- frames over a value -/
inductive FrOn : F.Mu A → Type
  | run (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) (r : R) : FrOn (.mk s e c)
  | wait (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) (t : F.Rec s → Prog)
      (ht : IsCell (F.lt s) t) (hne : ∃ i, t i ≠ .pending) (k : ∀ i, Slot (t i) (c i)) :
      FrOn (.mk s e c)
/-- a recursive position of a waiting frame, by block status -/
inductive Slot : Prog → F.Mu A → Type
  | pending (v : F.Mu A) : Slot .pending v
  | active {v : F.Mu A} (f : FrOn v) : Slot .active v
  | done (v : F.Mu A) : Slot .done v
end

mutual
/-- the labelling of a frame -/
def FrOn.lab : {v : F.Mu A} → FrOn F A R v → Ev v → PLab R
  | _, .run _ _ _ r, .inr _ => .active r
  | _, .run _ _ _ _, .inl _ => .done
  | _, .wait _ _ _ _ _ _ _, .inr _ => .pending
  | _, .wait _ _ _ _ _ _ k, .inl ⟨i, x⟩ => (k i).lab x
def Slot.lab : {u : Prog} → {v : F.Mu A} → Slot F A R u v → Ev v → PLab R
  | _, _, .pending _, _ => .pending
  | _, _, .active f, x => f.lab x
  | _, _, .done _, _ => .done
end

theorem cls_const {γ : Type} [Fintype γ] [Nonempty γ] (u : Prog) : cls (fun _ : γ => u) = u := by
  obtain ⟨x⟩ := ‹Nonempty γ›
  unfold cls
  cases u <;> simp

theorem cls_active {γ : Type} [Fintype γ] (b : γ → Prog) :
    cls b = .active ↔ (∃ x, b x ≠ .done) ∧ ∃ x, b x ≠ .pending := by
  unfold cls
  split_ifs with h1 h2 <;> simp_all

theorem cls_pending {γ : Type} [Fintype γ] {b : γ → Prog} (h : cls b = .pending) (x : γ) :
    b x = .pending := by
  unfold cls at h; split_ifs at h with h1 h2; exact h2 x

theorem cls_done {γ : Type} [Fintype γ] {b : γ → Prog} (h : cls b = .done) (x : γ) :
    b x = .done := (cls_eq_done b).1 h x

mutual
/-- the labelling of a frame is an in-progress cell -/
theorem FrOn.lab_spec : ∀ {v : F.Mu A} (f : FrOn F A R v),
    IsCell (dep v) (PLab.st ∘ f.lab) ∧ cls (PLab.st ∘ f.lab) = .active
  | _, .run s e c r => by
    refine ⟨(isCell_dep_mk s e c _).2 ⟨fun i _ _ _ _ => rfl, ?_, fun _ _ => rfl⟩, ?_⟩
    · simp only [Function.comp_def, FrOn.lab, PLab.st, cls_const]; exact fun _ _ _ _ => rfl
    · exact (cls_active _).2 ⟨⟨.inr (), by simp [FrOn.lab, PLab.st]⟩, ⟨.inr (), by simp [FrOn.lab, PLab.st]⟩⟩
  | _, .wait s e c t ht hne k => by
    have hcls : (fun i => cls fun x => PLab.st ((k i).lab x)) = t :=
      funext fun i => (Slot.lab_spec (k i)).2
    refine ⟨(isCell_dep_mk s e c _).2 ⟨fun i => (Slot.lab_spec (k i)).1, ?_, ?_⟩, ?_⟩
    · show IsCell (F.lt s) fun i => cls fun x => PLab.st ((k i).lab x)
      rw [hcls]; exact ht
    · intro h; exact absurd rfl h
    · obtain ⟨i, hi⟩ := hne
      have : cls (PLab.st ∘ (k i).lab) ≠ .pending := by rw [(Slot.lab_spec (k i)).2]; exact hi
      obtain ⟨x, hx⟩ := (cls_ne_pending _).1 this
      exact (cls_active _).2 ⟨⟨.inr (), by simp [FrOn.lab, PLab.st]⟩, ⟨.inl ⟨i, x⟩, hx⟩⟩
theorem Slot.lab_spec : ∀ {u : Prog} {v : F.Mu A} (k : Slot F A R u v),
    IsCell (dep v) (PLab.st ∘ k.lab) ∧ cls (PLab.st ∘ k.lab) = u
  | _, _, .pending _ => ⟨fun _ _ _ h => absurd rfl h, cls_const _⟩
  | _, _, .active f => f.lab_spec
  | _, _, .done _ => ⟨fun _ _ _ _ => rfl, cls_const _⟩
end

/-- a slot from its status and, when active, a frame -/
def Slot.mk' {v : F.Mu A} : (u : Prog) → (u = .active → FrOn F A R v) → Slot F A R u v
  | .pending, _ => .pending v
  | .active, f => .active (f rfl)
  | .done, _ => .done v

/-- the frame of an in-progress cell -/
def ofLab : (v : F.Mu A) → (l : Ev v → PLab R) → IsCell (dep v) (PLab.st ∘ l) →
    cls (PLab.st ∘ l) = .active → FrOn F A R v
  | .mk s e c, l, hc, ha =>
    have hc' := (isCell_dep_mk s e c _).1 hc
    match hr : l (.inr ()) with
    | .active r => .run s e c r
    | .pending =>
      .wait s e c (fun i => cls fun x => PLab.st (l (.inl ⟨i, x⟩))) hc'.2.1
        (by
          obtain ⟨-, ⟨x | x, hx⟩⟩ := (cls_active _).1 ha
          · obtain ⟨i, y⟩ := x
            exact ⟨i, (cls_ne_pending _).2 ⟨y, hx⟩⟩
          · exact absurd (by simp [hr, PLab.st]) hx)
        fun i => Slot.mk' _ fun h => ofLab (c i) (fun x => l (.inl ⟨i, x⟩)) (hc'.1 i) h
    | .done => absurd ha (by
        have hd : ∀ u, PLab.st (l (.inl u)) = .done :=
          hc'.2.2 (by simp [hr, PLab.st])
        rw [(cls_eq_done _).2 fun
          | .inl u => hd u
          | .inr () => by simp [hr, PLab.st]]
        simp)

theorem Slot.mk'_lab {v : F.Mu A} (l : Ev v → PLab R) (u : Prog) (hu : cls (PLab.st ∘ l) = u)
    (g : u = .active → FrOn F A R v) (hg : ∀ h, (g h).lab = l) : (Slot.mk' u g).lab = l := by
  cases u
  · funext x; exact (PLab.st_done (cls_done hu x)).symm
  · exact hg rfl
  · funext x; exact (PLab.st_pending (cls_pending hu x)).symm

/-- `ofLab` is a right inverse of the labelling -/
theorem lab_ofLab : ∀ (v : F.Mu A) (l : Ev v → PLab R) (hc : IsCell (dep v) (PLab.st ∘ l))
    (ha : cls (PLab.st ∘ l) = .active), (ofLab v l hc ha).lab = l
  | .mk s e c, l, hc, ha => by
    have hc' := (isCell_dep_mk s e c _).1 hc
    unfold ofLab
    split
    · next r hr =>
      funext x
      rcases x with u | ⟨⟩
      · exact (PLab.st_done (hc'.2.2 (by simp [hr, PLab.st]) u)).symm
      · exact hr.symm
    · next hr =>
      funext x
      rcases x with ⟨i, y⟩ | ⟨⟩
      · exact congrFun (Slot.mk'_lab (fun x => l (.inl ⟨i, x⟩)) _ rfl _
          fun h => lab_ofLab _ _ _ h) y
      · exact hr.symm
    · next hr => exact absurd ha (by
        have hd : ∀ u, PLab.st (l (.inl u)) = .done :=
          hc'.2.2 (by simp [hr, PLab.st])
        rw [(cls_eq_done _).2 fun
          | .inl u => hd u
          | .inr () => by simp [hr, PLab.st]]
        simp)

mutual
/-- a frame is determined by its labelling -/
theorem FrOn.lab_injective : ∀ {v : F.Mu A} (f g : FrOn F A R v), f.lab = g.lab → f = g
  | _, .run _ _ _ r, .run _ _ _ r', h => by
    have := congrFun h (.inr ()); simp only [FrOn.lab, PLab.active.injEq] at this; rw [this]
  | _, .run _ _ _ _, .wait _ _ _ _ _ _ _, h => by
    have := congrFun h (.inr ()); simp [FrOn.lab] at this
  | _, .wait _ _ _ _ _ _ _, .run _ _ _ _, h => by
    have := congrFun h (.inr ()); simp [FrOn.lab] at this
  | _, .wait s e c t ht hne k, .wait _ _ _ t' ht' hne' k', h => by
    have hb : ∀ i, (k i).lab = (k' i).lab := fun i => funext fun x => congrFun h (.inl ⟨i, x⟩)
    have htt : t = t' := funext fun i => by
      rw [← (Slot.lab_spec (k i)).2, ← (Slot.lab_spec (k' i)).2, hb i]
    subst htt
    have : k = k' := funext fun i => Slot.lab_injective (k i) (k' i) (hb i)
    subst this
    rfl
theorem Slot.lab_injective : ∀ {u : Prog} {v : F.Mu A} (k k' : Slot F A R u v),
    k.lab = k'.lab → k = k'
  | _, _, .pending _, .pending _, _ => rfl
  | _, _, .active f, .active f', h => by rw [FrOn.lab_injective f f' h]
  | _, _, .done _, .done _, _ => rfl
end

/-- **Item 3 (over a value).** Frames over `v` are the in-progress states of the run on `v`, with a
payload at each running event. -/
def frEquiv (v : F.Mu A) : FrOn F A R v ≃ InProg R v where
  toFun f := ⟨f.lab, f.lab_spec⟩
  invFun l := ofLab v l.1 l.2.1 l.2.2
  left_inv f := FrOn.lab_injective _ _ (lab_ofLab v f.lab _ _)
  right_inv l := Subtype.ext (lab_ofLab v l.1 l.2.1 l.2.2)

end OBif
end Hopfkin.Dissect
