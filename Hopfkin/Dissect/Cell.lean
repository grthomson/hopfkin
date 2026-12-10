-- P17, A2e (generic): cells. A cell labels every position done / active / pending such that
-- everything below a started (non-pending) position is done; the active positions are then
-- enabled and form an antichain (a step). This is the track object of Fahrenberg–Johansen–
-- Struth–Ziemiański (LMCS 2024). Face maps are single-position label updates; the laws are
-- equivalences that preserve labels, hence commute with faces.
import Hopfkin.Dissect.Poset
import Mathlib.Data.Fintype.Inv

namespace Hopfkin.Dissect

variable {α β : Type}

/-- everything below a started position is done -/
def IsCell (lt : α → α → Bool) (c : α → Prog) : Prop :=
  ∀ x y, lt x y = true → c y ≠ .pending → c x = .done

/-- cells (cursor states): a configuration with a step of active positions -/
def Cell (lt : α → α → Bool) : Type := {c : α → Prog // IsCell lt c}

section Fin
variable [Fintype α] [DecidableEq α] (lt : α → α → Bool)
instance (c : α → Prog) : Decidable (IsCell lt c) := by unfold IsCell; infer_instance
instance : Fintype (Cell lt) := by unfold Cell; infer_instance
instance : DecidableEq (Cell lt) := by unfold Cell; infer_instance
end Fin

variable {lt : α → α → Bool}

/-- active positions are enabled: everything below is done -/
theorem Cell.below_active (c : Cell lt) {x f : α} (h : lt x f = true) (hf : c.1 f = .active) :
    c.1 x = .done := c.2 x f h (by simp [hf])

/-- active positions form an antichain -/
theorem Cell.antichain (c : Cell lt) {x y : α} (hx : c.1 x = .active) (hy : c.1 y = .active) :
    lt x y = false := by
  cases h : lt x y
  · rfl
  · have := c.below_active h hy; rw [hx] at this; cases this

/-! ### Face maps -/

variable [DecidableEq α]

/-- unstart an active position (active → pending) -/
def Cell.unstart (c : Cell lt) (i : α) (hi : c.1 i = .active) : Cell lt :=
  ⟨Function.update c.1 i .pending, fun x y hxy hy => by
    by_cases hyi : y = i
    · subst hyi; simp at hy
    · rw [Function.update_of_ne hyi] at hy
      have hx := c.2 x y hxy hy
      by_cases hxi : x = i
      · subst hxi; rw [hi] at hx; cases hx
      · rw [Function.update_of_ne hxi]; exact hx⟩

/-- terminate an active position (active → done) -/
def Cell.terminate (c : Cell lt) (i : α) (hi : c.1 i = .active) : Cell lt :=
  ⟨Function.update c.1 i .done, fun x y hxy hy => by
    by_cases hxi : x = i
    · subst hxi; simp
    · rw [Function.update_of_ne hxi]
      by_cases hyi : y = i
      · subst hyi; exact c.2 x y hxy (by simp [hi])
      · rw [Function.update_of_ne hyi] at hy; exact c.2 x y hxy hy⟩

/-- **Faces commute with label-preserving equivalences.** If `e` preserves the labelling, the image
of a face is the element whose labels are the updated labels (unique when `labY` is injective). -/
theorem face_transport {X Y P : Type} [DecidableEq P] (labX : X → P → Prog) (labY : Y → P → Prog)
    (e : X ≃ Y) (he : ∀ x, labY (e x) = labX x) {x x' : X} {i : P} {l : Prog}
    (h : labX x' = Function.update (labX x) i l) :
    labY (e x') = Function.update (labY (e x)) i l := by
  rw [he, he, h]

/-! ### Specialisations: no active position is a configuration; one is a dissection -/

omit [DecidableEq α] in
theorem statB_isCell (D : Config lt) : IsCell lt (statB D.1) := fun x y hxy hy => by
  unfold statB at *
  cases hD : D.1 y
  · simp [hD] at hy
  · simp [D.2 x y hxy hD]

omit [DecidableEq α] in
/-- `a = 0`: cells with no active position are configurations -/
def cellConfig : {c : Cell lt // ∀ x, c.1 x ≠ .active} ≃ Config lt where
  toFun c := ⟨fun x => decide (c.1.1 x = .done), fun x y hxy hy => by
    have : c.1.1 y ≠ .pending := by intro h; simp [h] at hy
    simp [c.1.2 x y hxy this]⟩
  invFun D := ⟨⟨statB D.1, statB_isCell D⟩, fun x => by unfold statB; cases h : D.1 x <;> simp [h]⟩
  left_inv c := Subtype.ext (Subtype.ext (funext fun x => by
    have := c.2 x; unfold statB; cases h : c.1.1 x <;> simp_all))
  right_inv D := Subtype.ext (funext fun x => by
    show decide ((bif D.1 x then Prog.done else .pending) = .done) = D.1 x
    cases D.1 x <;> rfl)

omit [DecidableEq α] in
theorem cellConfig_lab (D : Config lt) : (cellConfig.symm D).1.1 = statC D := rfl

theorem statD_isCell (d : Diss lt) : IsCell lt (statD d) := fun x y hxy hy => by
  obtain ⟨⟨D, f⟩, hD, hf0, hf⟩ := d
  simp only at hD hf0 hf
  unfold statD statB at *
  have hxD : D x = true := by
    by_cases hyf : y = f
    · subst hyf; exact hf x hxy
    · cases hDy : D y
      · simp [hyf, hDy] at hy
      · exact hD x y hxy hDy
  have hxf : x ≠ f := fun e => by subst e; rw [hf0] at hxD; cases hxD
  simp [hxf, hxD]

omit [DecidableEq α] in
theorem active_unique [Fintype α] (c : {c : Cell lt // ∃! x, c.1 x = .active}) :
    ∃! x, c.1.1 x = .active := c.2

/-- `a¹`: cells with exactly one active position are dissections -/
def cellDiss [Fintype α] : {c : Cell lt // ∃! x, c.1 x = .active} ≃ Diss lt where
  toFun c := ⟨(fun x => decide (c.1.1 x = .done), Fintype.choose _ c.2), fun x y hxy hy => by
      have : c.1.1 y ≠ .pending := by intro h; simp [h] at hy
      simp [c.1.2 x y hxy this],
    by simp [Fintype.choose_spec (fun x => c.1.1 x = .active) c.2],
    fun x hx => by simp [c.1.below_active hx (Fintype.choose_spec _ c.2)]⟩
  invFun d := ⟨⟨statD d, statD_isCell d⟩, ⟨d.1.2, by simp [statD], fun y hy => by
      by_contra hne; unfold statD statB at hy; simp only [hne, if_false] at hy
      cases h : d.1.1 y <;> simp [h] at hy⟩⟩
  left_inv c := Subtype.ext (Subtype.ext (funext fun x => by
    have hc := Fintype.choose_spec (fun x => c.1.1 x = .active) c.2
    unfold statD statB
    by_cases hx : x = Fintype.choose _ c.2
    · simp only [hx, if_true]; exact hc.symm
    · simp only [hx, if_false]
      have hna : c.1.1 x ≠ .active := fun h => hx (c.2.unique h hc)
      cases h : c.1.1 x <;> simp_all))
  right_inv d := by
    obtain ⟨⟨D, f⟩, hD, hf0, hf⟩ := d
    simp only at hD hf0 hf
    have hu : ∃! x, statD (lt := lt) ⟨(D, f), hD, hf0, hf⟩ x = .active := ⟨f, by simp [statD],
      fun y hy => by
        by_contra hne; unfold statD statB at hy; simp only [hne, if_false] at hy
        cases h : D y <;> simp [h] at hy⟩
    have hch : Fintype.choose _ hu = f := hu.unique (Fintype.choose_spec _ hu) (by simp [statD])
    refine Subtype.ext (Prod.ext (funext fun x => ?_) hch)
    unfold statD statB
    by_cases hx : x = f
    · subst hx; simp [hf0]
    · simp only [hx, if_false]; cases D x <;> rfl

theorem cellDiss_lab [Fintype α] (d : Diss lt) : (cellDiss.symm d).1.1 = statD d := rfl

end Hopfkin.Dissect
