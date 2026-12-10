-- P17, Δ5 (rest of Δ3(i)): undo in the machine. Two reverse moves: `unstart` (active → pending,
-- the face δ⁰) and causal-consistent `undo` of a done position (done → active, inverting the face
-- δ¹ = terminate), allowed only when no started position lies above it. Reverse moves stay inside
-- `Cell`, and forward and reverse moves are mutually inverse: `start`/`unstart` and
-- `terminate`/`undo` are inverse bijections between the corresponding sets of cells.
-- Statement change: "no *done* position above" is not enough — an *active* position above a
-- done one also blocks undo (`undo_needs_started`).
import Hopfkin.Dissect.Machine

namespace Hopfkin.Dissect

open Function

variable {α : Type} [DecidableEq α] {lt : α → α → Bool}

private theorem upd_upd {f : α → Prog} {x : α} {a b : Prog} (h : f x = b) :
    update (update f x a) x b = f := by
  rw [update_idem]; exact update_eq_self_iff.2 h.symm

/-- the reverse moves -/
inductive UStep (lt : α → α → Bool) : (α → Prog) → (α → Prog) → Prop
  /-- unstart an active position -/
  | unstart (c : α → Prog) (x : α) : c x = .active → UStep lt c (update c x .pending)
  /-- undo a done position with nothing started above it (maximal among started positions) -/
  | undo (c : α → Prog) (x : α) : c x = .done → (∀ y, lt x y = true → c y = .pending) →
      UStep lt c (update c x .active)

theorem isCell_unstart {c : α → Prog} {x : α} (hc : IsCell lt c) (hx : c x = .active) :
    IsCell lt (update c x .pending) := (Cell.unstart ⟨c, hc⟩ x hx).2

theorem isCell_undo {c : α → Prog} {x : α} (hc : IsCell lt c) (hx : c x = .done)
    (ha : ∀ y, lt x y = true → c y = .pending) : IsCell lt (update c x .active) := by
  intro a b hab hb
  by_cases hax : a = x
  · subst hax
    have hbx : b ≠ a := by rintro rfl; have := ha b hab; rw [hx] at this; cases this
    rw [update_of_ne hbx] at hb; exact absurd (ha b hab) hb
  · rw [update_of_ne hax]
    by_cases hbx : b = x
    · subst hbx; exact hc a b hab (by rw [hx]; decide)
    · rw [update_of_ne hbx] at hb; exact hc a b hab hb

/-- **reverse moves stay inside `Cell`** -/
theorem ustep_sound {c c' : α → Prog} (h : UStep lt c c') (hc : IsCell lt c) : IsCell lt c' := by
  cases h with
  | unstart x hx => exact isCell_unstart hc hx
  | undo x hx ha => exact isCell_undo hc hx ha

/-! ### Forward and reverse moves are mutually inverse -/

/-- a reverse move is undone by a forward move (no holes frozen) -/
theorem ustep_inverse {c c' : α → Prog} (h : UStep lt c c') (hc : IsCell lt c) :
    MStep lt (fun _ => false) c' c := by
  cases h with
  | unstart x hx =>
    have e : update (update c x .pending) x .active = c := by
      exact upd_upd hx
    conv => rhs; rw [← e]
    exact .start _ x (update_self ..) rfl fun y hy => by
      rw [update_of_ne (fun h => by subst h; exact absurd (hc y y hy (by simp [hx])) (by simp [hx]))]
      exact hc y x hy (by simp [hx])
  | undo x hx _ =>
    have e : update (update c x .active) x .done = c := by
      exact upd_upd hx
    conv => rhs; rw [← e]
    exact .finish _ x (update_self ..)

/-- a forward move on a cell is undone by a reverse move -/
theorem mstep_inverse {H : α → Bool} {c c' : α → Prog} (h : MStep lt H c c') (hc : IsCell lt c) :
    UStep lt c' c := by
  cases h with
  | start x hx _ _ =>
    have e : update (update c x .active) x .pending = c := by
      exact upd_upd hx
    conv => rhs; rw [← e]
    exact .unstart _ x (update_self ..)
  | finish x hx =>
    have e : update (update c x .done) x .active = c := by
      exact upd_upd hx
    conv => rhs; rw [← e]
    refine .undo _ x (update_self ..) fun y hy => ?_
    have hyx : y ≠ x := fun h => by subst h; exact absurd (hc y y hy (by simp [hx])) (by simp [hx])
    rw [update_of_ne hyx]
    by_contra hne
    have := hc x y hy hne; rw [hx] at this; cases this

/-! ### As inverse bijections of cells (the face maps and their inverses) -/

/-- cells where `x` is pending and enabled -/
def EnabledAt (lt : α → α → Bool) (x : α) : Type :=
  {c : Cell lt // c.1 x = .pending ∧ ∀ y, lt y x = true → c.1 y = .done}

/-- cells where `x` is active -/
def ActiveAt (lt : α → α → Bool) (x : α) : Type := {c : Cell lt // c.1 x = .active}

/-- cells where `x` is done with nothing started above it -/
def Undoable (lt : α → α → Bool) (x : α) : Type :=
  {c : Cell lt // c.1 x = .done ∧ ∀ y, lt x y = true → c.1 y = .pending}

/-- `start x` and `unstart x` (the face δ⁰_x) are inverse -/
def startEquiv (x : α) : EnabledAt lt x ≃ ActiveAt lt x where
  toFun c := ⟨⟨update c.1.1 x .active, isCell_start c.1.2 c.2.1 c.2.2⟩, update_self ..⟩
  invFun c := ⟨c.1.unstart x c.2, update_self .., fun y hy => by
    have hyx : y ≠ x := fun h => by
      subst h; have := c.1.below_active hy c.2; rw [c.2] at this; cases this
    show update c.1.1 x .pending y = .done
    rw [update_of_ne hyx]; exact c.1.below_active hy c.2⟩
  left_inv c := Subtype.ext (Subtype.ext (by
    show update (update c.1.1 x .active) x .pending = c.1.1
    exact upd_upd c.2.1))
  right_inv c := Subtype.ext (Subtype.ext (by
    show update (update c.1.1 x .pending) x .active = c.1.1
    exact upd_upd c.2))

/-- `terminate x` (the face δ¹_x) and `undo x` are inverse -/
def terminateEquiv (x : α) : ActiveAt lt x ≃ Undoable lt x where
  toFun c := ⟨c.1.terminate x c.2, update_self .., fun y hy => by
    have hyx : y ≠ x := fun h => by
      subst h; have := c.1.below_active hy c.2; rw [c.2] at this; cases this
    show update c.1.1 x .done y = .pending
    rw [update_of_ne hyx]
    by_contra hne
    have := c.1.2 x y hy hne; rw [c.2] at this; cases this⟩
  invFun c := ⟨⟨update c.1.1 x .active, isCell_undo c.1.2 c.2.1 c.2.2⟩, update_self ..⟩
  left_inv c := Subtype.ext (Subtype.ext (by
    show update (update c.1.1 x .done) x .active = c.1.1
    exact upd_upd c.2))
  right_inv c := Subtype.ext (Subtype.ext (by
    show update (update c.1.1 x .active) x .done = c.1.1
    exact upd_upd c.2.1))

/-! ### Statement change: an active position above also blocks undo -/

/-- in `I ; I` with labels `(done, active)` nothing *done* lies above position 0, yet undoing it
leaves the cells -/
theorem undo_needs_started :
    let lt : Fin 2 → Fin 2 → Bool := fun a b => a.1 < b.1
    let c : Fin 2 → Prog := fun i => if i = 0 then .done else .active
    IsCell lt c ∧ (∀ y, lt 0 y = true → c y ≠ .done) ∧ ¬ IsCell lt (update c 0 .active) := by
  decide

end Hopfkin.Dissect
