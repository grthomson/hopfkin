-- P17 revision: order reversal. Exchanging `pending` and `done` maps the cells of the opposite
-- order bijectively onto the cells of the order (paper, Remark "Last step by duality").
import Hopfkin.Dissect.Cell

namespace Hopfkin.Dissect

/-- exchange not started and terminated -/
def Prog.flip : Prog → Prog
  | .done => .pending
  | .active => .active
  | .pending => .done

theorem Prog.flip_flip (p : Prog) : p.flip.flip = p := by cases p <;> rfl

variable {α : Type} {lt : α → α → Bool}

theorem isCell_rev {c : α → Prog} :
    IsCell (fun x y => lt y x) (fun x => (c x).flip) ↔ IsCell lt c := by
  constructor
  · intro h x y hxy hy
    have := h y x hxy
    cases hcx : c x <;> cases hcy : c y <;> simp_all [Prog.flip]
  · intro h x y hxy hy
    have := h y x hxy
    cases hcx : c x <;> cases hcy : c y <;> simp_all [Prog.flip]

/-- cells of the opposite order are cells of the order, by flipping statuses -/
def cellRev : Cell (fun x y => lt y x) ≃ Cell lt where
  toFun c := ⟨fun x => (c.1 x).flip, by
    have := isCell_rev (lt := fun x y => lt y x) (c := fun x => (c.1 x).flip)
    simp only [Prog.flip_flip] at this; exact this.mpr c.2⟩
  invFun c := ⟨fun x => (c.1 x).flip, isCell_rev.mpr (by simpa [Prog.flip_flip] using c.2)⟩
  left_inv c := by ext x; simp [Prog.flip_flip]
  right_inv c := by ext x; simp [Prog.flip_flip]

end Hopfkin.Dissect
