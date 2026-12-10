-- P17 step 0b: position labels and label-count weights. A position of an execution is `done`,
-- `active` or `pending` (HDA: terminated / active / not started); relative to a focus it is
-- `past`, `future` or `concurrent` (happened-before). A weight counts the positions per label.
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype

namespace Hopfkin.Dissect

/-- progress of a position -/
inductive Prog | done | active | pending
  deriving DecidableEq, Fintype, Repr

/-- position relative to a focus; the focus itself is `active` -/
inductive Rel | past | active | future | concurrent
  deriving DecidableEq, Fintype, Repr

variable {α β L : Type*} [DecidableEq L]

/-- weight: the number of positions carrying each label -/
def wt [Fintype α] (s : α → L) (l : L) : Nat := ∑ x, if s x = l then 1 else 0

theorem wt_sum [Fintype α] [Fintype β] (s : α → L) (t : β → L) :
    wt (Sum.elim s t) = wt s + wt t :=
  funext fun _ => Fintype.sum_sum_type _

/-- all positions carry one label -/
theorem wt_const [Fintype α] (l₀ : L) :
    wt (fun _ : α => l₀) = Pi.single l₀ (Fintype.card α) := by
  funext l
  by_cases h : l = l₀
  · subst h; simp [wt]
  · simp [wt, h, Ne.symm h]

/-- a label-preserving bijection preserves the weight -/
theorem wt_equiv [Fintype α] [Fintype β] (π : α ≃ β) {s : α → L} {t : β → L}
    (h : ∀ x, t (π x) = s x) : wt t = wt s :=
  funext fun _ => Fintype.sum_equiv π.symm _ _ fun y => by rw [← h, π.apply_symm_apply]

/-- `(done, active, pending)` as a triple -/
def Prog.tri (w : Prog → Nat) : Nat × Nat × Nat := (w .done, w .active, w .pending)

end Hopfkin.Dissect

namespace Hopfkin.Dissect
/-- relative to a focus, a dissection's past is done and its future pending -/
def Prog.toRel : Prog → Rel
  | .done => .past | .active => .active | .pending => .future
end Hopfkin.Dissect
