-- P17, A2e (i)–(ii): Piponi–Yorgey n-ary dissection (MPC 2015, §7.4) as cells of the grid
-- `n passes × list of length k`, one focus per pass; and the step relation (generalised `right`).
--
-- Pass `p` on element `i` needs pass `p` on `i − 1` and pass `p − 1` on `i` (pass 0 leads):
-- the product of two chains. In a cell with one focus per pass the foci form an antichain, so
-- pass `p`'s focus is strictly behind pass `p − 1`'s. Element `i` is then labelled by how many
-- passes are done with it, or by the pass whose focus it is. So the list reads
-- `X_n* h X_{n−1}* h ⋯ h X_0*`, Piponi–Yorgey's n-ary dissection of lists, and there are
-- `C(k, n)` such cells.
import Hopfkin.Dissect.Cell

namespace Hopfkin.Dissect

open Finset

/-- `n` passes over `k` elements: the product order of two chains -/
def grid (n k : ℕ) (a b : Fin n × Fin k) : Bool := decide (a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b)

/-- one focus per pass -/
def OnePerPass {n k : ℕ} (c : Fin n × Fin k → Prog) : Prop :=
  ∀ p, (univ.filter fun i => c (p, i) = .active).card = 1

instance {n k : ℕ} (c : Fin n × Fin k → Prog) : Decidable (OnePerPass c) := by
  unfold OnePerPass; infer_instance

/-- (i) the count of n-ary dissections of a length-`k` list is `C(k, n)`: `C(4,1) = 4`,
`C(3,2) = 3`, `C(2,3) = 0` -/
theorem py_1_4 : Fintype.card {c : Cell (grid 1 4) // OnePerPass c.1} = 4 := by decide
theorem py_2_3 : Fintype.card {c : Cell (grid 2 3) // OnePerPass c.1} = 3 := by decide
theorem py_3_2 : Fintype.card {c : Cell (grid 3 2) // OnePerPass c.1} = 0 := by decide

/-! ### (ii) The step relation -/

/-- advance a focus from `x` to `y`: terminate `x` (a face map) and start `y` -/
def advance {α : Type} [DecidableEq α] (c : α → Prog) (x y : α) : α → Prog :=
  Function.update (Function.update c x .done) y .active

/-- pass `p` at element `i` may move to `i + 1` iff it is not blocked by the pass ahead,
i.e. the focus of pass `p − 1` is not at `i + 1` -/
def StepLaw (n k : ℕ) : Prop :=
  ∀ c : Cell (grid n k), OnePerPass c.1 → ∀ (p : Fin n) (i j : Fin k), j.val = i.val + 1 →
    c.1 (p, i) = .active →
      (IsCell (grid n k) (advance c.1 (p, i) (p, j)) ↔
        ∀ q : Fin n, q.val + 1 = p.val → c.1 (q, j) ≠ .active)

instance (n k : ℕ) : Decidable (StepLaw n k) := by unfold StepLaw; infer_instance

theorem step_2_3 : StepLaw 2 3 := by decide +kernel
theorem step_3_2 : StepLaw 3 2 := by decide +kernel

end Hopfkin.Dissect
