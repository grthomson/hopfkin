-- P17, A2e (iii): the Möbius function of the lattice of down-closed sets is `(−1)^|F|` on steps
-- (`D' = E ∪ F` with `(E, F)` a cell, i.e. `F = D' ∖ E` an antichain of maximal elements of `D'`)
-- and `0` otherwise. Checked by `decide` on small posets, including the non-series-parallel `N`.
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.SP

namespace Hopfkin.Dissect

open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-- the labelling with done set `E` and active set `D' ∖ E` -/
def cellOf (E D' : α → Bool) (x : α) : Prog :=
  bif E x then .done else bif D' x then .active else .pending

/-- `E ⊆ D'` -/
def Sub (E D' : α → Bool) : Prop := ∀ x, E x = true → D' x = true

instance (E D' : α → Bool) : Decidable (Sub E D') := by unfold Sub; infer_instance

/-- candidate Möbius function: `(−1)^|D' ∖ E|` when `(E, D' ∖ E)` is a cell, else `0` -/
def mob (lt : α → α → Bool) (E D' : Config lt) : ℤ :=
  if Sub E.1 D'.1 ∧ IsCell lt (cellOf E.1 D'.1) then
    (-1) ^ (univ.filter fun x => D'.1 x && !E.1 x).card
  else 0

/-- the defining recursion of the Möbius function, `∑_{D ≤ E ≤ D'} μ(E, D') = δ(D, D')`.
It determines `μ` uniquely (downward induction on `D` for fixed `D'`), so `MobiusCheck lt`
says that `mob lt` is the Möbius function of the lattice `Config lt`. -/
def MobiusCheck (lt : α → α → Bool) : Prop :=
  ∀ D D' : Config lt, Sub D.1 D'.1 →
    ∑ E : Config lt with Sub D.1 E.1 ∧ Sub E.1 D'.1, mob lt E D' = if D = D' then 1 else 0

instance (lt : α → α → Bool) : Decidable (MobiusCheck lt) := by unfold MobiusCheck; infer_instance

/-! ### Small posets -/

/-- 3-chain `0 < 1 < 2` -/
def chain3 (i j : Fin 3) : Bool := decide (i < j)
/-- `Λ`: `0, 1 < 2` -/
def wedge (i j : Fin 3) : Bool := decide (i ≠ 2 ∧ j = 2)
/-- `2 + 2`: `0 < 1`, `2 < 3` -/
def twoTwo (i j : Fin 4) : Bool := (i == 0 && j == 1) || (i == 2 && j == 3)
/-- `N`: `0 < 2`, `1 < 2`, `1 < 3` (not series-parallel) -/
def nPoset (i j : Fin 4) : Bool := (i == 0 && j == 2) || (i == 1 && (j == 2 || j == 3))
/-- 4-antichain: the lattice is Boolean, `μ = (−1)^|D' ∖ E|` throughout -/
def anti4 (_ _ : Fin 4) : Bool := false

theorem mobius_chain3 : MobiusCheck chain3 := by decide
theorem mobius_wedge : MobiusCheck wedge := by decide
theorem mobius_twoTwo : MobiusCheck twoTwo := by decide
theorem mobius_N : MobiusCheck nPoset := by decide
theorem mobius_anti4 : MobiusCheck anti4 := by decide

end Hopfkin.Dissect
