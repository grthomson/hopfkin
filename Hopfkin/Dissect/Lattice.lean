-- P17, Δ7 items 4–5 (report only): the configuration lattice J(P) (downsets by inclusion).
-- Checked by `decide` on the test types:
-- * configurations are the elements of J(P); dissections are its covers `D ⋖ D ∪ {e}`; cells are
--   its Boolean intervals `[E, E ∪ F]` (`F` an antichain of enabled positions);
-- * J(p ; q) is J(p) with its top glued to the bottom of J(q) (Ehrenborg–Readdy's `⋆`), so the
--   interior of J(p;q) is int J(p) + 1 + int J(q) — the Leibniz law for `⋆` with the interior
--   coproduct; J(p ∥ q) ≅ J(p) × J(q) is `configPar` (mechanised, `Poset.lean`);
-- * A2d: the antichain division `[∅, min P]` composes: `min (p ∘ q) = Σ_{e ∈ min p} min q_e`
--   when blocks are nonempty, and fails without that (`hne` again).
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.SP
import Hopfkin.Dissect.Comp

namespace Hopfkin.Dissect.Lattice

open Hopfkin.Dissect Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-- inclusion of masks -/
def sub (D D' : α → Bool) : Bool := decide (∀ x, D x = true → D' x = true)

/-- `|D' ∖ D|` -/
def diff (D D' : α → Bool) : ℕ := (univ.filter fun x => D' x = true ∧ D x = false).card

/-- the covers of J(P) -/
def covers (lt : α → α → Bool) : ℕ :=
  (univ.filter fun p : Config lt × Config lt => sub p.1.1 p.2.1 = true ∧ diff p.1.1 p.2.1 = 1).card

/-- the size of the interval `[E, D']` of J(P) -/
def ival (lt : α → α → Bool) (E D' : Config lt) : ℕ :=
  (univ.filter fun X : Config lt => sub E.1 X.1 = true ∧ sub X.1 D'.1 = true).card

/-- the Boolean intervals of J(P) -/
def boolIvals (lt : α → α → Bool) : ℕ :=
  (univ.filter fun p : Config lt × Config lt =>
    sub p.1.1 p.2.1 = true ∧ ival lt p.1 p.2 = 2 ^ diff p.1.1 p.2.1).card

/-- dissections = covers and cells = Boolean intervals, as counts -/
def LatticeCheck (lt : α → α → Bool) : Prop :=
  Fintype.card (Diss lt) = covers lt ∧ Fintype.card (Cell lt) = boolIvals lt

instance (lt : α → α → Bool) : Decidable (LatticeCheck lt) := by unfold LatticeCheck; infer_instance

/-! ### Test types -/

def parII : Fin 2 → Fin 2 → Bool := fun _ _ => false
def seqII : Fin 2 → Fin 2 → Bool := fun i j => decide (i < j)
/-- `T₁ = (I ∥ I) ; I` -/
def t1 : Fin 3 → Fin 3 → Bool := fun i j => i != 2 && j == 2
/-- `N` -/
def nP : Fin 4 → Fin 4 → Bool := fun i j => (i == 0 && j == 2) || (i == 1 && (j == 2 || j == 3))
/-- `(I ∥ I) ; (I ∥ I)` -/
def ppSeq : Fin 4 → Fin 4 → Bool := fun i j => decide (i.1 < 2 ∧ 2 ≤ j.1)

theorem lattice_parII : LatticeCheck parII := by decide
theorem lattice_seqII : LatticeCheck seqII := by decide
theorem lattice_t1 : LatticeCheck t1 := by decide
theorem lattice_N : LatticeCheck nP := by decide
theorem lattice_ppSeq : LatticeCheck ppSeq := by decide

/-- **J(p ; q) = J(p) ⋆ J(q)** for `p = q = I ∥ I`: every configuration has its right part empty
(an element of J(p)) or its left part full (an element of J(q)), the glue point being the only
configuration that is both; any of the first kind lies below any of the second. Sizes:
`7 = 4 + 4 − 1`, interiors `5 = 2 + 1 + 2`. -/
theorem seq_glue :
    (∀ D : Config ppSeq, (∀ x : Fin 4, 2 ≤ x.1 → D.1 x = false) ∨ (∀ x : Fin 4, x.1 < 2 → D.1 x = true)) ∧
    (univ.filter fun D : Config ppSeq =>
        (∀ x : Fin 4, 2 ≤ x.1 → D.1 x = false) ∧ (∀ x : Fin 4, x.1 < 2 → D.1 x = true)).card = 1 ∧
    (∀ D D' : Config ppSeq, (∀ x : Fin 4, 2 ≤ x.1 → D.1 x = false) →
        (∀ x : Fin 4, x.1 < 2 → D'.1 x = true) → sub D.1 D'.1 = true) ∧
    Fintype.card (Config ppSeq) = 7 ∧ Fintype.card (Config parII) = 4 := by decide

/-! ### A2d: the antichain division under composition -/

/-- minimal positions -/
def minB {γ : Type} [Fintype γ] (lt : γ → γ → Bool) (x : γ) : Bool := decide (∀ y, lt y x = false)

/-- outer `I ∥ I`, blocks `I ; I`: `(I ∥ I) ∘ (I ; I)` -/
def compPP : (Σ _ : Fin 2, Fin 2) → (Σ _ : Fin 2, Fin 2) → Bool :=
  lexR (fun _ _ => false) fun _ x y => decide (x < y)

/-- outer `I ; I`, first block empty: `(I ; I) ∘ (∅, I ∥ I)` -/
def blkSize (i : Fin 2) : ℕ := if i = 0 then 0 else 2
def compEmpty : (Σ i : Fin 2, Fin (blkSize i)) → (Σ i : Fin 2, Fin (blkSize i)) → Bool :=
  lexR (fun i j => decide (i < j)) fun _ _ _ => false

/-- **`min (p ∘ q)` is the composite of the minima** with nonempty blocks; with an empty block
below, the next block's minima become minimal although the outer position is not -/
theorem min_comp :
    (∀ x : Σ _ : Fin 2, Fin 2, minB compPP x =
        (minB (fun _ _ : Fin 2 => false) x.1 && minB (fun a b : Fin 2 => decide (a < b)) x.2)) ∧
    (∃ x : Σ i : Fin 2, Fin (blkSize i), minB compEmpty x = true ∧
        minB (fun i j : Fin 2 => decide (i < j)) x.1 = false) := by
  refine ⟨by decide, ⟨⟨1, ⟨0, by decide⟩⟩, by decide, by decide⟩⟩

end Hopfkin.Dissect.Lattice
