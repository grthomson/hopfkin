/-
Δ11 A1 — the 2+2 square of cells (from the P17 hunt, card G4).

For an induced 2+2 `a < b`, `c < d` in `P`, write `P[a<d]` for `P` with `a < d` added
(`addLt`; its transitive closure when `lt` is transitive). Then
* `isCell_add`   : cells of `P[a<d]` = cells of `P` with the one new constraint `squareOk`;
* `square_union` : every cell of `P` is a cell of `P[a<d]` or of `P[c<b]` (only `a < b` is used);
* `square_inter` : cells of both are the cells of `P[a<d, c<b]`;
* `run_in_square`: a run (a chain of cells under `Ahead'`) lies wholly in `Cell P[a<d]` or wholly
  in `Cell P[c<b]` (uses `a < b` and `c < d`).
So `Cell P12 → Cell P1, Cell P2 → Cell P` is a pushout of cell sets. Interpretation, not proved
here: its linearisation `P − P[a<d] − P[c<b] + P[a<d, c<b]` is the 2+2 straightening relation of the
pointer-ST run series (hunt S2S8 II(B)). The colimit over interval extensions is plausibly implicit
in Fahrenberg–Johansen–Struth–Ziemiański 2021 (doi 10.1017/S0960129521000293).
-/
import Hopfkin.Dissect.Precubical

namespace Hopfkin.Dissect

variable {α : Type} [DecidableEq α]

/-- the relation `P[a<d]`: `x < y`, or `x ≤ a` and `d ≤ y` (its transitive closure when `lt` is) -/
def addLt (lt : α → α → Bool) (a d : α) (x y : α) : Bool :=
  lt x y || ((x == a || lt x a) && (d == y || lt d y))

/-- the one new constraint of `P[a<d]`: `d` started ⇒ `a` done -/
def squareOk (c : α → Prog) (a d : α) : Prop := c d ≠ .pending → c a = .done

theorem isCell_mono {lt : α → α → Bool} {a d : α} {c : α → Prog} (h : IsCell (addLt lt a d) c) :
    IsCell lt c := fun x y hxy hy => h x y (by simp [addLt, hxy]) hy

/-- **cells of `P[a<d]` = cells of `P` satisfying the one new constraint** -/
theorem isCell_add {lt : α → α → Bool} {a d : α} {c : α → Prog} :
    IsCell (addLt lt a d) c ↔ IsCell lt c ∧ squareOk c a d := by
  constructor
  · intro h; exact ⟨isCell_mono h, fun hd => h a d (by simp [addLt]) hd⟩
  · rintro ⟨h, ho⟩ x y hxy hy
    simp only [addLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hxy
    rcases hxy with hxy | ⟨hx, hdy⟩
    · exact h x y hxy hy
    · have hd : c d ≠ .pending := by
        rcases hdy with rfl | hdy
        · exact hy
        · rw [h d y hdy hy]; simp
      have ha := ho hd
      rcases hx with rfl | hx
      · exact ha
      · exact h x a hx (by rw [ha]; simp)

/-- **union**: every cell of `P` is a cell of `P[a<d]` or of `P[c<b]`; only `a < b` is used -/
theorem square_union {lt : α → α → Bool} {a b c' d : α} (hab : lt a b = true)
    {c : α → Prog} (h : IsCell lt c) : IsCell (addLt lt a d) c ∨ IsCell (addLt lt c' b) c := by
  by_cases h1 : squareOk c a d
  · exact .inl (isCell_add.2 ⟨h, h1⟩)
  · refine .inr (isCell_add.2 ⟨h, fun hb => ?_⟩)
    exact absurd (fun _ => h a b hab hb) h1

/-- **intersection**: cells of both are the cells of `P[a<d, c<b]` -/
theorem square_inter {lt : α → α → Bool} {a b c' d : α} {c : α → Prog} :
    (IsCell (addLt lt a d) c ∧ IsCell (addLt lt c' b) c) ↔
      IsCell (addLt (addLt lt a d) c' b) c := by
  simp only [isCell_add]
  tauto

omit [DecidableEq α] in
/-- **runs**: no two pointwise comparable cells violate the two constraints, one each -/
theorem square_run {lt : α → α → Bool} {a b c' d : α} (hab : lt a b = true) (hcd : lt c' d = true)
    {u v : α → Prog} (hu : IsCell lt u) (hv : IsCell lt v) (huv : Ahead' u v ∨ Ahead' v u) :
    ¬ (¬ squareOk u a d ∧ ¬ squareOk v c' b) := by
  rintro ⟨h1, h2⟩
  simp only [squareOk, Classical.not_imp] at h1 h2
  obtain ⟨hud, hua⟩ := h1
  obtain ⟨hvb, hvc⟩ := h2
  rcases huv with huv | hvu
  · have := huv c'
    rw [hu c' d hcd hud] at this
    apply hvc; cases hh : v c' <;> simp_all [Prog.rank]
  · have := hvu a
    rw [hv a b hab hvb] at this
    apply hua; cases hh : u a <;> simp_all [Prog.rank]

/-- **a run lies wholly in `Cell P[a<d]` or wholly in `Cell P[c<b]`** -/
theorem run_in_square {lt : α → α → Bool} {a b c' d : α} (hab : lt a b = true)
    (hcd : lt c' d = true) {l : List (α → Prog)} (hc : ∀ u ∈ l, IsCell lt u)
    (hl : l.Pairwise Ahead') :
    (∀ u ∈ l, IsCell (addLt lt a d) u) ∨ (∀ u ∈ l, IsCell (addLt lt c' b) u) := by
  by_contra hn
  push_neg at hn
  obtain ⟨⟨u, hul, hu⟩, ⟨v, hvl, hv⟩⟩ := hn
  rw [isCell_add] at hu hv
  have hu' : ¬ squareOk u a d := fun h => hu ⟨hc u hul, h⟩
  have hv' : ¬ squareOk v c' b := fun h => hv ⟨hc v hvl, h⟩
  exact square_run hab hcd (hc u hul) (hc v hvl)
    (pairwise_mem_or (fun _ _ => le_refl _) hl hul hvl) ⟨hu', hv'⟩

end Hopfkin.Dissect
