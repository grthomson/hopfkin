import Hopfkin.Dissect.Birkhoff

namespace Hopfkin.Dissect
variable {α : Type} {lt : α → α → Bool}

/-- Finished, started but unfinished, and untouched, in that order. -/
def pieces (D I : α → Bool) (x : α) : Prog :=
  if D x then .done else if I x then .active else .pending

/-- The antichain condition concerns precisely the difference I \\ D. -/
def CutPair (lt : α → α → Bool) (D I : α → Bool) : Prop :=
  DownClosed lt D ∧ DownClosed lt I ∧
    ∀ x y, D x = false → I x = true → D y = false → I y = true → lt x y = false

theorem cell_three_pieces {D I : α → Bool} (h : ∀ x, D x = true → I x = true) :
    IsCell lt (pieces D I) ↔ CutPair lt D I := by
  have done (x) : pieces D I x = .done ↔ D x = true := by
    cases hd : D x <;> cases hi : I x <;> simp [pieces, hd, hi]
  have started (x) : pieces D I x ≠ .pending ↔ I x = true := by
    cases hd : D x
    · cases hi : I x <;> simp [pieces, hd, hi]
    · simp [pieces, hd, h x hd]
  constructor
  · intro hc
    have below (x y) (e : lt x y = true) (hy : I y = true) :=
      (done x).mp (hc x y e ((started y).mpr hy))
    refine ⟨fun x y e hy => below x y e (h y hy), fun x y e hy => h x (below x y e hy), ?_⟩
    intro x y dx ix dy iy
    exact Cell.antichain (⟨_, hc⟩ : Cell lt) (x := x) (y := y)
      (by simp [pieces, dx, ix]) (by simp [pieces, dy, iy])
  · rintro ⟨hd, hi, ha⟩ x y e hy
    apply (done x).mpr
    have iy := (started y).mp hy
    cases dy : D y
    · cases dx : D x
      · exact absurd e (by simp [ha x y dx (hi x y e iy) dy iy])
      · rfl
    · exact hd x y e dy

theorem three_pieces [Fintype α] [DecidableEq α] (hs : IsStrict lt)
    {D I : α → Bool} (h : ∀ x, D x = true → I x = true) :
    Reach lt (fun _ => false) allPending (pieces D I) ↔ CutPair lt D I :=
  (reach_iff_cell hs).trans (cell_three_pieces h)

/-- Every label has a unique nested presentation. -/
theorem pieces_unique (c : α → Prog) :
    ∃! p : (α → Bool) × (α → Bool), (∀ x, p.1 x = true → p.2 x = true) ∧
      pieces p.1 p.2 = c := by
  refine ⟨(fun x => decide (c x = .done), fun x => decide (c x ≠ .pending)), ?_, ?_⟩
  · constructor
    · intro x; simp; intro h; simp [h]
    · funext x; cases h : c x <;> simp [pieces,h]
  · rintro ⟨D,I⟩ ⟨hn,rfl⟩
    apply Prod.ext <;> funext x <;> have h := hn x <;>
      cases hd : D x <;> cases hi : I x <;> simp [pieces, hd, hi] at h ⊢

end Hopfkin.Dissect
