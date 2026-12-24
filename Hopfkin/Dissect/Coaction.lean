-- P17: the coaction law on saved states (`eq:coaction`). Fix an input and an algebra, with
-- strict shape orders. Resuming the state at a cut `C` of the split order to a state `y`, and
-- then resuming `y` to a state `z`, gives nested cuts `C ≤ cut y ≤ cut z`. Every such pair of
-- cuts arises from exactly one such pair of states (`resumeTwice`). Pausing a paused
-- computation is therefore one pause with two cuts, which is `(m/D)/E = m/(D ∪ E)` and the
-- indexing behind `(Δ ⊗ id)ρ = (id ⊗ ρ)ρ`. The proof rests on `exact_runs`: the reachable states
-- correspond to the cuts, and reachability is inclusion.
import Hopfkin.Dissect.ExactRuns

namespace Hopfkin.Dissect.OBif

open Relation

variable {F : OBif} {A B : Type} (φ : F.Obj A B → B) (v : F.Mu A)
  (hF : ∀ s, IsStrict (F.lt s))

/-- the reachable states of one input -/
abbrev Reached : Type := {x // ReflTransGen (Step φ) (.pend v) x}

/-- inclusion of cuts of the split order -/
def CutLe (D I : Config (splitR (dep v))) : Prop := ∀ u, D.val u = true → I.val u = true

/-- **Coaction law** (`eq:coaction`): two successive resumptions from the state at a cut `C`
correspond to the pairs of nested cuts above `C`. -/
noncomputable def resumeTwice (C : Config (splitR (dep v))) :
    {p : Reached φ v × Reached φ v //
        ReflTransGen (Step φ) (cutStates φ v hF C).val p.1.val ∧
          ReflTransGen (Step φ) p.1.val p.2.val} ≃
      {p : Config (splitR (dep v)) × Config (splitR (dep v)) //
        CutLe v C p.1 ∧ CutLe v p.1 p.2} where
  toFun p := ⟨((cutStates φ v hF).symm p.1.1, (cutStates φ v hF).symm p.1.2), by
    obtain ⟨⟨y, z⟩, h1, h2⟩ := p
    constructor
    · refine (exact_runs (φ := φ) (v := v) (hF := hF) _ _).mp ?_
      simpa using h1
    · refine (exact_runs (φ := φ) (v := v) (hF := hF) _ _).mp ?_
      simpa using h2⟩
  invFun p := ⟨(cutStates φ v hF p.1.1, cutStates φ v hF p.1.2),
    (exact_runs (φ := φ) (v := v) (hF := hF) _ _).mpr p.2.1,
    (exact_runs (φ := φ) (v := v) (hF := hF) _ _).mpr p.2.2⟩
  left_inv p := by
    obtain ⟨⟨y, z⟩, h⟩ := p
    simp
  right_inv p := by
    obtain ⟨⟨D, I⟩, h⟩ := p
    simp

end Hopfkin.Dissect.OBif
