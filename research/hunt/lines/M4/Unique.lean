-- M4 scratch: the split of a resumable interpretation is determined by its operations (CK-style
-- uniqueness), and exists iff ker(den) ⊆ ker(Spl).
import Hopfkin.Dissect.FoldConverse

namespace Hopfkin.Dissect.M4

open Hopfkin.Dissect

universe u
variable {M : Type u}

/-- the same operations with another split relation -/
def withSplit (A : ResAlg M) (S : M → M → M → Prop) : ResAlg M := { A with split := S }

theorem fold_with (A : ResAlg M) (S) (u : SPTerm) : u.fold (withSplit A S) = u.fold A := by
  induction u <;> simp only [SPTerm.fold, *] <;> rfl

theorem den_with (A : ResAlg M) (S) (t : SP) (s : Shape t) : den (withSplit A S) t s = den A t s :=
  fold_with A S _

theorem img_with (A : ResAlg M) (S) (m : M) : Img (withSplit A S) m ↔ Img A m := by
  simp only [Img, fold_with]

theorem spl_with (A : ResAlg M) (S) (t : SP) (s : Shape t) (d p : M) :
    Spl (withSplit A S) t s d p ↔ Spl A t s d p := by
  simp only [Spl, fold_with]

/-- **uniqueness**: two split relations satisfying the laws agree on folded values -/
theorem split_unique (A : ResAlg M) (S₁ S₂ : M → M → M → Prop)
    (h₁ : Laws (withSplit A S₁) (Img (withSplit A S₁)))
    (h₂ : Laws (withSplit A S₂) (Img (withSplit A S₂)))
    {m : M} (hm : Img A m) (d p : M) : S₁ m d p ↔ S₂ m d p := by
  obtain ⟨t, s, rfl⟩ := img_den hm
  have e₁ := fold_split h₁ t s d p
  have e₂ := fold_split h₂ t s d p
  rw [den_with, spl_with] at e₁ e₂
  exact e₁.trans e₂.symm

/-- the canonical split: image of the syntactic splits -/
def canon (A : ResAlg M) (m d p : M) : Prop := ∃ (t : SP) (s : Shape t), m = den A t s ∧ Spl A t s d p

/-- the kernel condition: equal denotations have equal syntactic split sets -/
def KerCond (A : ResAlg M) : Prop :=
  ∀ (t : SP) (s : Shape t) (t' : SP) (s' : Shape t'), den A t s = den A t' s' →
    ∀ d p, Spl A t s d p ↔ Spl A t' s' d p

/-- **existence**: some split relation satisfies the laws iff the kernel condition holds; the
canonical split is then one -/
theorem exists_iff (A : ResAlg M) (hU : UnitLaws A (Img A)) :
    (∃ S, Laws (withSplit A S) (Img (withSplit A S))) ↔ KerCond A := by
  constructor
  · rintro ⟨S, hS⟩ t s t' s' he d p
    have e := fold_split hS t s d p
    have e' := fold_split hS t' s' d p
    rw [den_with, spl_with] at e e'
    rw [← e, ← e', he]
  · intro hK
    refine ⟨canon A, laws_of_resumable ?_ ?_⟩
    · intro t s d p
      rw [den_with, spl_with]
      constructor
      · rintro ⟨t', s', he, hs⟩; exact (hK t s t' s' he d p).2 hs
      · intro hs; exact ⟨t, s, rfl, hs⟩
    · have himg : Img (withSplit A (canon A)) = Img A := funext fun m => propext (img_with A _ m)
      rw [himg]
      exact { seq_unit_l := hU.seq_unit_l, seq_unit_r := hU.seq_unit_r, par_unit := hU.par_unit }

end Hopfkin.Dissect.M4
