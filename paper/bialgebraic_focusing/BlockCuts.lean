/-
Companion to "From coassociativity to focusing".
Check from the existing hopfkin checkout with
  lake env lean ../nonmonlogics/nonmonlogic/bialgebraic_focusing/BlockCuts.lean
This file is outside both library import spines.
-/
import Hopfkin.Dissect.Comp

open Hopfkin.Dissect

namespace BialgebraicFocusing

variable {ι : Type} {V : ι → Type} [DecidableEq ι]
variable {p : ι → ι → Bool} {q : ∀ i, V i → V i → Bool}

/-- Keep every block whole when lifting an outer checkpoint. -/
def whole (q : ∀ i, V i → V i → Bool) (D : Config p) : Config (lexR p q) :=
  ⟨fun z => D.1 z.1, by
    rintro ⟨i,x⟩ ⟨j,y⟩ h hy
    by_cases e : i = j
    · subst j
      exact hy
    · rw [lexR_diff e] at h
      exact D.2 i j h hy⟩

theorem whole_injective (hne : ∀ i, Nonempty (V i)) :
    Function.Injective (whole (p := p) q) := by
  intro D F h
  apply Subtype.ext
  funext i
  obtain ⟨x⟩ := hne i
  exact congrArg (fun K : Config (lexR p q) => K.1 ⟨i,x⟩) h

/-- These are exactly the right-iterate witnesses not splitting a block. -/
theorem whole_iff (hne : ∀ i, Nonempty (V i)) (K : Config (lexR p q)) :
    (∃ D : Config p, whole q D = K) ↔
      ∀ i (x y : V i), K.1 ⟨i,x⟩ = K.1 ⟨i,y⟩ := by
  constructor
  · rintro ⟨D,rfl⟩ i x y
    rfl
  · intro uniform
    let s : ∀ i, V i := fun i => Classical.choice (hne i)
    have down : DownClosed p (fun i => K.1 ⟨i,s i⟩) := by
      intro i j h hy
      apply K.2 ⟨i,s i⟩ ⟨j,s j⟩ _ hy
      simp [lexR, h]
    refine ⟨⟨_,down⟩, ?_⟩
    apply Subtype.ext
    funext z
    exact uniform z.1 (s z.1) z.2

/-- A proper checkpoint inside a newly minimal block witnesses strictness.
    No size, linearisation or quotient by occurrence permutations is needed. -/
theorem extra_cut (i : ι) (hmin : ∀ j, p j i = false)
    (B : Config (q i)) (x y : V i) (hx : B.1 x = true) (hy : B.1 y = false) :
    ∃ K : Config (lexR p q), ∀ D : Config p, whole q D ≠ K := by
  let f : (Σ j, V j) → Bool := fun z =>
    if e : z.1 = i then B.1 (e ▸ z.2) else false
  have hf (z : V i) : f ⟨i,z⟩ = B.1 z := by simp [f]
  have down : DownClosed (lexR p q) f := by
    rintro ⟨j,u⟩ ⟨k,v⟩ h hv
    by_cases ek : k = i
    · subst k
      by_cases ej : j = i
      · subst j
        rw [lexR_same, hmin, Bool.false_or] at h
        rw [hf] at hv
        rw [hf]
        exact B.2 u v h hv
      · rw [lexR_diff ej, hmin] at h
        contradiction
    · simp [f, ek] at hv
  refine ⟨⟨f,down⟩, ?_⟩
  intro D h
  have e : f ⟨i,x⟩ = f ⟨i,y⟩ := by
    change (⟨f,down⟩ : Config (lexR p q)).1 ⟨i,x⟩ = (⟨f,down⟩ : Config (lexR p q)).1 ⟨i,y⟩
    rw [← h]
    rfl
  simp [hf, hx, hy] at e

end BialgebraicFocusing
