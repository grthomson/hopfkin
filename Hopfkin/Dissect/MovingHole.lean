import Mathlib.CategoryTheory.Groupoid

/-!
# Integrating a type of contexts by moving the hole

A movable hole on a container is a groupoid on its shapes. The positions of a shape `s`, together
with the hole, are the arrows out of `s`, and the identity is the hole.
-/

namespace Hopfkin.MovingHole

open CategoryTheory

universe u v w
variable (S : Type u) [Groupoid.{v} S]

/-- Arrows out of `s`: the hole (the identity) and the other positions. -/
abbrev Out (s : S) := Σ t : S, (s ⟶ t)

/-- The hole. -/
def hole (s : S) : Out S s := ⟨s, 𝟙 s⟩

variable {S}

/-- Moving the hole along `g` renames the positions. -/
def pre {s t : S} (g : s ⟶ t) (h : Out S t) : Out S s := ⟨h.1, g ≫ h.2⟩

theorem pre_injective {s t : S} (g : s ⟶ t) : Function.Injective (pre g) := by
  rintro ⟨a, h⟩ ⟨b, k⟩ e
  obtain rfl : a = b := congrArg Sigma.fst e
  have e' : g ≫ h = g ≫ k := eq_of_heq (Sigma.mk.inj e).2
  rw [(cancel_epi g).1 e']

@[simp] theorem pre_id {s : S} (h : Out S s) : pre (𝟙 s) h = h := by simp [pre]

@[simp] theorem pre_pre {s t r : S} (g : s ⟶ t) (k : t ⟶ r) (h : Out S r) :
    pre g (pre k h) = pre (g ≫ k) h := by simp [pre]

variable (S)

/-- The contexts `H(X)`: a shape, with a value at each position other than the hole. -/
abbrev Contexts (X : Type w) := Σ s : S, ({q : Out S s // q ≠ hole S s} → X)

/-- A filled structure with one value removed, before identifying moves. -/
abbrev PreHole (X : Type w) := Σ s : S, Σ p : Out S s, ({q : Out S s // q ≠ p} → X)

variable {S}

/-- Two such structures agree up to a move of the hole. -/
def Rel {X : Type w} (a b : PreHole S X) : Prop :=
  ∃ (g : a.1 ⟶ b.1) (hp : pre g b.2.1 = a.2.1),
    ∀ q, b.2.2 q = a.2.2 ⟨pre g q.1, fun e => q.2 (pre_injective g (e.trans hp.symm))⟩

theorem rel_equivalence {X : Type w} : Equivalence (Rel (S := S) (X := X)) where
  refl a := ⟨𝟙 _, pre_id _, fun q => congrArg a.2.2 (Subtype.ext (pre_id q.1).symm)⟩
  symm := by
    rintro ⟨s, p, v⟩ ⟨t, p', w⟩ ⟨g, hp, hv⟩
    refine ⟨Groupoid.inv g, ?_, fun q => ?_⟩
    · dsimp only at hp ⊢
      rw [← hp]; simp
    · dsimp only at hp hv ⊢
      rw [hv]; congr 1; exact Subtype.ext (by simp)
  trans := by
    rintro ⟨s, p, v⟩ ⟨t, p', w⟩ ⟨r, p'', x⟩ ⟨g, hp, hv⟩ ⟨k, hp', hw⟩
    refine ⟨g ≫ k, ?_, fun q => ?_⟩
    · dsimp only at hp hp' ⊢
      rw [← pre_pre, hp', hp]
    · dsimp only at hv hw ⊢
      rw [hw, hv]; congr 1; exact Subtype.ext (by simp)

variable (S)

/-- The one-hole contexts of the integral. -/
def HoleContexts (X : Type w) := Quotient (⟨Rel, rel_equivalence⟩ : Setoid (PreHole S X))

variable {S}

/-- A context is a structure whose missing place is the hole. -/
def toHole {X : Type w} (c : Contexts S X) : HoleContexts S X :=
  Quotient.mk _ ⟨c.1, hole S c.1, c.2⟩

theorem toHole_bijective {X : Type w} : Function.Bijective (toHole (S := S) (X := X)) := by
  constructor
  · rintro ⟨s, v⟩ ⟨t, w⟩ e
    obtain ⟨g, hp, hv⟩ := Quotient.exact e
    dsimp only at g hp hv
    obtain rfl : t = s := congrArg Sigma.fst hp
    have hg : g = 𝟙 t := by simpa [pre, hole] using hp
    subst hg
    congr 1
    funext q
    rw [hv]; congr 1; exact Subtype.ext (pre_id _).symm
  · intro c
    induction c using Quotient.inductionOn with
    | h a =>
      obtain ⟨s, ⟨t, p⟩, v⟩ := a
      have hp : pre p (hole S t) = ⟨t, p⟩ := by simp [pre, hole]
      refine ⟨⟨t, fun q => v ⟨pre p q.1, fun e => q.2 (pre_injective p (e.trans hp.symm))⟩⟩, ?_⟩
      exact Quotient.sound (rel_equivalence.symm ⟨p, hp, fun _ => rfl⟩)

/-- Differentiating the integral gives back the type of contexts. -/
noncomputable def derivativeIntegral (X : Type w) : Contexts S X ≃ HoleContexts S X :=
  Equiv.ofBijective toHole toHole_bijective

/-- Apply a function to every value of a context of the integral. -/
def HoleContexts.map {X Y : Type w} (f : X → Y) : HoleContexts S X → HoleContexts S Y :=
  Quotient.lift (fun a => Quotient.mk _ (⟨a.1, a.2.1, f ∘ a.2.2⟩ : PreHole S Y)) (by
    intro a b r
    obtain ⟨g, hp, hv⟩ : Rel a b := r
    exact Quotient.sound (show Rel _ _ from ⟨g, hp, fun q => congrArg f (hv q)⟩))

/-- The isomorphism is natural in the values. -/
theorem toHole_natural {X Y : Type w} (f : X → Y) (c : Contexts S X) :
    toHole (⟨c.1, f ∘ c.2⟩ : Contexts S Y) = (toHole c).map f := rfl

end Hopfkin.MovingHole
