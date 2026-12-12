/-
S2 scratch: the 2+2 straightening step behind "ker Φ_ST is spanned by 2+2 relations".

For any finite set S of maps f : α → β (e.g. the bijections onto an order K), write
`Pres R K f` for "f carries every R-pair to a K-pair". If K satisfies the interval-order
axiom (K x y → K z w → K x w ∨ K z y) and P a b, P c d, then

  #{f ∈ S | Pres P} + #{f ∈ S | Pres P[a<d, c<b]} = #{f ∈ S | Pres P[a<d]} + #{f ∈ S | Pres P[c<b]}.

Taking S = bijections, K an interval order and orders up to transitive closure (preserving a
relation into a transitive K is the same as preserving its transitive closure), this is
ext(P,K) - ext(P[a<d],K) - ext(P[c<b],K) + ext(P[a<d,c<b],K) = 0.
The same proof with the weak-order axiom (K x y → K x z ∨ K z y) gives the 1+2 relation, and
with totality (x ≠ y → K x y ∨ K y x) the 1+1 relation.
-/
import Mathlib.Data.Finset.Card

open Classical

namespace S2

variable {α β : Type*}

/-- `f` carries every `R`-pair to a `K`-pair. -/
def Pres (R : α → α → Prop) (K : β → β → Prop) (f : α → β) : Prop :=
  ∀ x y, R x y → K (f x) (f y)

/-- `R` with the pair `(u, v)` added (no transitive closure needed). -/
def addRel (R : α → α → Prop) (u v : α) : α → α → Prop :=
  fun x y => R x y ∨ (x = u ∧ y = v)

theorem pres_add {R : α → α → Prop} {K : β → β → Prop} {f : α → β} {u v : α} :
    Pres (addRel R u v) K f ↔ Pres R K f ∧ K (f u) (f v) := by
  constructor
  · intro h
    exact ⟨fun x y hxy => h x y (Or.inl hxy), h u v (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨h, huv⟩ x y (hxy | ⟨rfl, rfl⟩)
    · exact h x y hxy
    · exact huv

/-- The 2+2 straightening identity for an interval-order target. -/
theorem straighten22 (S : Finset (α → β)) (P : α → α → Prop) (K : β → β → Prop)
    (hK : ∀ x y z w, K x y → K z w → K x w ∨ K z y)
    {a b c d : α} (hab : P a b) (hcd : P c d) :
    (S.filter (Pres P K)).card + (S.filter (Pres (addRel (addRel P a d) c b) K)).card =
      (S.filter (Pres (addRel P a d) K)).card + (S.filter (Pres (addRel P c b) K)).card := by
  have hU : S.filter (Pres (addRel P a d) K) ∪ S.filter (Pres (addRel P c b) K) =
      S.filter (Pres P K) := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, pres_add]
    constructor
    · rintro (⟨hf, h, _⟩ | ⟨hf, h, _⟩) <;> exact ⟨hf, h⟩
    · rintro ⟨hf, h⟩
      rcases hK _ _ _ _ (h a b hab) (h c d hcd) with h1 | h1
      · exact Or.inl ⟨hf, h, h1⟩
      · exact Or.inr ⟨hf, h, h1⟩
  have hI : S.filter (Pres (addRel P a d) K) ∩ S.filter (Pres (addRel P c b) K) =
      S.filter (Pres (addRel (addRel P a d) c b) K) := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_filter, pres_add]
    constructor
    · rintro ⟨⟨hf, h, h1⟩, ⟨_, _, h2⟩⟩
      exact ⟨hf, ⟨h, h1⟩, h2⟩
    · rintro ⟨hf, ⟨h, h1⟩, h2⟩
      exact ⟨⟨hf, h, h1⟩, ⟨hf, h, h2⟩⟩
  rw [← hU, ← hI, Finset.card_union_add_card_inter]

/-- The 1+2 straightening identity for a weak-order target (steps). -/
theorem straighten12 (S : Finset (α → β)) (P : α → α → Prop) (K : β → β → Prop)
    (hK : ∀ x y z, K x y → K x z ∨ K z y)
    {a b c : α} (hab : P a b) :
    (S.filter (Pres P K)).card + (S.filter (Pres (addRel (addRel P a c) c b) K)).card =
      (S.filter (Pres (addRel P a c) K)).card + (S.filter (Pres (addRel P c b) K)).card := by
  have hU : S.filter (Pres (addRel P a c) K) ∪ S.filter (Pres (addRel P c b) K) =
      S.filter (Pres P K) := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, pres_add]
    constructor
    · rintro (⟨hf, h, _⟩ | ⟨hf, h, _⟩) <;> exact ⟨hf, h⟩
    · rintro ⟨hf, h⟩
      rcases hK _ _ (f c) (h a b hab) with h1 | h1
      · exact Or.inl ⟨hf, h, h1⟩
      · exact Or.inr ⟨hf, h, h1⟩
  have hI : S.filter (Pres (addRel P a c) K) ∩ S.filter (Pres (addRel P c b) K) =
      S.filter (Pres (addRel (addRel P a c) c b) K) := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_filter, pres_add]
    constructor
    · rintro ⟨⟨hf, h, h1⟩, ⟨_, _, h2⟩⟩
      exact ⟨hf, ⟨h, h1⟩, h2⟩
    · rintro ⟨hf, ⟨h, h1⟩, h2⟩
      exact ⟨⟨hf, h, h1⟩, ⟨hf, h, h2⟩⟩
  rw [← hU, ← hI, Finset.card_union_add_card_inter]

end S2

#print axioms S2.straighten22
#print axioms S2.straighten12
