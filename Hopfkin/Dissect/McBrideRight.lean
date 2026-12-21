-- P17, sequential specialisation (operational half). McBride's `right` on our dissections: finish
-- the focus (`plugD`), then start the next enabled position. Under trichotomy, McBride's
-- requirement on positions (POPL 2008, §8), the start is forced: an enabled position exists
-- unless everything is done, and it is unique. So the two machine moves compose to a function.
-- The type half is `dissSeq`/`dissPar` (Poset.lean), `cellDiss` (Cell.lean) and `oneEquiv`
-- (RecursiveStack.lean).
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.Subst

namespace Hopfkin.Dissect

variable {α : Type} {lt : α → α → Bool}

/-- McBride's trichotomy: distinct positions are comparable -/
def Trichotomous (lt : α → α → Bool) : Prop :=
  ∀ x y, x ≠ y → lt x y = true ∨ lt y x = true

/-- Under trichotomy a progress state has at most one enabled position. -/
theorem enabled_unique (ht : Trichotomous lt) {D : α → Bool} {f g : α}
    (hf : Enabled lt D f) (hg : Enabled lt D g) : f = g := by
  by_contra hne
  rcases ht f g hne with h | h
  · have := hg.2 f h; simp [hf.1] at this
  · have := hf.2 g h; simp [hg.1] at this

/-- In a finite strict order, a progress state with a pending position has an enabled one. -/
theorem exists_enabled [Finite α] (hs : IsStrict lt) {D : α → Bool} (hne : ∃ x, D x = false) :
    ∃ f, Enabled lt D f := by
  let r : α → α → Prop := fun x y => lt x y = true
  haveI : IsTrans α r := ⟨fun x y z h₁ h₂ => hs.2 x y z h₁ h₂⟩
  haveI : Std.Irrefl r := ⟨fun x h => by simp [r, hs.1 x] at h⟩
  obtain ⟨m, hm, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min {x | D x = false} hne
  refine ⟨m, hm, fun x hx => ?_⟩
  by_contra h
  exact hmin x (Bool.eq_false_iff.2 h) hx

/-- Without trichotomy the start can be a choice: two distinct enabled positions. -/
theorem not_trichotomous_of_two_enabled {D : α → Bool} {f g : α} (hf : Enabled lt D f)
    (hg : Enabled lt D g) (hfg : f ≠ g) : ¬ Trichotomous lt :=
  fun ht => hfg (enabled_unique ht hf hg)

variable [DecidableEq α]

/-- McBride's `plug`, as the finish move: the focus joins the done set. -/
def plugD (d : Diss lt) : Config lt :=
  ⟨fun x => d.1.1 x || decide (x = d.1.2), fun x y hxy hy => by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hy ⊢
    rcases hy with hy | rfl
    · exact Or.inl (d.2.1 x y hxy hy)
    · exact Or.inl (d.2.2.2 x hxy)⟩

/-- **McBride's `right` is a function.** After the finish move, either everything is done
(McBride's `Right`: the whole structure of results), or exactly one dissection has that done
set (McBride's `Left`: the next focus). -/
theorem right_spec [Finite α] (hs : IsStrict lt) (ht : Trichotomous lt) (d : Diss lt) :
    (∀ x, (plugD d).1 x = true) ∨ ∃! e : Diss lt, e.1.1 = (plugD d).1 := by
  by_cases h : ∀ x, (plugD d).1 x = true
  · exact .inl h
  · push_neg at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨f, hf⟩ := exists_enabled hs (D := (plugD d).1) ⟨x, Bool.eq_false_iff.2 hx⟩
    refine .inr ⟨⟨((plugD d).1, f), (plugD d).2, hf⟩, rfl, fun e he => ?_⟩
    have he2 : Enabled lt (plugD d).1 e.1.2 := he ▸ e.2.2
    exact Subtype.ext (Prod.ext he (enabled_unique ht he2 hf))

end Hopfkin.Dissect
