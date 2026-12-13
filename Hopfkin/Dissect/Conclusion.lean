-- P17 revision, the conclusion max(P) and the dual of antichain division (`Division.lean` on the
-- opposite order).
--   * `cellMax`: in a cell with nothing pending, every active position is maximal;
--   * `actMax`: the cell with exactly the maximal positions active and the rest done; it is the
--     least cell with nothing pending (`actMax_le`), the last step before completion;
--   * `maxB_lex`, `maxLex`: max(p∘q) = Σ_{e ∈ max p} max q_e, for nonempty blocks.
import Hopfkin.Dissect.Division
import Hopfkin.Dissect.Machine

namespace Hopfkin.Dissect

variable {γ : Type} [Fintype γ] {lt : γ → γ → Bool}

/-- maximal positions: the conclusion -/
def maxB {γ : Type} [Fintype γ] (lt : γ → γ → Bool) (x : γ) : Bool := decide (∀ y, lt x y = false)

/-- **in a cell with nothing pending, the active positions are maximal** -/
theorem cellMax (c : Cell lt) (hc : ∀ x, c.1 x ≠ .pending) {x : γ} (hx : c.1 x = .active) :
    maxB lt x = true :=
  decide_eq_true fun y => Bool.eq_false_iff.2 fun h => by
    have := c.2 x y h (hc y); rw [hx] at this; cases this

/-- the cell with exactly the maximal positions active and the rest done -/
def actMax (lt : γ → γ → Bool) : Cell lt :=
  ⟨fun x => if maxB lt x then .active else .done, fun x y h _ => by
    have : maxB lt x = false := decide_eq_false fun hall => by rw [hall y] at h; cases h
    simp [this]⟩

/-- `actMax` has nothing pending, and lies below every cell with nothing pending -/
theorem actMax_le (c : Cell lt) (hc : ∀ x, c.1 x ≠ .pending) (x : γ) :
    ((actMax lt).1 x).rank ≤ (c.1 x).rank := by
  simp only [actMax]
  cases hm : maxB lt x
  · have : c.1 x = .done := by
      cases h : c.1 x
      · rfl
      · rw [cellMax c hc h] at hm; cases hm
      · exact absurd h (hc x)
    simp [this]
  · cases h : c.1 x
    · simp [Prog.rank]
    · simp [Prog.rank]
    · exact absurd h (hc x)

/-! ### Chain rule for conclusions -/

variable {α : Type} {β : α → Type} [DecidableEq α] [Fintype α] [∀ i, Fintype (β i)]
  {lp : α → α → Bool} {lq : ∀ i, β i → β i → Bool}

/-- **chain rule, pointwise**: a position of `p ∘ q` is maximal iff its block is maximal in `p`
and it is maximal in its block (blocks nonempty, `p` irreflexive) -/
theorem maxB_lex (hp : ∀ i, lp i i = false) (hne : ∀ i, Nonempty (β i)) (i : α) (x : β i) :
    maxB (lexR lp lq) ⟨i, x⟩ = (maxB lp i && maxB (lq i) x) := by
  apply Bool.eq_iff_iff.2
  simp only [maxB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun y => by have := h ⟨i, y⟩; rwa [lexR_same, hp, Bool.false_or] at this⟩
    by_cases e : j = i
    · subst e; exact hp j
    · obtain ⟨y⟩ := hne j; have := h ⟨j, y⟩; rwa [lexR_diff (Ne.symm e)] at this
  · rintro ⟨h₁, h₂⟩ ⟨j, y⟩
    by_cases e : j = i
    · subst e; rw [lexR_same, hp, h₂]; rfl
    · rw [lexR_diff (Ne.symm e), h₁]

/-- **chain rule**: max(p∘q) = Σ_{e ∈ max p} max q_e -/
def maxLex (hp : ∀ i, lp i i = false) (hne : ∀ i, Nonempty (β i)) :
    {u : Σ i, β i // maxB (lexR lp lq) u = true} ≃
      Σ e : {i // maxB lp i = true}, {x // maxB (lq e.1) x = true} where
  toFun u := ⟨⟨u.1.1, by have := u.2; rw [maxB_lex hp hne, Bool.and_eq_true] at this; exact this.1⟩,
    ⟨u.1.2, by have := u.2; rw [maxB_lex hp hne, Bool.and_eq_true] at this; exact this.2⟩⟩
  invFun v := ⟨⟨v.1.1, v.2.1⟩, by rw [maxB_lex hp hne, v.1.2, v.2.2]; rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Hopfkin.Dissect
