-- M5 scratch: the future directed container on configurations.
-- Positions of the residual P∖D are exactly the configurations above D, via D ⊕ D' = D ∪ D'.
import Hopfkin.Dissect.Poset

namespace Hopfkin.Dissect.M5

variable {α : Type} {lt : α → α → Bool}

/-- the residual order on the undone positions -/
def Res (D : Config lt) : Type := {x : α // D.1 x = false}
def ltRes (D : Config lt) (x y : Res D) : Bool := lt x.1 y.1

/-- `D ⊕ D'` -/
def plus (D : Config lt) (E : Config (ltRes D)) : Config lt :=
  ⟨fun x => if h : D.1 x = false then E.1 ⟨x, h⟩ else true, fun x y hxy hy => by
    simp only at hy ⊢
    by_cases hx : D.1 x = false
    · rw [dif_pos hx]
      by_cases hyD : D.1 y = false
      · rw [dif_pos hyD] at hy; exact E.2 ⟨x, hx⟩ ⟨y, hyD⟩ hxy hy
      · exact absurd (D.2 x y hxy (by simpa using hyD)) (by simp [hx])
    · rw [dif_neg hx]⟩

/-- the residual restriction of `E ⊇ D` -/
def minus (D : Config lt) (E : {E : Config lt // ∀ x, D.1 x = true → E.1 x = true}) :
    Config (ltRes D) :=
  ⟨fun x => E.1.1 x.1, fun x y hxy hy => E.1.2 x.1 y.1 hxy hy⟩

/-- **positions of P∖D = configurations above D** -/
def futureEquiv (D : Config lt) :
    Config (ltRes D) ≃ {E : Config lt // ∀ x, D.1 x = true → E.1 x = true} where
  toFun E := ⟨plus D E, fun x hx => by simp [plus, hx]⟩
  invFun E := minus D E
  left_inv E := Subtype.ext (funext fun x => by simp [minus, plus, x.2])
  right_inv E := Subtype.ext (Subtype.ext (funext fun x => by
    by_cases hx : D.1 x = false
    · simp [plus, minus, hx]
    · have := E.2 x (by simpa using hx); simp [plus, hx, this]))

/-- the root of the residual is `∅`, and `D ⊕ ∅ = D` -/
def emptyC (D : Config lt) : Config (ltRes D) := ⟨fun _ => false, fun _ _ _ h => h⟩

theorem plus_empty (D : Config lt) : plus D (emptyC D) = D :=
  Subtype.ext (funext fun x => by
    by_cases hx : D.1 x = false
    · simp [plus, emptyC, hx]
    · simp [plus, hx])

/-- `∅ ⊕ E = E` (residual of `∅` identified with the whole order) -/
def emptyP : Config lt := ⟨fun _ => false, fun _ _ _ h => h⟩

theorem empty_plus (E : Config (ltRes (emptyP (lt := lt)))) (x : α) :
    (plus emptyP E).1 x = E.1 ⟨x, rfl⟩ := by simp [plus, emptyP]

/-- associativity, pointwise: `(D ⊕ E) ⊕ F = D ⊕ (E ⊕ F)`, both are `D ∪ E ∪ F` -/
theorem plus_assoc (D : Config lt) (E : Config (ltRes D))
    (F : Config (ltRes (plus D E))) (x : α) :
    (plus (plus D E) F).1 x = true ↔
      (D.1 x = true ∨ (∃ h : D.1 x = false, E.1 ⟨x, h⟩ = true) ∨
        ∃ h : (plus D E).1 x = false, F.1 ⟨x, h⟩ = true) := by
  by_cases hD : D.1 x = false
  · by_cases hE : E.1 ⟨x, hD⟩ = false
    · have hp : (plus D E).1 x = false := by simp [plus, hD, hE]
      simp [plus, hD, hE]
    · simp [plus, hD] at hE ⊢; simp [hE]
  · simp at hD; simp [plus, hD]

end Hopfkin.Dissect.M5
