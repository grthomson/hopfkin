/- The strict P-partition equality is a bijection on every fibre.
Use a common alphabet with a spare colour for the optional final root. -/
import Hopfkin.Dissect.RefinementCounts
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace Hopfkin.Dissect.Refinement

abbrev Rounds := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8

def colours : Rounds → List (Fin 8)
  | (a,b,c,d,e,f,g) => [a,b,c,d,e,f,g]

/-- False selects P, true selects Q. The common edge ag is redundant in Q. -/
def legal (side : Bool) : Rounds → Prop
  | (a,b,c,d,e,f,g) =>
    a < c ∧ a < d ∧ b < e ∧ d < f ∧ b < f ∧ a < g ∧ e < g ∧
    (if side then c < g else c < f)

def switch : Rounds → Rounds
  | (a,b,c,d,e,f,g) =>
    if c < f ∧ c < g then (a,b,c,d,e,f,g) else (b,a,c,e,d,g,f)

theorem involutive (x : Rounds) : switch (switch x) = x := by
  obtain ⟨a,b,c,d,e,f,g⟩ := x
  simp only [switch]
  split
  · rfl
  · simp only
    split <;> first | rfl | omega

theorem exchange (s : Bool) (x : Rounds) (h : legal s x) : legal (!s) (switch x) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := x
  cases s <;> simp only [legal,switch,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_false,if_true] at * <;> split <;> simp <;> omega

theorem same_rounds (x : Rounds) : (colours (switch x)).Perm (colours x) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := x
  simp only [switch]
  split
  · exact .refl _
  · exact (List.Perm.swap a b _).trans (.cons _ (.cons _ (.cons _
      ((List.Perm.swap d e _).trans (.cons _ (.cons _ (List.Perm.swap f g [])))))))

/-- Fibres are indexed by round multisets. Consecutive colours with
multiplicities α give the strict profile coefficient for α. -/
abbrev Fibre (s : Bool) (w : List (Fin 8)) :=
  {x : Rounds // legal s x ∧ (colours x).Perm w}

def transport (s : Bool) {w} (x : Fibre s w) : Fibre (!s) w :=
  ⟨switch x.1, exchange s _ x.2.1, (same_rounds _).trans x.2.2⟩

def bijection (w) : Fibre false w ≃ Fibre true w where
  toFun := transport false
  invFun := transport true
  left_inv x := Subtype.ext (involutive x.1)
  right_inv x := Subtype.ext (involutive x.1)

noncomputable def gamma (s : Bool) (w : List (Fin 8)) : Nat := by
  classical
  exact Fintype.card (Fibre s w)

theorem gamma_eq : gamma false = gamma true := by
  classical
  funext w
  exact Fintype.card_congr (bijection w)

def order (s : Bool) := if s then Q else P

/-- Any postprocessing of the complete coefficient vector, in particular
deletion of profiles above any capacity, fails on these two inputs. -/
theorem no_recovery {Z : Type} (collect : (List (Fin 8) → Nat) → Z) :
    ¬ ∃ r : Z → Nat, ∀ s, r (collect (gamma s)) = extensions (split (order s)) := by
  rintro ⟨r,h⟩
  have e := (h false).symm.trans ((congrArg (fun g => r (collect g)) gamma_eq).trans (h true))
  change extensions (split P) = extensions (split Q) at e
  rw [separated.1,separated.2] at e
  contradiction

end Hopfkin.Dissect.Refinement
