-- P16, R5: undo schedules of the caused events (kernel checks only; QSym is not mechanised).
-- An undo schedule assigns rounds; an event is undone no later than (weak) or strictly before
-- (strict) the events it depends on. The profile is the composition of round sizes, i.e. the
-- monomial `M_α` it contributes. Order polynomials stand in for the antipode identity.
import Mathlib.Data.Int.Basic

namespace Hopfkin

namespace Undo

/-- all assignments of rounds `< n` to `len` events -/
def assigns (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 => (assigns n len).flatMap fun l => (List.range n).map (· :: l)

/-- number of rounds used -/
def rounds (f : List Nat) : Nat := f.foldr max 0 + 1

/-- the rounds used form an initial segment `0 … k-1` -/
def onto (f : List Nat) : Bool := (List.range (rounds f)).all (· ∈ f)

/-- `lt x y`: event `y` depends on event `x`. Undo: `y` first. -/
def ok (strict : Bool) (lt : Nat → Nat → Bool) (f : List Nat) : Bool :=
  (List.range f.length).all fun x => (List.range f.length).all fun y =>
    !lt x y || (if strict then f.getD y 0 < f.getD x 0 else f.getD y 0 ≤ f.getD x 0)

/-- the profile of a schedule: round sizes -/
def profile (f : List Nat) : List Nat := (List.range (rounds f)).map fun j => f.count j

/-- `Ψ`: the profiles of all undo schedules of `n` events (a multiset of compositions) -/
def Ψ (strict : Bool) (n : Nat) (lt : Nat → Nat → Bool) : List (List Nat) :=
  ((assigns n n).filter fun f => onto f && ok strict lt f).map profile

def chain : Nat → Nat → Bool := fun x y => x == 0 && y == 1          -- a < b
def indep : Nat → Nat → Bool := fun _ _ => false                       -- {a}, {b}
def branch : Nat → Nat → Bool := fun x y => x == 0 && (y == 1 || y == 2)  -- a < b, a < c

/-- **Strict undo profiles** (expected): `M11`; `M2 + 2·M11`; `M21 + 2·M111`. -/
theorem strict_profiles :
    (Ψ true 2 chain).Perm [[1, 1]] ∧ (Ψ true 2 indep).Perm [[2], [1, 1], [1, 1]] ∧
      (Ψ true 3 branch).Perm [[2, 1], [1, 1, 1], [1, 1, 1]] := by decide

/-- weak undo profiles: a round may hold dependent events -/
theorem weak_profiles :
    (Ψ false 2 chain).Perm [[2], [1, 1]] ∧ (Ψ false 2 indep).Perm [[2], [1, 1], [1, 1]] ∧
      (Ψ false 3 branch).Perm [[3], [2, 1], [1, 2], [1, 2], [1, 1, 1], [1, 1, 1]] := by decide

/-- the binomial polynomial `x choose k` on integers -/
def binZ (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => binZ x k * (x - k) / (k + 1)

/-- the order polynomial of a profile: `Σ_α binom(x, ℓ(α))` (principal specialisation) -/
def Ω (ps : List (List Nat)) (x : Int) : Int := (ps.map fun α => binZ x α.length).sum

/-- **Reciprocity (order polynomials).** `Ω_strict(x) = (-1)^|P| Ω_weak(-x)` for the three cases,
at `x = 0 … 6` (both sides have degree `≤ 3`, so this fixes the polynomials; the polynomial
identity itself is not mechanised). -/
theorem reciprocity :
    (List.range 7).all (fun x : Nat =>
      Ω (Ψ true 2 chain) x == Ω (Ψ false 2 chain) (-x) &&
      Ω (Ψ true 2 indep) x == Ω (Ψ false 2 indep) (-x) &&
      Ω (Ψ true 3 branch) x == -Ω (Ψ false 3 branch) (-x)) = true := by decide

/-- **Undo profiles multiply across independent copies** (order polynomials): two independent
one-event copies give `Ω({a} ⊔ {b}) = Ω({a}) · Ω({b})`, strict and weak, at `x = 0 … 6`. -/
theorem multiplicative :
    (List.range 7).all (fun x : Nat =>
      Ω (Ψ true 2 indep) x == Ω (Ψ true 1 indep) x * Ω (Ψ true 1 indep) x &&
      Ω (Ψ false 2 indep) x == Ω (Ψ false 1 indep) x * Ω (Ψ false 1 indep) x) = true := by decide

end Undo

end Hopfkin
