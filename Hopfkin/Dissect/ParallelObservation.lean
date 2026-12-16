/- P17, §7.5. Coefficients of an observed coaction, computed by adding
weights with a common destination. Only the right distributive and unit
laws of the observation algebra are needed for an unchanged context.
Rows are finite. The context matrix has the idle coefficient 1. -/
import Init

namespace Hopfkin.Dissect.ParallelObservation

variable {R X Y U : Type} [OfNat R 0] [Add R] [Mul R]

/-- Sum the coefficients at y after sending each destination along f. -/
def coeff [DecidableEq Y] (f : X → Y) (y : Y) : List (X × R) → R
  | [] => 0
  | (t, a) :: rest => if f t = y then a + coeff f y rest else coeff f y rest

/-- At a fixed context transition u → v the tensor coaction multiplies
each work observation by the same element, the coefficient at v. -/
def alongside (r : R) (row : List (X × R)) : List (X × R) :=
  row.map fun p => (p.1, p.2 * r)

theorem coeff_alongside [DecidableEq Y]
    (zero_mul : ∀ r : R, 0 * r = 0)
    (add_mul : ∀ a b r : R, (a + b) * r = a * r + b * r)
    (f : X → Y) (y : Y) (r : R) (row : List (X × R)) :
    coeff f y (alongside r row) = coeff f y row * r := by
  induction row with
  | nil => exact (zero_mul r).symm
  | cons p rest ih =>
    obtain ⟨x, a⟩ := p
    change coeff f y ((x, a * r) :: alongside r rest) = _
    rw [coeff, coeff, ih]
    by_cases h : f x = y
    · rw [if_pos h, if_pos h, add_mul]
    · rw [if_neg h, if_neg h]

/-- The comparison at every destination (y,v) in an independent product
is equivalent to the comparison at y in the original system. -/
theorem parallel_iff [OfNat R 1] [DecidableEq Y] [Nonempty U]
    (zero_mul : ∀ r : R, 0 * r = 0)
    (add_mul : ∀ a b r : R, (a + b) * r = a * r + b * r)
    (mul_one : ∀ a : R, a * 1 = a)
    (f : X → Y) (M : X → List (X × R)) (N : Y → List (Y × R))
    (L : U → U → R) (idle : ∀ u, L u u = 1) :
    (∀ x y, coeff f y (M x) = coeff id y (N (f x))) ↔
    (∀ x u y v, coeff f y (alongside (L u v) (M x)) =
      coeff id y (alongside (L u v) (N (f x)))) := by
  constructor
  · intro h x u y v
    rw [coeff_alongside zero_mul add_mul, coeff_alongside zero_mul add_mul, h x y]
  · intro h x y
    obtain ⟨u⟩ := ‹Nonempty U›
    have e := h x u y u
    rw [coeff_alongside zero_mul add_mul, coeff_alongside zero_mul add_mul,
      idle, mul_one, mul_one] at e
    exact e

end Hopfkin.Dissect.ParallelObservation
