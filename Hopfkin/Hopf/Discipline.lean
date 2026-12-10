-- Copy disciplines (Thm 5): constant-step disciplines (Panjer class), fixed grades, and the shift
-- f(h) = P(1+h)/P(1).
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Hopfkin.Hopf

open Polynomial

/-- A discipline is `a : ℕ → ℚ` with `a 0 = 1`: `f(h) = Σ aₖ hᵏ`, the copying law of a hole. -/
def IsDiscipline (a : ℕ → ℚ) : Prop := a 0 = 1

/-- **Constant step** ("constant change of positions per placement"; the Panjer class):
aₖ/aₖ₋₁ = A + B/k, cleared: `k aₖ = (A k + B) aₖ₋₁` for `k ≥ 1`. -/
def ConstStep (a : ℕ → ℚ) (A B : ℚ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k : ℚ) * a k = (A * k + B) * a (k - 1)

/-- **Scaled constant step**: `α k aₖ = (A k + B) aₖ₋₁` for `k ≥ 1`. `α = 1` is `ConstStep`;
`α = 0` allows the fixed grade `Xᵐ` (whose coefficients start at 0, so it is not `ConstStep`). -/
def ScaledConstStep (a : ℕ → ℚ) (α A B : ℚ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → α * k * a k = (A * k + B) * a (k - 1)

/-- The discipline of a grade distribution `P`: `f(h) = P(1+h)/P(1)`, as coefficients. -/
noncomputable def shift (P : ℚ[X]) : ℕ → ℚ := fun k => (P.comp (X + 1)).coeff k / P.eval 1

theorem shift_isDiscipline (P : ℚ[X]) (h1 : P.eval 1 ≠ 0) : IsDiscipline (shift P) := by
  simp [IsDiscipline, shift, coeff_zero_eq_eval_zero, eval_comp, h1]

/-! ### 1. Forgetting identities -/

/-- Labels forgotten at grade `m`: the truncated exponential `Σ_{k ≤ m} hᵏ/k!`. -/
def forget (m : ℕ) : ℕ → ℚ := fun k => if k ≤ m then 1 / (k.factorial : ℚ) else 0

/-- **Forgetting identities is not constant-step** for grade `m ≥ 2` (`m = 1`, `1 + h`, is
admissible). `k = 1, 2` force `A = 0, B = 1` (the Poisson ratio); the step at `k = m + 1` then reads
`(m+1)·a_{m+1} = (0·(m+1) + 1)·a_m`, i.e. `0 = 1/m!`. -/
theorem forget_labels_not_panjer (m : ℕ) (hm : 2 ≤ m) (A B : ℚ) : ¬ ConstStep (forget m) A B := by
  intro h
  have a0 : forget m 0 = 1 := by simp [forget]
  have a1 : forget m 1 = 1 := by simp [forget, show 1 ≤ m by omega]
  have a2 : forget m 2 = 1 / 2 := by simp [forget, hm, Nat.factorial]
  have am : forget m m = 1 / (m.factorial : ℚ) := by simp [forget]
  have am1 : forget m (m + 1) = 0 := by simp [forget]
  have h1 := h 1 le_rfl
  have h2 := h 2 (by norm_num)
  have h3 := h (m + 1) (by omega)
  rw [show (1 : ℕ) - 1 = 0 from rfl, a1, a0] at h1
  rw [show (2 : ℕ) - 1 = 1 from rfl, a2, a1] at h2
  rw [Nat.add_sub_cancel, am1, am] at h3
  push_cast at h1 h2
  have hA : A = 0 := by linarith
  have hB : B = 1 := by linarith
  rw [hA, hB] at h3
  simp only [Nat.cast_add, Nat.cast_one, zero_mul, zero_add, one_mul, mul_zero] at h3
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rcases div_eq_zero_iff.mp h3.symm with h0 | h0
  · exact one_ne_zero h0
  · exact hf h0

/-! ### 2. Fixed grade -/

/-- **Fixed grade.** `P = Xᵐ` gives `f = (1+h)ᵐ`, constant step with `A = -1`, `B = m + 1`. -/
theorem fixed_grade_panjer (m : ℕ) :
    shift (X ^ m) = (fun k => (m.choose k : ℚ)) ∧ ConstStep (shift (X ^ m)) (-1) (m + 1) := by
  have hs : shift (X ^ m) = fun k => (m.choose k : ℚ) := by
    funext k
    simp only [shift, X_pow_comp, coeff_X_add_one_pow, eval_pow, eval_X]
    -- the literal `1` from `eval 1` carries `Rat.instOfNat`, so `one_pow` only matches up to defeq
    exact (congrArg (fun q : ℚ => (m.choose k : ℚ) / q) (one_pow m)).trans (div_one _)
  refine ⟨hs, ?_⟩
  rw [hs]
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge m j with hj | hj
  · simp [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hj)]
  · have := Nat.choose_succ_right_eq m j
    have hc : ((m.choose (j + 1) * (j + 1) : ℕ) : ℚ) = ((m.choose j * (m - j) : ℕ) : ℚ) := by
      rw [this]
    push_cast [hj] at hc
    push_cast
    linear_combination hc

/-! ### 3. The shift preserves constant step -/

/-- `X P'` has coefficients `n pₙ`. -/
private lemma coeff_X_mul_derivative (P : ℚ[X]) (n : ℕ) :
    (X * derivative P).coeff n = P.coeff n * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Scaled Panjer as an ODE: `α P' = A X P' + (A + B) P`. -/
theorem scaledConstStep_iff_ode (P : ℚ[X]) (α A B : ℚ) :
    ScaledConstStep P.coeff α A B ↔
      C α * derivative P = C A * X * derivative P + C (A + B) * P := by
  constructor
  · intro h
    ext n
    have hn := h (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hn
    rw [coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_derivative,
      coeff_X_mul_derivative]
    push_cast at hn
    linear_combination hn
  · intro h k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hn := congrArg (coeff · n) h
    simp only [coeff_add, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_mul_derivative] at hn
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination hn

private lemma derivative_comp_X_add_one (P : ℚ[X]) :
    derivative (P.comp (X + 1)) = (derivative P).comp (X + 1) := by
  simp [derivative_comp]

private lemma comp_X_add_one_sub_one (P : ℚ[X]) : (P.comp (X + 1)).comp (X - 1) = P := by
  simp [comp_assoc]

/-- The ODE moves along `x = 1 + h` with the scale shifted by `A`. -/
private lemma ode_shift (P : ℚ[X]) (α A B : ℚ)
    (h : C α * derivative P = C A * X * derivative P + C (A + B) * P) :
    C (α - A) * derivative (P.comp (X + 1)) =
      C A * X * derivative (P.comp (X + 1)) + C (A + B) * P.comp (X + 1) := by
  have h' := congrArg (·.comp (X + 1)) h
  simp only [mul_comp, add_comp, C_comp, X_comp] at h'
  rw [derivative_comp_X_add_one, C_sub]
  linear_combination h'

private lemma ode_unshift (P : ℚ[X]) (α A B : ℚ)
    (h : C α * derivative (P.comp (X + 1)) =
      C A * X * derivative (P.comp (X + 1)) + C (A + B) * P.comp (X + 1)) :
    C (α + A) * derivative P = C A * X * derivative P + C (A + B) * P := by
  have h' := congrArg (·.comp (X - 1)) h
  simp only [mul_comp, add_comp, C_comp, X_comp, derivative_comp_X_add_one,
    comp_X_add_one_sub_one] at h'
  rw [C_add]
  linear_combination h'

private lemma constStep_div_iff (a : ℕ → ℚ) {c : ℚ} (hc : c ≠ 0) (A B : ℚ) :
    ConstStep (fun k => a k / c) A B ↔ ScaledConstStep a 1 A B := by
  simp only [ConstStep, ScaledConstStep, one_mul]
  refine forall₂_congr fun k _ => ?_
  constructor
  · intro h; field_simp at h; linear_combination h
  · intro h; field_simp; linear_combination h

private lemma scaledConstStep_normalise (a : ℕ → ℚ) {α A B : ℚ} (hα : α ≠ 0)
    (h : ScaledConstStep a α A B) : ScaledConstStep a 1 (A / α) (B / α) := by
  intro k hk
  have := h k hk
  field_simp
  linear_combination this

/-- **The shift preserves constant step.** For a grade distribution `P` with `P(1) ≠ 0`, `P` is
scaled constant-step (nondegenerate scale `α ≠ A`) iff its discipline `f(h) = P(1+h)/P(1)` is
constant-step. In this Polynomial version: fixed and binomial grades only.
Parameters: `(α, A, B) ↦ (A/(α−A), B/(α−A))`, and back `(A', B') ↦ (1 + A', A', B')`. The fixed
grade `Xᵐ` is the case `α = 0, A = −1, B = m + 1`. -/
theorem shift_panjer (P : ℚ[X]) (h1 : P.eval 1 ≠ 0) :
    (∃ α A B, α ≠ A ∧ ScaledConstStep P.coeff α A B) ↔ ∃ A B, ConstStep (shift P) A B := by
  constructor
  · rintro ⟨α, A, B, hαA, h⟩
    refine ⟨A / (α - A), B / (α - A), ?_⟩
    unfold shift; rw [constStep_div_iff _ h1]
    have hQ := (scaledConstStep_iff_ode _ _ _ _).mpr (ode_shift P α A B
      ((scaledConstStep_iff_ode P α A B).mp h))
    exact scaledConstStep_normalise _ (sub_ne_zero.mpr hαA) hQ
  · rintro ⟨A, B, h⟩
    unfold shift at h; rw [constStep_div_iff _ h1] at h
    refine ⟨1 + A, A, B, by simp, ?_⟩
    have := ode_unshift P 1 A B ((scaledConstStep_iff_ode _ _ _ _).mp h)
    exact (scaledConstStep_iff_ode P (1 + A) A B).mpr this

end Hopfkin.Hopf
