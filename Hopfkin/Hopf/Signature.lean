-- P5. Structural signatures: which (assoc, exch, weak, contr) disciplines are constant-step.
import Hopfkin.Hopf.Discipline
import Mathlib.Data.Nat.Factorial.DoubleFactorial

namespace Hopfkin.Hopf

/-- a structural signature: associativity and exchange of contexts, weakening, contraction -/
structure Sig where
  assoc : Bool
  exch  : Bool
  weak  : Bool
  contr : Bool

/-- distinct context terms on `c` labelled copies, modulo the signature's assoc/exch. Bracketings
use `c!·Cat(c−1) = (2c−2)!/(c−1)!` (labelled planar binary trees with `c` leaves). -/
def arrangements (σ : Sig) (c : Nat) : Nat :=
  if c = 0 then 1 else
  match σ.assoc, σ.exch with
  | true,  true  => 1                                          -- multisets
  | true,  false => c.factorial                                -- lists
  | false, true  => (2 * c - 3).doubleFactorial                -- commutative bracketings
  | false, false => (2 * c - 2).factorial / (c - 1).factorial  -- bracketings

/-- `c` copies are allowed iff (`c = 0 → weak`) and (`c ≥ 2 → contr`) -/
def Sig.coeff (σ : Sig) (c : Nat) : ℚ :=
  if (c = 0 → σ.weak = true) ∧ (2 ≤ c → σ.contr = true) then
    (arrangements σ c : ℚ) / c.factorial else 0

/-- **Sanity: the counts checked in Python**, `c ≤ 6`. -/
theorem arrangements_check :
    (List.range 7).map (arrangements ⟨true, true, true, true⟩) = [1, 1, 1, 1, 1, 1, 1] ∧
    (List.range 7).map (arrangements ⟨true, false, true, true⟩) = [1, 1, 2, 6, 24, 120, 720] ∧
    (List.range 7).map (arrangements ⟨false, true, true, true⟩) = [1, 1, 1, 3, 15, 105, 945] ∧
    (List.range 7).map (arrangements ⟨false, false, true, true⟩) =
      [1, 1, 2, 12, 120, 1680, 30240] := by
  decide

private theorem coeff_affine (a e : Bool) : ∀ c, Sig.coeff ⟨a, e, true, false⟩ c =
    if c ≤ 1 then 1 else 0
  | 0 => by simp [Sig.coeff, arrangements]
  | 1 => by cases a <;> cases e <;> simp [Sig.coeff, arrangements]
  | c + 2 => by simp [Sig.coeff]

private theorem coeff_bag (c : Nat) :
    Sig.coeff ⟨true, true, true, true⟩ c = (c.factorial : ℚ)⁻¹ := by
  by_cases hc : c = 0 <;> simp [Sig.coeff, arrangements, hc]

private theorem coeff_list (c : Nat) : Sig.coeff ⟨true, false, true, true⟩ c = 1 := by
  by_cases hc : c = 0
  · simp [Sig.coeff, arrangements, hc]
  · have : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero c
    simp [Sig.coeff, arrangements, hc, this]

/-- **Main theorem (weak signatures, `a₀ = 1`).** A signature's copy discipline is constant-step
iff it has no contraction or is associative. No contraction: `1 + h`; assoc + exch: `eʰ`
(`A = 0, B = 1`); assoc only: `1/(1−h)` (`A = 1, B = 0`). The two non-associative signatures with
contraction fail at `k = 3`. -/
theorem constStep_sig (σ : Sig) (hw : σ.weak = true) :
    (∃ A B, ConstStep σ.coeff A B) ↔ (σ.contr = false ∨ σ.assoc = true) := by
  obtain ⟨a, e, w, c⟩ := σ
  simp only at hw; subst hw
  cases c
  · -- no contraction: `1 + h`
    simp only [true_or, iff_true]
    refine ⟨-1, 2, fun k hk => ?_⟩
    rw [coeff_affine, coeff_affine]
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      all_goals norm_num
    · simp [show ¬ k ≤ 1 by omega, show ¬ k - 1 ≤ 1 by omega]
  cases a
  · -- non-associative with contraction: fails at k = 3
    refine iff_of_false ?_ (by simp)
    rintro ⟨A, B, h⟩
    have h1 := h 1 le_rfl
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    cases e <;> norm_num [Sig.coeff, arrangements, Nat.factorial, Nat.doubleFactorial] at h1 h2 h3
      <;> linarith
  · simp only [or_true, iff_true]
    cases e
    · -- lists: `1/(1−h)`
      exact ⟨1, 0, fun k _ => by rw [coeff_list, coeff_list]; ring⟩
    · -- bags: `eʰ`
      refine ⟨0, 1, fun k hk => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [coeff_bag, coeff_bag, Nat.add_sub_cancel, Nat.factorial_succ]
      have : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      push_cast
      field_simp
      ring

end Hopfkin.Hopf
