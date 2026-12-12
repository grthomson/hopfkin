-- P17 §5, (C) on chains: the coefficient identity behind δ(C_n). For g with zero constant term,
-- the coefficient of ξⁿ in f ∘ g is Σ_k f_k Σ_{n₁+⋯+n_k=n} g_{n₁}⋯g_{n_k}. With f = 1 + Σ h_n ξⁿ
-- and g = ξ + Σ b_n ξⁿ this is δ(C_n) = Σ_k C_k ⊗ Σ C_{n₁}∥⋯∥C_{n_k}, read through C_k ↦ h_k on
-- the left and C_m ↦ b_m on the right (the groupings of C_n are its partitions into intervals).
-- The k-tuples range over `finsuppAntidiag (range k) n`; parts equal to 0 contribute
-- g₀ = 0, so only compositions survive.
import Mathlib.RingTheory.PowerSeries.Substitution

namespace Hopfkin.Dissect

open PowerSeries Finset

theorem coeff_comp (f g : ℚ⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (f.subst g) = ∑ k ∈ range (n + 1), coeff k f *
      ∑ l ∈ (range k).finsuppAntidiag n, ∏ i ∈ range k, coeff (l i) g := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · exact sum_congr rfl fun k _ => by rw [coeff_pow, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    have key : coeff n (g ^ d) = 0 :=
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) d) n (by omega)
    erw [key, smul_zero]

end Hopfkin.Dissect
