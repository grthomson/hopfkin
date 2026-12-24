import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Connected graded bialgebras

A connected graded bialgebra has an antipode, the convolution series `∑ₖ (1 - id)ᵏ`, which is finite in
each degree. `QuotientBialgebra.lean` treats quotients.
-/

namespace Hopfkin.HopfDomain

open Coalgebra TensorProduct WithConv
open scoped RingTheory.LinearMap DirectSum

variable {B : Type*} [CommRing B] [Bialgebra ℚ B] (𝒜 : ℕ → Submodule ℚ B)

/-- Connected graded: degree `0` is the scalars, `Δ` splits degrees and the counit vanishes in positive
degrees. -/
structure Connected : Prop where
  zero : ∀ x ∈ 𝒜 0, ∃ q : ℚ, x = algebraMap ℚ B q
  comul : ∀ n, ∀ x ∈ 𝒜 n, Coalgebra.comul (R := ℚ) x ∈
    ⨆ p ∈ Finset.antidiagonal n, LinearMap.range (TensorProduct.map (𝒜 p.1).subtype (𝒜 p.2).subtype)
  counit : ∀ n, 0 < n → ∀ x ∈ 𝒜 n, Coalgebra.counit (R := ℚ) x = 0

variable {𝒜}

/-- A linear map on `B ⊗ B` that vanishes on the pieces of degree `n` vanishes on `Δ x`. -/
theorem Connected.vanish (c : Connected 𝒜) {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : B ⊗[ℚ] B →ₗ[ℚ] M) {n : ℕ} (h : ∀ i j, i + j = n → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, g (a ⊗ₜ b) = 0)
    {x : B} (hx : x ∈ 𝒜 n) : g (Coalgebra.comul (R := ℚ) x) = 0 := by
  have le : (⨆ p ∈ Finset.antidiagonal n,
      LinearMap.range (TensorProduct.map (𝒜 p.1).subtype (𝒜 p.2).subtype)) ≤ LinearMap.ker g := by
    refine iSup₂_le fun p hp => ?_
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul a b => exact h p.1 p.2 (Finset.mem_antidiagonal.mp hp) a a.2 b b.2
  exact le (c.comul n x hx)

/-! ### The antipode -/

section Antipode
variable (B) in
/-- The projection `1 - id` in the convolution algebra. -/
noncomputable def K : WithConv (B →ₗ[ℚ] B) := 1 - toConv LinearMap.id

variable (B) in
/-- Partial sums of the convolution series. -/
noncomputable def partialSum (n : ℕ) : WithConv (B →ₗ[ℚ] B) := ∑ k ∈ Finset.range n, K B ^ k

theorem K_zero (c : Connected 𝒜) {x : B} (hx : x ∈ 𝒜 0) : (K B).ofConv x = 0 := by
  obtain ⟨q, rfl⟩ := c.zero x hx
  change algebraMap ℚ B (counit (R := ℚ) (algebraMap ℚ B q)) - algebraMap ℚ B q = 0
  rw [Bialgebra.counit_algebraMap, sub_self]

theorem K_pow (c : Connected 𝒜) : ∀ (k n : ℕ), n < k → ∀ x ∈ 𝒜 n, (K B ^ k).ofConv x = 0 := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n hn x hx
    rw [pow_succ']
    change (LinearMap.mul' ℚ B ∘ₗ TensorProduct.map (K B).ofConv (K B ^ k).ofConv) (comul x) = 0
    refine c.vanish _ (fun i j hij a ha b hb => ?_) hx
    change (K B).ofConv a * (K B ^ k).ofConv b = 0
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [K_zero c ha, zero_mul]
    · rw [ih j (by omega) b hb, mul_zero]

theorem partialSum_stable (c : Connected 𝒜) {n : ℕ} {x : B} (hx : x ∈ 𝒜 n) (m : ℕ) :
    (partialSum B (n + 1 + m)).ofConv x = (partialSum B (n + 1)).ofConv x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : partialSum B (n + 1 + (m + 1)) = partialSum B (n + 1 + m) + K B ^ (n + 1 + m) :=
      Finset.sum_range_succ _ _
    rw [e]
    change (partialSum B (n + 1 + m)).ofConv x + (K B ^ (n + 1 + m)).ofConv x = _
    rw [ih, K_pow c _ n (by omega) x hx, add_zero]

variable (𝒜) [GradedAlgebra 𝒜]

/-- The antipode, degree by degree. -/
noncomputable def anti : B →ₗ[ℚ] B :=
  DirectSum.toModule ℚ ℕ B (fun n => (partialSum B (n + 1)).ofConv ∘ₗ (𝒜 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem anti_of_mem {n : ℕ} {x : B} (hx : x ∈ 𝒜 n) : anti 𝒜 x = (partialSum B (n + 1)).ofConv x := by
  lift x to 𝒜 n using hx
  change DirectSum.toModule ℚ ℕ B _ (DirectSum.decompose 𝒜 (x : B)) = _
  rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]
  rfl

variable {𝒜}

theorem anti_le (c : Connected 𝒜) {i n : ℕ} (h : i ≤ n) {x : B} (hx : x ∈ 𝒜 i) :
    anti 𝒜 x = (partialSum B (n + 1)).ofConv x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [anti_of_mem 𝒜 hx, show i + m + 1 = i + 1 + m by omega, partialSum_stable c hx]

theorem conv_ext {f g : WithConv (B →ₗ[ℚ] B)} (h : ∀ n, ∀ x ∈ 𝒜 n, f.ofConv x = g.ofConv x) :
    f = g := by
  have : f.ofConv = g.ofConv := by
    apply LinearMap.ext
    intro x
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero, map_zero]
    | @homogeneous n a => exact h n a a.2
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  exact congrArg toConv this

theorem anti_left (c : Connected 𝒜) : toConv (anti 𝒜) * toConv LinearMap.id = 1 := by
  refine conv_ext (𝒜 := 𝒜) fun n x hx => ?_
  have a : (toConv (anti 𝒜) * toConv LinearMap.id).ofConv x =
      (partialSum B (n + 1) * toConv LinearMap.id).ofConv x := by
    rw [← sub_eq_zero]
    have := c.vanish (LinearMap.mul' ℚ B ∘ₗ TensorProduct.map (anti 𝒜) LinearMap.id -
      LinearMap.mul' ℚ B ∘ₗ TensorProduct.map (partialSum B (n + 1)).ofConv LinearMap.id)
      (fun i j hij a ha b _ => by
        change anti 𝒜 a * b - (partialSum B (n + 1)).ofConv a * b = 0
        rw [anti_le c (show i ≤ n by omega) ha, sub_self]) hx
    exact this
  have b : partialSum B (n + 1) * toConv LinearMap.id = 1 - K B ^ (n + 1) := by
    rw [← geom_sum_mul_neg]
    congr 1
    exact (sub_sub_cancel _ _).symm
  rw [a, b]
  change (1 : WithConv (B →ₗ[ℚ] B)).ofConv x - (K B ^ (n + 1)).ofConv x = _
  rw [K_pow c _ n (by omega) x hx, sub_zero]

theorem anti_right (c : Connected 𝒜) : toConv LinearMap.id * toConv (anti 𝒜) = 1 := by
  refine conv_ext (𝒜 := 𝒜) fun n x hx => ?_
  have a : (toConv LinearMap.id * toConv (anti 𝒜)).ofConv x =
      (toConv LinearMap.id * partialSum B (n + 1)).ofConv x := by
    rw [← sub_eq_zero]
    have := c.vanish (LinearMap.mul' ℚ B ∘ₗ TensorProduct.map LinearMap.id (anti 𝒜) -
      LinearMap.mul' ℚ B ∘ₗ TensorProduct.map LinearMap.id (partialSum B (n + 1)).ofConv)
      (fun i j hij a _ b hb => by
        change a * anti 𝒜 b - a * (partialSum B (n + 1)).ofConv b = 0
        rw [anti_le c (show j ≤ n by omega) hb, sub_self]) hx
    exact this
  have b : toConv LinearMap.id * partialSum B (n + 1) = 1 - K B ^ (n + 1) := by
    rw [← mul_neg_geom_sum]
    congr 1
    exact (sub_sub_cancel _ _).symm
  rw [a, b]
  change (1 : WithConv (B →ₗ[ℚ] B)).ofConv x - (K B ^ (n + 1)).ofConv x = _
  rw [K_pow c _ n (by omega) x hx, sub_zero]

theorem anti_left' (c : Connected 𝒜) : LinearMap.mul' ℚ B ∘ₗ (anti 𝒜).rTensor B ∘ₗ comul =
    Algebra.linearMap ℚ B ∘ₗ counit := congrArg WithConv.ofConv (anti_left c)

theorem anti_right' (c : Connected 𝒜) : LinearMap.mul' ℚ B ∘ₗ (anti 𝒜).lTensor B ∘ₗ comul =
    Algebra.linearMap ℚ B ∘ₗ counit := congrArg WithConv.ofConv (anti_right c)

/-- A connected graded bialgebra is a Hopf algebra. -/
noncomputable abbrev Connected.hopf (c : Connected 𝒜) : HopfAlgebra ℚ B :=
  letI : HopfAlgebraStruct ℚ B := { antipode := anti 𝒜 }
  { mul_antipode_rTensor_comul := anti_left' c
    mul_antipode_lTensor_comul := anti_right' c }

end Antipode
end Hopfkin.HopfDomain

#print axioms Hopfkin.HopfDomain.Connected.hopf
