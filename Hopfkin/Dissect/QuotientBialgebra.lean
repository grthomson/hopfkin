import Hopfkin.Dissect.ConnectedHopf
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Quotients of connected graded bialgebras

The quotient by a graded ideal without `1` that is compatible with the coproduct is again a connected
graded bialgebra.
-/

namespace Hopfkin.HopfDomain

open Coalgebra TensorProduct
open scoped DirectSum

variable {B : Type*} [CommRing B] [Bialgebra ℚ B] {𝒜 : ℕ → Submodule ℚ B}

/-! ### Quotients -/

section Quotient
variable [GradedAlgebra 𝒜] (I : Ideal B)

/-- What an observer cannot see: a graded ideal without `1`, with `Δ I ⊆ I ⊗ B + B ⊗ I`. -/
structure Unseen (𝒜 : ℕ → Submodule ℚ B) [GradedAlgebra 𝒜] (I : Ideal B) : Prop where
  graded : I.IsHomogeneous 𝒜
  one : (1 : B) ∉ I
  comul : ∀ x ∈ I, Coalgebra.comul (R := ℚ) x ∈
    LinearMap.range (TensorProduct.map (I.restrictScalars ℚ).subtype (LinearMap.id : B →ₗ[ℚ] B)) ⊔
    LinearMap.range (TensorProduct.map (LinearMap.id : B →ₗ[ℚ] B) (I.restrictScalars ℚ).subtype)

variable {I} (c : Connected 𝒜) (u : Unseen 𝒜 I)

abbrev q (I : Ideal B) : B →ₐ[ℚ] B ⧸ I := Ideal.Quotient.mkₐ ℚ I

theorem q_eq_zero {x : B} : q I x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem

include u in
theorem qq_comul {x : B} (hx : x ∈ I) :
    Algebra.TensorProduct.map (q I) (q I) (Coalgebra.comul (R := ℚ) x) = 0 := by
  have le : LinearMap.range (TensorProduct.map (I.restrictScalars ℚ).subtype (LinearMap.id : B →ₗ[ℚ] B)) ⊔
      LinearMap.range (TensorProduct.map (LinearMap.id : B →ₗ[ℚ] B) (I.restrictScalars ℚ).subtype) ≤
      LinearMap.ker (Algebra.TensorProduct.map (q I) (q I)).toLinearMap := by
    refine sup_le ?_ ?_
    · rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul a b =>
        change q I a ⊗ₜ[ℚ] q I b = 0
        exact (congrArg (· ⊗ₜ[ℚ] q I b) (q_eq_zero.mpr a.2)).trans (TensorProduct.zero_tmul _ _)
    · rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul a b =>
        change q I a ⊗ₜ[ℚ] q I b = 0
        exact (congrArg (q I a ⊗ₜ[ℚ] ·) (q_eq_zero.mpr b.2)).trans (TensorProduct.tmul_zero _ _)
  exact le (u.comul x hx)

include c u in
theorem counit_unseen {x : B} (hx : x ∈ I) : Coalgebra.counit (R := ℚ) x = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have mem : (DirectSum.decompose 𝒜 x n : B) ∈ I := u.graded n hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨r, hr⟩ := c.zero _ (DirectSum.decompose 𝒜 x 0).2
    rw [hr] at mem ⊢
    by_cases h0 : r = 0
    · rw [h0, map_zero, map_zero]
    · exfalso
      apply u.one
      have := I.mul_mem_left (algebraMap ℚ B r⁻¹) mem
      rwa [← map_mul, inv_mul_cancel₀ h0, map_one] at this
  · exact c.counit n hn _ (DirectSum.decompose 𝒜 x n).2

noncomputable def qComul : B ⧸ I →ₐ[ℚ] (B ⧸ I) ⊗[ℚ] (B ⧸ I) :=
  Ideal.Quotient.liftₐ I ((Algebra.TensorProduct.map (q I) (q I)).comp (Bialgebra.comulAlgHom ℚ B))
    fun _ hx => qq_comul u hx

noncomputable def qCounit : B ⧸ I →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom ℚ B) fun _ hx => counit_unseen c u hx

theorem qComul_q (x : B) :
    qComul u (q I x) = Algebra.TensorProduct.map (q I) (q I) (Coalgebra.comul (R := ℚ) x) := rfl

theorem qCounit_q (x : B) : qCounit c u (q I x) = Coalgebra.counit (R := ℚ) x := rfl

/-- The bialgebra of what is seen. -/
noncomputable abbrev quotientBialgebra : Bialgebra ℚ (B ⧸ I) :=
  Bialgebra.ofAlgHom (qComul u) (qCounit c u)
    (by
      apply Ideal.Quotient.algHom_ext
      apply AlgHom.ext
      intro x
      have l : ∀ t : B ⊗[ℚ] B, Algebra.TensorProduct.assoc ℚ ℚ ℚ (B ⧸ I) (B ⧸ I) (B ⧸ I)
          (Algebra.TensorProduct.map (qComul u) (.id ℚ _) (Algebra.TensorProduct.map (q I) (q I) t)) =
          Algebra.TensorProduct.map (q I) (Algebra.TensorProduct.map (q I) (q I))
            (TensorProduct.assoc ℚ B B B (Coalgebra.comul.rTensor B t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a b =>
          change Algebra.TensorProduct.assoc ℚ ℚ ℚ (B ⧸ I) (B ⧸ I) (B ⧸ I)
            (Algebra.TensorProduct.map (q I) (q I) (Coalgebra.comul (R := ℚ) a) ⊗ₜ q I b) =
            Algebra.TensorProduct.map (q I) (Algebra.TensorProduct.map (q I) (q I))
              (TensorProduct.assoc ℚ B B B (Coalgebra.comul (R := ℚ) a ⊗ₜ b))
          generalize Coalgebra.comul (R := ℚ) a = s
          induction s using TensorProduct.induction_on with
          | zero => simp only [map_zero, TensorProduct.zero_tmul]
          | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
          | tmul a a' => rfl
      have r : ∀ t : B ⊗[ℚ] B,
          Algebra.TensorProduct.map (.id ℚ _) (qComul u) (Algebra.TensorProduct.map (q I) (q I) t) =
          Algebra.TensorProduct.map (q I) (Algebra.TensorProduct.map (q I) (q I))
            (Coalgebra.comul.lTensor B t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a b => rfl
      exact (l _).trans ((congrArg _ (Coalgebra.coassoc_apply x)).trans (r _).symm))
    (by
      apply Ideal.Quotient.algHom_ext
      apply AlgHom.ext
      intro x
      have l : ∀ t : B ⊗[ℚ] B, Algebra.TensorProduct.map (qCounit c u) (.id ℚ _)
          (Algebra.TensorProduct.map (q I) (q I) t) =
          TensorProduct.map LinearMap.id (q I).toLinearMap (Coalgebra.counit.rTensor B t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a b => rfl
      exact (l _).trans (congrArg _ (Coalgebra.rTensor_counit_comul x)))
    (by
      apply Ideal.Quotient.algHom_ext
      apply AlgHom.ext
      intro x
      have l : ∀ t : B ⊗[ℚ] B, Algebra.TensorProduct.map (.id ℚ _) (qCounit c u)
          (Algebra.TensorProduct.map (q I) (q I) t) =
          TensorProduct.map (q I).toLinearMap LinearMap.id (Coalgebra.counit.lTensor B t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a b => rfl
      exact (l _).trans (congrArg _ (Coalgebra.lTensor_counit_comul x)))

/-- The degrees of the quotient. -/
def qGrade (𝒜 : ℕ → Submodule ℚ B) (I : Ideal B) (n : ℕ) : Submodule ℚ (B ⧸ I) :=
  (𝒜 n).map (q I).toLinearMap

instance qGradedMonoid : SetLike.GradedMonoid (qGrade 𝒜 I) where
  one_mem := ⟨1, SetLike.one_mem_graded 𝒜, map_one (q I)⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul (q I) a b⟩

/-- Decompose in `B`, then pass to the quotient. -/
noncomputable def qDec0 (𝒜 : ℕ → Submodule ℚ B) [GradedAlgebra 𝒜] (I : Ideal B) :
    B →ₗ[ℚ] ⨁ n, qGrade 𝒜 I n :=
  DirectSum.toModule ℚ ℕ _ (fun n => DirectSum.lof ℚ ℕ (fun n => qGrade 𝒜 I n) n ∘ₗ
    (((q I).toLinearMap ∘ₗ (𝒜 n).subtype).codRestrict (qGrade 𝒜 I n) fun x => ⟨x, x.2, rfl⟩)) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem qDec0_of_mem {n : ℕ} {x : B} (hx : x ∈ 𝒜 n) :
    qDec0 𝒜 I x = DirectSum.lof ℚ ℕ (fun n => qGrade 𝒜 I n) n ⟨q I x, x, hx, rfl⟩ := by
  lift x to 𝒜 n using hx
  change DirectSum.toModule ℚ ℕ _ _ (DirectSum.decompose 𝒜 (x : B)) = _
  rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]
  rfl

include u in
theorem qDec0_unseen {x : B} (hx : x ∈ I) : qDec0 𝒜 I x = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have mem : (DirectSum.decompose 𝒜 x n : B) ∈ I := u.graded n hx
  rw [qDec0_of_mem (DirectSum.decompose 𝒜 x n).2]
  have : (⟨q I (DirectSum.decompose 𝒜 x n : B), _, (DirectSum.decompose 𝒜 x n).2, rfl⟩ :
      qGrade 𝒜 I n) = 0 := Subtype.ext (q_eq_zero.mpr mem)
  rw [this, map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem exists_section (I : Ideal B) : ∃ g : (B ⧸ I) →ₗ[ℚ] B, ∀ y, q I (g y) = y := by
  obtain ⟨g, hg⟩ := (q I).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
  exact ⟨g, fun y => LinearMap.congr_fun hg y⟩

/-- The quotient is graded. -/
noncomputable abbrev quotientGraded : GradedAlgebra (qGrade 𝒜 I) :=
  let g := (exists_section I).choose
  have hg : ∀ y, q I (g y) = y := (exists_section I).choose_spec
  have key : ∀ x, qDec0 𝒜 I (g (q I x)) = qDec0 𝒜 I x := fun x => by
    rw [← sub_eq_zero, ← map_sub]
    exact qDec0_unseen u (q_eq_zero.mp (by rw [map_sub, hg]; exact sub_self _))
  { qGradedMonoid with
    decompose' := fun y => qDec0 𝒜 I (g y)
    left_inv := fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      change DirectSum.coeAddMonoidHom (qGrade 𝒜 I) (qDec0 𝒜 I (g (q I x))) = q I x
      rw [key]
      induction x using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | @homogeneous n a =>
        rw [qDec0_of_mem a.2, DirectSum.lof_eq_of]
        exact DirectSum.coeAddMonoidHom_of _ _ _
    right_inv := fun t => by
      change qDec0 𝒜 I (g (DirectSum.coeAddMonoidHom (qGrade 𝒜 I) t)) = t
      induction t using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | of n y =>
        obtain ⟨_, a, ha, rfl⟩ := y
        rw [DirectSum.coeAddMonoidHom_of]
        change qDec0 𝒜 I (g (q I a)) = _
        rw [key, qDec0_of_mem ha]
        rfl }

/-- The quotient is connected. -/
theorem quotientConnected :
    letI := quotientBialgebra c u
    Connected (qGrade 𝒜 I) := by
  letI := quotientBialgebra c u
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := c.zero x hx
    exact ⟨r, (q I).commutes r⟩
  · rintro n _ ⟨x, hx, rfl⟩
    change Algebra.TensorProduct.map (q I) (q I) (Coalgebra.comul (R := ℚ) x) ∈ _
    have le : (⨆ p ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.map (𝒜 p.1).subtype (𝒜 p.2).subtype)) ≤
        (⨆ p ∈ Finset.antidiagonal n, LinearMap.range (TensorProduct.map
          (qGrade 𝒜 I p.1).subtype (qGrade 𝒜 I p.2).subtype)).comap
          (Algebra.TensorProduct.map (q I) (q I)).toLinearMap := by
      refine iSup₂_le fun p hp => ?_
      rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul a b =>
        exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp
          ⟨⟨q I a, a, a.2, rfl⟩ ⊗ₜ ⟨q I b, b, b.2, rfl⟩, rfl⟩)
    exact le (c.comul n x hx)
  · rintro n hn _ ⟨x, hx, rfl⟩
    exact c.counit n hn x hx

end Quotient
end Hopfkin.HopfDomain

#print axioms Hopfkin.HopfDomain.quotientConnected
