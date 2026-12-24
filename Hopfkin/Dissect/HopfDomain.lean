import Hopfkin.Dissect.Masking
import Hopfkin.Dissect.QuotientBialgebra
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Independent work hides nothing

A connected graded commutative Hopf algebra over `ℚ` has no zero divisors. Let `E` multiply degree `n`
by `n`. The convolution `E * S` kills products and scalars, and `(E * S) * id = E`. So every element that
is not a scalar has a nonzero derivative along some derivation `x ↦ ∑ f (E * S) x₁ • x₂`.
-/

namespace Hopfkin.HopfDomain

open Coalgebra HopfAlgebra TensorProduct WithConv
open scoped RingTheory.LinearMap DirectSum

variable {B : Type*} [CommRing B] [HopfAlgebra ℚ B]

/-- `f` vanishes on products of elements in the kernel of the counit, and on scalars. -/
def Infinitesimal {M : Type*} [AddCommGroup M] [Module ℚ M] (f : B →ₗ[ℚ] M) : Prop :=
  ∀ x y, f (x * y) = counit (R := ℚ) x • f y + counit (R := ℚ) y • f x

theorem Infinitesimal.one {M : Type*} [AddCommGroup M] [Module ℚ M] {f : B →ₗ[ℚ] M}
    (h : Infinitesimal f) : f 1 = 0 := by
  have := h 1 1
  simpa using this

/-- A product of representations. -/
theorem comul_mul_repr {x y : B} (r : Repr ℚ x) (s : Repr ℚ y) :
    comul (R := ℚ) (x * y) = ∑ i ∈ r.index, ∑ j ∈ s.index,
      (r.left i * s.left j) ⊗ₜ[ℚ] (r.right i * s.right j) := by
  rw [Bialgebra.comul_mul, ← r.eq, ← s.eq, Finset.sum_mul_sum]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The derivation given by an infinitesimal functional. -/
noncomputable def deriv (f : B →ₗ[ℚ] ℚ) : B →ₗ[ℚ] B :=
  (TensorProduct.lid ℚ B).toLinearMap ∘ₗ f.rTensor B ∘ₗ comul

theorem deriv_repr (f : B →ₗ[ℚ] ℚ) {x : B} (r : Repr ℚ x) :
    deriv f x = ∑ i ∈ r.index, f (r.left i) • r.right i := by
  simp [deriv, ← r.eq]

theorem deriv_mul {f : B →ₗ[ℚ] ℚ} (h : Infinitesimal f) (x y : B) :
    deriv f (x * y) = x * deriv f y + deriv f x * y := by
  let r := Repr.arbitrary ℚ x
  let s := Repr.arbitrary ℚ y
  have ex : ∑ i ∈ r.index, counit (R := ℚ) (r.left i) • r.right i = x := sum_counit_smul r
  have ey : ∑ i ∈ s.index, counit (R := ℚ) (s.left i) • s.right i = y := sum_counit_smul s
  have e : deriv f (x * y) = ∑ i ∈ r.index, ∑ j ∈ s.index,
      f (r.left i * s.left j) • (r.right i * s.right j) := by
    simp [deriv, comul_mul_repr r s]
  have e' : x * deriv f y + deriv f x * y =
      (∑ i ∈ r.index, counit (R := ℚ) (r.left i) • r.right i) * deriv f y +
      deriv f x * (∑ i ∈ s.index, counit (R := ℚ) (s.left i) • s.right i) := by rw [ex, ey]
  rw [e, e', deriv_repr f r, deriv_repr f s, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, add_smul, smul_mul_smul_comm, smul_mul_smul_comm, smul_eq_mul, smul_eq_mul,
    mul_comm (f (r.left i))]

theorem comul_tmul_repr {x y : B} (r : Repr ℚ x) (s : Repr ℚ y) :
    comul (R := ℚ) (x ⊗ₜ[ℚ] y) = ∑ i ∈ r.index, ∑ j ∈ s.index,
      (r.left i ⊗ₜ[ℚ] s.left j) ⊗ₜ[ℚ] (r.right i ⊗ₜ[ℚ] s.right j) := by
  rw [TensorProduct.comul_tmul, ← r.eq, ← s.eq, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  rfl

/-- The antipode of a commutative Hopf algebra preserves products: both sides are the convolution
inverse of the product `B ⊗ B → B`. -/
theorem antipode_mul' (x y : B) : antipode ℚ (x * y) = antipode ℚ x * antipode ℚ y := by
  let m := LinearMap.mul' ℚ B
  let P : WithConv (B ⊗[ℚ] B →ₗ[ℚ] B) := toConv (antipode ℚ ∘ₗ m)
  let M : WithConv (B ⊗[ℚ] B →ₗ[ℚ] B) := toConv m
  let N : WithConv (B ⊗[ℚ] B →ₗ[ℚ] B) := toConv (m ∘ₗ TensorProduct.map (antipode ℚ) (antipode ℚ))
  have pm : P * M = 1 := by
    ext x y
    let r := Repr.arbitrary ℚ x
    let s := Repr.arbitrary ℚ y
    have h := mul_antipode_rTensor_comul_apply (R := ℚ) (x * y)
    rw [comul_mul_repr r s] at h
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h
    change LinearMap.mul' ℚ B (TensorProduct.map (antipode ℚ ∘ₗ m) m (comul (x ⊗ₜ[ℚ] y))) =
      algebraMap ℚ B (counit (x ⊗ₜ[ℚ] y))
    refine (congrArg (fun z => LinearMap.mul' ℚ B (TensorProduct.map (antipode ℚ ∘ₗ m) m z))
      (comul_tmul_repr r s)).trans (Eq.trans ?_ (congrArg (algebraMap ℚ B)
        (TensorProduct.counit_tmul (R := ℚ) (S := ℚ) x y).symm))
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply, m]
    rw [h, Bialgebra.counit_mul, smul_eq_mul, mul_comm]
  have mn : M * N = 1 := by
    ext x y
    let r := Repr.arbitrary ℚ x
    let s := Repr.arbitrary ℚ y
    have h := congrArg₂ (· * ·) (sum_mul_antipode_eq_smul r) (sum_mul_antipode_eq_smul s)
    simp only [Finset.sum_mul_sum] at h
    simp only [mul_mul_mul_comm (r.left _) (antipode ℚ _)] at h
    change LinearMap.mul' ℚ B (TensorProduct.map m
      (m ∘ₗ TensorProduct.map (antipode ℚ) (antipode ℚ)) (comul (x ⊗ₜ[ℚ] y))) =
      algebraMap ℚ B (counit (x ⊗ₜ[ℚ] y))
    refine (congrArg (fun z => LinearMap.mul' ℚ B (TensorProduct.map m
      (m ∘ₗ TensorProduct.map (antipode ℚ) (antipode ℚ)) z))
      (comul_tmul_repr r s)).trans (Eq.trans ?_ (congrArg (algebraMap ℚ B)
        (TensorProduct.counit_tmul (R := ℚ) (S := ℚ) x y).symm))
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply, m]
    rw [h, smul_eq_mul, map_mul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, mul_comm]
  have e : P = N := left_inv_eq_right_inv pm mn
  exact LinearMap.congr_fun (congrArg WithConv.ofConv e) (x ⊗ₜ y)

variable (E : B →ₗ[ℚ] B)

/-- The convolution `E * S`. -/
noncomputable def euler : B →ₗ[ℚ] B := (toConv E * toConv (antipode ℚ)).ofConv

theorem euler_repr {x : B} (r : Repr ℚ x) :
    euler E x = ∑ i ∈ r.index, E (r.left i) * antipode ℚ (r.right i) :=
  r.convMul_apply (toConv E) (toConv (antipode ℚ))

theorem euler_infinitesimal (h : ∀ x y, E (x * y) = x * E y + E x * y) :
    Infinitesimal (euler E) := by
  intro x y
  let r := Repr.arbitrary ℚ x
  let s := Repr.arbitrary ℚ y
  have ex := sum_mul_antipode_eq_smul r
  have ey := sum_mul_antipode_eq_smul s
  have e : euler E (x * y) = ∑ i ∈ r.index, ∑ j ∈ s.index,
      E (r.left i * s.left j) * antipode ℚ (r.right i * s.right j) := by
    simp [euler, LinearMap.convMul_def, comul_mul_repr r s]
  have e' : counit (R := ℚ) x • euler E y + counit (R := ℚ) y • euler E x =
      (∑ i ∈ r.index, r.left i * antipode ℚ (r.right i)) * euler E y +
      euler E x * (∑ i ∈ s.index, s.left i * antipode ℚ (s.right i)) := by
    rw [ex, ey, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [e, e', euler_repr E r, euler_repr E s, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, antipode_mul']
  ring

theorem euler_conv_id : toConv (euler E) * toConv LinearMap.id = toConv E := by
  have h : toConv (antipode ℚ) * toConv (LinearMap.id : B →ₗ[ℚ] B) = 1 := by
    ext x
    simpa [LinearMap.convMul_def, LinearMap.rTensor] using mul_antipode_rTensor_comul_apply (R := ℚ) x
  show toConv E * toConv (antipode ℚ) * toConv LinearMap.id = _
  rw [mul_assoc, h, mul_one]

/-- If every derivative along `E * S` vanishes, so does `E x`. -/
theorem euler_detects {x : B} (h : ∀ φ : B →ₗ[ℚ] ℚ, deriv (φ ∘ₗ euler E) x = 0) : E x = 0 := by
  classical
  let r := Repr.arbitrary ℚ x
  let b := Module.Basis.ofVectorSpace ℚ B
  have e : E x = ∑ i ∈ r.index, euler E (r.left i) * r.right i := by
    have := r.convMul_apply (toConv (euler E)) (toConv LinearMap.id)
    rw [euler_conv_id] at this
    exact this
  let T := r.index.biUnion fun i => (b.repr (euler E (r.left i))).support
  have ex : ∀ i ∈ r.index, euler E (r.left i) = ∑ k ∈ T, b.repr (euler E (r.left i)) k • b k := by
    intro i hi
    have sub : (b.repr (euler E (r.left i))).support ⊆ T :=
      fun k hk => Finset.mem_biUnion.mpr ⟨i, hi, hk⟩
    refine (b.linearCombination_repr _).symm.trans ?_
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _ sub _ fun _ _ => zero_smul _ _
  rw [e, Finset.sum_congr rfl fun i hi => by rw [ex i hi, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := h (b.coord k)
  rw [deriv_repr _ r] at this
  simp only [LinearMap.comp_apply, Module.Basis.coord_apply] at this
  simp_rw [smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum]
  rw [this, mul_zero]

section Graded

variable (𝒜 : ℕ → Submodule ℚ B) [GradedAlgebra 𝒜]

/-- The grading operator, `n` on degree `n`. -/
noncomputable def degree : B →ₗ[ℚ] B :=
  DirectSum.toModule ℚ ℕ B (fun n => (n : ℚ) • (𝒜 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem degree_of_mem {n : ℕ} {x : B} (hx : x ∈ 𝒜 n) : degree 𝒜 x = (n : ℚ) • x := by
  lift x to 𝒜 n using hx
  change DirectSum.toModule ℚ ℕ B _ (DirectSum.decompose 𝒜 (x : B)) = _
  rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]
  rfl

theorem degree_mul (x y : B) : degree 𝒜 (x * y) = x * degree 𝒜 y + degree 𝒜 x * y := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add]; ring
  | @homogeneous n a =>
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add c d hc hd => rw [mul_add, map_add, hc, hd, map_add]; ring
    | @homogeneous m c =>
      rw [degree_of_mem 𝒜 (SetLike.mul_mem_graded a.2 c.2), degree_of_mem 𝒜 a.2,
        degree_of_mem 𝒜 c.2]
      push_cast
      rw [mul_smul_comm, smul_mul_assoc, add_smul, add_comm]

theorem mem_zero_of_degree {x : B} (h : degree 𝒜 x = 0) : x ∈ 𝒜 0 := by
  classical
  have key : ∀ n y, (DirectSum.decompose 𝒜 (degree 𝒜 y) n : B) =
      (n : ℚ) • (DirectSum.decompose 𝒜 y n : B) := by
    intro n y
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | @homogeneous m a =>
      rw [degree_of_mem 𝒜 a.2, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      by_cases e : m = n
      · subst e; rfl
      · rw [DirectSum.decompose_of_mem_ne 𝒜 a.2 e]; simp
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Submodule.sum_mem _ fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (DirectSum.decompose 𝒜 x 0).2
  · have := key n x
    rw [h] at this
    have z : (DirectSum.decompose 𝒜 x n : B) = 0 := by
      have c : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      simpa [c] using this.symm
    rw [z]; exact Submodule.zero_mem _

variable {𝒜}

omit [GradedAlgebra 𝒜] in
theorem deriv_lowers (c : Connected 𝒜) {f : B →ₗ[ℚ] ℚ} (hf : Infinitesimal f) {n : ℕ} {x : B}
    (hx : x ∈ 𝒜 n) : deriv f x ∈ ⨆ j ∈ Finset.range n, 𝒜 j := by
  have le : (⨆ p ∈ Finset.antidiagonal n,
      LinearMap.range (TensorProduct.map (𝒜 p.1).subtype (𝒜 p.2).subtype)) ≤
      (⨆ j ∈ Finset.range n, 𝒜 j).comap ((TensorProduct.lid ℚ B).toLinearMap ∘ₗ f.rTensor B) := by
    refine iSup₂_le fun p hp => ?_
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul a b =>
      have hp' := Finset.mem_antidiagonal.mp hp
      simp only [Submodule.mem_comap, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, Submodule.subtype_apply]
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · obtain ⟨q, hq⟩ := c.zero a.1 (h0 ▸ a.2)
        rw [hq, Algebra.algebraMap_eq_smul_one, map_smul, hf.one, smul_zero, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem p.2
          (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega)) b.2))
  exact le (c.comul n x hx)

variable (𝒜)

/-- The derivations used: one for each linear functional. -/
noncomputable def D (φ : B →ₗ[ℚ] ℚ) : Masking.Deriv B where
  toAddMonoidHom := (deriv (φ ∘ₗ euler (degree 𝒜))).toAddMonoidHom
  leibniz := deriv_mul fun x y => by
    simp [euler_infinitesimal _ (degree_mul 𝒜) x y]

variable {𝒜}

theorem word_add (w : List (B →ₗ[ℚ] ℚ)) : ∀ x y : B,
    Masking.word (D 𝒜) w (x + y) = Masking.word (D 𝒜) w x + Masking.word (D 𝒜) w y := by
  induction w with
  | nil => intro x y; rfl
  | cons a w ih => intro x y; simp only [Masking.word, (D 𝒜 a).add, ih]

theorem word_zero (w : List (B →ₗ[ℚ] ℚ)) : Masking.word (D 𝒜) w 0 = 0 := by
  have := word_add (𝒜 := 𝒜) w 0 0
  simpa using this

theorem word_smul (w : List (B →ₗ[ℚ] ℚ)) : ∀ (q : ℚ) (x : B),
    Masking.word (D 𝒜) w (q • x) = q • Masking.word (D 𝒜) w x := by
  induction w with
  | nil => intro q x; rfl
  | cons a w ih =>
    intro q x
    have : D 𝒜 a (q • x) = q • D 𝒜 a x := (deriv (a ∘ₗ euler (degree 𝒜))).map_smul q x
    simp only [Masking.word, this, ih]

/-- The elements killed by all words of length at least `n`. -/
noncomputable def killed (𝒜 : ℕ → Submodule ℚ B) [GradedAlgebra 𝒜] (n : ℕ) : Submodule ℚ B where
  carrier := {x | ∀ w : List (B →ₗ[ℚ] ℚ), n ≤ w.length → Masking.word (D 𝒜) w x = 0}
  add_mem' h k w hw := by rw [word_add, h w hw, k w hw, add_zero]
  zero_mem' w _ := word_zero w
  smul_mem' q x h w hw := by rw [word_smul, h w hw, smul_zero]

theorem killed_mono {n m : ℕ} (h : n ≤ m) : killed 𝒜 n ≤ killed 𝒜 m :=
  fun _ hx w hw => hx w (h.trans hw)

theorem le_killed (c : Connected 𝒜) (n : ℕ) : 𝒜 n ≤ killed 𝒜 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx w hw
    match w, hw with
    | a :: w, hw =>
      have low : D 𝒜 a x ∈ ⨆ j ∈ Finset.range n, 𝒜 j :=
        deriv_lowers c (fun x y => by simp [euler_infinitesimal _ (degree_mul 𝒜) x y]) hx
      have le : (⨆ j ∈ Finset.range n, 𝒜 j) ≤ killed 𝒜 n :=
        iSup₂_le fun j hj => (ih j (Finset.mem_range.mp hj)).trans
          (killed_mono (Finset.mem_range.mp hj))
      exact le low w (by simpa using hw)

theorem nilpotent (c : Connected 𝒜) (x : B) : ∃ n, x ∈ killed 𝒜 n := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | @homogeneous n a => exact ⟨n + 1, le_killed c n a.2⟩
  | add a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨max n m, Submodule.add_mem _ (killed_mono (le_max_left _ _) hn)
      (killed_mono (le_max_right _ _) hm)⟩

/-- In a connected graded commutative Hopf algebra over `ℚ`, a nonzero factor cancels. -/
theorem cancel (c : Connected 𝒜) {p q r : B} (hr : r ≠ 0) (h : p * r = q * r) : p = q :=
  Masking.no_masking (D 𝒜)
    (fun _ hx => c.zero _ (mem_zero_of_degree 𝒜 (euler_detects _ hx)))
    (nilpotent c) hr h

/-- Independent work hides nothing. An observer is a map `ψ` of bialgebras to a connected graded commutative
Hopf algebra. If `p` and `q` look the same beside `r`, and `r` is seen, then `p` and `q` look the same. -/
theorem independent_work {H : Type*} [CommRing H] [Bialgebra ℚ H] (c : Connected 𝒜)
    (ψ : H →ₐc[ℚ] B) {p q r : H} (hr : ψ r ≠ 0) (h : ψ (p * r) = ψ (q * r)) : ψ p = ψ q :=
  cancel c hr (by simpa using h)

end Graded

set_option backward.isDefEq.respectTransparency false in
/-- The same for a connected graded bialgebra, which has an antipode. -/
theorem Connected.cancel {B : Type*} [CommRing B] [i : Bialgebra ℚ B] {𝒜 : ℕ → Submodule ℚ B}
    [g : GradedAlgebra 𝒜] (c : Connected 𝒜) {p q r : B} (hr : r ≠ 0) (h : p * r = q * r) : p = q :=
  @HopfDomain.cancel B _ c.hopf 𝒜 g c p q r hr h

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation for what is seen, from the ideal of what is not. -/
theorem cancel_unseen {B : Type*} [CommRing B] [Bialgebra ℚ B] {𝒜 : ℕ → Submodule ℚ B}
    [GradedAlgebra 𝒜] (c : Connected 𝒜) {I : Ideal B} (u : Unseen 𝒜 I) {p q r : B} (hr : r ∉ I)
    (h : p * r - q * r ∈ I) : p - q ∈ I := by
  have hr' : Ideal.Quotient.mk I r ≠ 0 := fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have h' : Ideal.Quotient.mk I p * Ideal.Quotient.mk I r =
      Ideal.Quotient.mk I q * Ideal.Quotient.mk I r := by
    rw [← map_mul, ← map_mul]; exact Ideal.Quotient.eq.mpr h
  exact Ideal.Quotient.eq.mp (@Connected.cancel (B ⧸ I) _ (quotientBialgebra c u) (qGrade 𝒜 I)
    (quotientGraded u) (quotientConnected c u) _ _ _ hr' h')

end Hopfkin.HopfDomain

#print axioms Hopfkin.HopfDomain.independent_work
#print axioms Hopfkin.HopfDomain.cancel_unseen
