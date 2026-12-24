import Hopfkin.Dissect.OrderBialgebra
import Hopfkin.Dissect.HopfDomain
import Hopfkin.Dissect.Remainder

/-!
# The bialgebra of finite orders: its antipode, cancellation and the remainder

`H L` is connected and graded by the number of events, so it is a Hopf algebra. Independent work hides
nothing from an observer of `H L`, and the cuts of finite orders satisfy the hypotheses of `Remainder`.
-/

namespace Hopfkin.Orders
open Hopfkin.Dissect TensorProduct HopfDomain

variable {L : Type}

set_option backward.isDefEq.respectTransparency false

theorem of_mem (c : Cls L) : of c ∈ grade L (size c) := AddMonoidAlgebra.single_mem_gradeBy _ _ _

/-- A subspace that contains the orders with `n` events contains degree `n`. -/
theorem grade_le (P : Submodule ℚ (H L)) (n : ℕ) (h : ∀ c : Cls L, size c = n → of c ∈ P) :
    grade L n ≤ P := by
  intro x hx
  have e : x = Finsupp.sum x fun c a => a • of c := by
    refine (Finsupp.sum_single x).symm.trans ?_
    refine Finsupp.sum_congr fun c _ => ?_
    exact ((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _))).symm
  rw [e]
  exact Submodule.sum_mem _ fun c hc => P.smul_mem _ (h c (hx c hc))

/-- Orders are graded by their number of events, and only the empty order has none. -/
theorem connected : Connected (grade L) where
  zero x hx := by
    have : grade L 0 ≤ LinearMap.range (Algebra.linearMap ℚ (H L)) := grade_le _ _ fun c hc => by
      rw [size_eq_zero c hc, of_zero]
      exact ⟨1, map_one (algebraMap ℚ (H L))⟩
    obtain ⟨r, hr⟩ := this hx
    exact ⟨r, hr.symm⟩
  comul n x hx := by
    refine grade_le ((⨆ p ∈ Finset.antidiagonal n, LinearMap.range
      (TensorProduct.map (grade L p.1).subtype (grade L p.2).subtype)).comap
        (Coalgebra.comul (R := ℚ) (A := H L))) n (fun c hc => ?_) hx
    induction c using ind with | _ X =>
    rw [Submodule.mem_comap, comul_of]
    refine Submodule.sum_mem _ fun D _ => ?_
    refine Submodule.mem_iSup_of_mem (size (past X D.1), size (future X D.1))
      (Submodule.mem_iSup_of_mem (Finset.mem_antidiagonal.mpr ((size_cut X D.1).trans hc)) ?_)
    exact ⟨⟨_, of_mem (past X D.1)⟩ ⊗ₜ ⟨_, of_mem (future X D.1)⟩, rfl⟩
  counit n hn x hx :=
    grade_le (LinearMap.ker (Coalgebra.counit (R := ℚ) (A := H L))) n
      (fun c hc => counitHom_ne (by omega)) hx

/-- The Hopf algebra of finite orders. -/
noncomputable instance : HopfAlgebra ℚ (H L) := connected.hopf

/-- **Independent work hides nothing.** `I` holds the differences that an observation of finite orders does
not see: a graded ideal without `1` with `Δ I ⊆ I ⊗ H + H ⊗ I`. If `p ∥ r` and `q ∥ r` agree modulo `I` and `r`
is not in `I`, then `p` and `q` agree modulo `I`. -/
theorem independent_work {I : Ideal (H L)} (u : Unseen (grade L) I) {p q r : H L} (hr : r ∉ I)
    (h : p * r - q * r ∈ I) : p - q ∈ I := cancel_unseen connected u hr h

/-! ### The remainder of a division -/

/-- The product of `Remainder` is parallel composition. -/
noncomputable instance : Mul (Cls L) := ⟨parCls⟩

variable {R : Type} [CommRing R]

/-- The cuts of finite orders. -/
noncomputable def cuts (L R : Type) [CommRing R] : Middle.Cuts (Cls L) R where
  cut c f := cut c f
  eps c := if size c = 0 then 1 else 0
  counitL c f := by
    induction c using ind with | _ X =>
    refine (cut_cls X _).trans ((cutSum_left X _ fun a b h => ?_).trans ?_)
    · rw [if_neg h, zero_mul]
    · rw [map_zero, if_pos rfl, one_mul]
  counitR c f := by
    induction c using ind with | _ X =>
    refine (cut_cls X _).trans ((cutSum_right X _ fun a b h => ?_).trans ?_)
    · rw [if_neg h, zero_mul]
    · rw [map_zero, if_pos rfl, one_mul]
  assoc c f := by
    induction c using ind with | _ X =>
    refine (cut_cls X _).trans (Eq.trans ?_ (cut_cls X _).symm)
    refine Eq.trans ?_ ((cutSum_assoc X f).trans ?_)
    · exact Finset.sum_congr rfl fun B _ => cut_cls _ _
    · exact Finset.sum_congr rfl fun A _ => (cut_cls _ _).symm
  scale c r f := by
    induction c using ind with | _ X =>
    rw [cut_cls, cut_cls]; exact (Finset.mul_sum _ _ _).symm
  add c f g := by
    induction c using ind with | _ X =>
    rw [cut_cls, cut_cls, cut_cls]; exact Finset.sum_add_distrib
  exchange c d f := by
    induction c using ind with | _ X => induction d using ind with | _ Y =>
    simp only [cut_cls]; exact Finset.sum_comm
  product c d f := by
    induction c using ind with | _ X => induction d using ind with | _ Y =>
    have : cls X * cls Y = cls (X.par Y) := parCls_cls X Y
    rw [this]; simp only [cut_cls]; exact cutSum_par X Y f
  eps_mul a b := by
    have : size (a * b) = size a + size b := map_add size a b
    rw [this]
    by_cases h : size a = 0 <;> by_cases k : size b = 0 <;> simp [h, k]

/-- An order without comparable events. -/
def anti : Cls L → Prop :=
  lift (fun X => ∀ a b, X.lt a b = false) fun _ _ i => propext
    ⟨fun h a b => (i.symm.lt a b).symm.trans (h _ _), fun h a b => (i.lt a b).symm.trans (h _ _)⟩

/-- The events of `s`. -/
def mem (r : Raw L) (s : Finset (Fin r.n)) : r.ord.α → Bool := fun x : Fin r.n => decide (x ∈ s)

theorem size_mem (r : Raw L) (s : Finset (Fin r.n)) :
    size (past r.ord (mem r s)) = s.card := by
  rw [past, size_cls]
  have e : {x : Fin r.n // mem r s x = true} ≃ {x : Fin r.n // x ∈ s} :=
    Equiv.subtypeEquivRight fun x => decide_eq_true_iff
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe s))

theorem size_raw (r : Raw L) : size (cls r.ord) = r.n :=
  (size_cls _).trans (Nat.card_fin r.n)

theorem size_not_mem (r : Raw L) (s : Finset (Fin r.n)) :
    size (future r.ord (mem r s)) = r.n - s.card := by
  have a := size_cut r.ord (mem r s)
  have b := size_mem r s
  have c := size_raw r
  omega

theorem anti_mem (r : Raw L) (s : Finset (Fin r.n)) (lt : Fin r.n → Fin r.n → Bool)
    (h : ∀ i j, (∀ a ∈ s, ∀ b ∈ s, lt a b = false) → i ∈ s → j ∈ s → r.lt i j = false)
    (k : (∀ i ∈ s, ∀ j ∈ s, r.lt i j = false) → ∀ a ∈ s, ∀ b ∈ s, lt a b = false) :
    anti (past r.ord (mem r s)) ↔ Middle.Independent lt s := by
  have e : anti (past r.ord (mem r s)) =
      ∀ a b : {x : Fin r.n // mem r s x = true}, r.lt a.1 b.1 = false := lift_cls _ _ _
  rw [e]
  constructor
  · intro H
    exact k fun i hi j hj => H ⟨i, decide_eq_true hi⟩ ⟨j, decide_eq_true hj⟩
  · intro H a b
    exact h _ _ H (of_decide_eq_true a.2) (of_decide_eq_true b.2)

theorem mem_true (r : Raw L) (D : r.ord.α → Bool) :
    mem r (Finset.univ.filter fun x : Fin r.n => D x = true) = D :=
  funext fun x : Fin r.n => by simp [mem]

theorem mem_false (r : Raw L) (D : r.ord.α → Bool) :
    (fun x => !mem r (Finset.univ.filter fun x : Fin r.n => D x = false) x) = D :=
  funext fun x : Fin r.n => by cases h : D x <;> simp [mem, h]

open scoped Classical in
/-- Cuts of finite orders are enumerated by down-sets and by up-sets. -/
theorem orderCuts : Middle.OrderCuts (cuts L R) (fun c => size c) anti where
  empty c := by
    change (if size c = 0 then (1 : R) else 0) = 0 ^ size c
    by_cases h : size c = 0
    · rw [if_pos h, h, pow_zero]
    · rw [if_neg h, zero_pow h]
  ideals c := by
    induction c using indRaw with | _ r =>
    change Middle.Enumerates _ _ (size (cls r.ord)) _
    rw [size_raw]
    refine ⟨r.lt, fun s => past r.ord (mem r s), fun s => future r.ord (mem r s),
      r.strict, fun f => (cut_cls r.ord f).trans ?_, fun s => ⟨size_mem r s, size_not_mem r s,
        anti_mem r s r.lt (fun i j H hi hj => H i hi j hj) id⟩⟩
    refine Finset.sum_bij' (fun D _ => Finset.univ.filter fun x : Fin r.n => D.1 x = true)
      (fun s hs => ⟨mem r s, fun x y l hy => decide_eq_true
        ((Finset.mem_filter.mp hs).2 x y l (of_decide_eq_true hy))⟩) ?_ ?_ ?_ ?_ ?_
    · intro D _
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun x y l hy => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2 x y l (Finset.mem_filter.mp hy).2⟩
    · intro _ _; exact Finset.mem_univ _
    · intro D _; exact Subtype.ext (mem_true r D.1)
    · intro s _; exact Finset.ext fun x => by simp [mem]
    · intro D _
      exact congrArg (fun E => f (past r.ord E) (future r.ord E)) (mem_true r D.1).symm
  filters c := by
    induction c using indRaw with | _ r =>
    change Middle.Enumerates _ _ (size (cls r.ord)) _
    rw [size_raw]
    refine ⟨fun i j => r.lt j i, fun s => past r.ord (mem r s),
      fun s => future r.ord (mem r s),
      ⟨r.strict.1, fun x y z h k => r.strict.2 z y x k h⟩, fun f => (cut_cls r.ord fun a b => f b a).trans ?_,
      fun s => ⟨size_mem r s, size_not_mem r s,
        anti_mem r s _ (fun i j H hi hj => H j hj i hi) fun H a ha b hb => H b hb a ha⟩⟩
    refine Finset.sum_bij' (fun D _ => Finset.univ.filter fun x : Fin r.n => D.1 x = false)
      (fun s hs => ⟨fun x => !mem r s x, fun x y l hy => by
        have h := (Finset.mem_filter.mp hs).2 y x l
        change (!mem r s x) = true
        cases e : mem r s x
        · rfl
        · have k : mem r s y = true := decide_eq_true (h (of_decide_eq_true e))
          exact absurd hy (by simp [k])⟩) ?_ ?_ ?_ ?_ ?_
    · intro D _
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun x y l hy => ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hy := (Finset.mem_filter.mp hy).2
      cases e : D.1 x
      · rfl
      · exact absurd (D.2 y x l e) (by simp [hy])
    · intro _ _; exact Finset.mem_univ _
    · intro D _; exact Subtype.ext (mem_false r D.1)
    · intro s _; exact Finset.ext fun x => by simp [mem]
    · intro D _
      have b := mem_false r D.1
      have a : (fun x => !D.1 x) = mem r (Finset.univ.filter fun x : Fin r.n => D.1 x = false) :=
        funext fun x => (congrArg (!·) (congrFun b x)).symm.trans (Bool.not_not _)
      exact congrArg₂ f (congrArg (fun E => cls (r.ord.res E)) a)
        (congrArg (fun E => cls (r.ord.res E)) b.symm)

/-- **Characterisation by a remainder**, for finite orders. -/
theorem remainder {D : Middle.Kernel (Cls L) R} (hd : Middle.Stable (cuts L R) D) (a : R) :
    (∀ b : R, (fun x => D x fun l r => Middle.sizeChar (fun c => size c) b l *
      Middle.sizeChar (fun c => size c) a r) = Middle.sizeChar (fun c => size c) b) ↔
    D = Middle.mark (cuts L R) (Middle.middleWeight (fun c => size c) anti (-a)) :=
  Middle.remainder_iff orderCuts hd a

end Hopfkin.Orders

#print axioms Hopfkin.Orders.independent_work
#print axioms Hopfkin.Orders.remainder
