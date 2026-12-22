import Hopfkin.Dissect.ProfileObservation
import Hopfkin.Dissect.RecursiveRun
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Hopfkin.Dissect.Middle
open Finset
open scoped Classical
variable {X R : Type} [Mul X] [CommRing R]

def Lower {n : ℕ} (lt : Fin n → Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∀ i j, lt i j = true → j ∈ s → i ∈ s

def Independent {n : ℕ} (lt : Fin n → Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, lt i j = false

/-- The only lower antichains are subsets of the minimal elements. -/
theorem cancel_lower {n : ℕ} {lt : Fin n → Fin n → Bool} (h : IsStrict lt) (a : R) :
    (∑ s ∈ univ.powerset.filter (Lower lt), if Independent lt s then
      (-a)^s.card * a^(n-s.card) else 0) = (0 : R)^n := by
  let m := univ.filter fun j => ∀ i, lt i j = false
  have eq : (univ.powerset.filter (Lower lt)).filter (Independent lt) = m.powerset := by
    ext s
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    constructor
    · rintro ⟨l,p⟩ j hj
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      cases e : lt i j
      · rfl
      · exact e.symm.trans (p i (l i j e hj) j hj)
    · intro hs
      exact ⟨fun i j e hj => absurd e (by simp [(mem_filter.mp (hs hj)).2 i]),
        fun i _ j hj => (mem_filter.mp (hs hj)).2 i⟩
  rw [← sum_filter, eq]
  calc
    _ = ∑ s ∈ m.powerset, (∏ _i ∈ s, (-1 : R)) * a^n := by
      apply sum_congr rfl
      intro s _
      have le : s.card ≤ n := by simpa using card_le_univ s
      rw [prod_const, ← neg_one_mul a, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le le]
    _ = (∏ _i ∈ m, (1 + (-1 : R))) * a^n := by rw [prod_one_add, sum_mul]
    _ = _ := by
      by_cases hn : n = 0
      · subst n; simp [m]
      · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        obtain ⟨i, _, hi⟩ := OBif.exists_min_of_strict h (fun _ => True) ⟨Classical.arbitrary _, trivial⟩
        have im : i ∈ m := mem_filter.mpr ⟨mem_univ _, fun j => by
          cases e : lt j i
          · rfl
          · exact (hi j e trivial).elim⟩
        simp [prod_const, zero_pow (card_pos.mpr ⟨i,im⟩).ne', zero_pow hn]

/-- A cut presentation on an n-element carrier. The left factor is an
induced ideal. Only the size of its complement is needed. -/
def Enumerates (deg : X → ℕ) (anti : X → Prop) (n : ℕ) (cut : (X → X → R) → R) : Prop :=
  ∃ (lt : Fin n → Fin n → Bool) (l r : Finset (Fin n) → X), IsStrict lt ∧
    (∀ f, cut f = ∑ s ∈ univ.powerset.filter (Lower lt), f (l s) (r s)) ∧
    ∀ s, deg (l s) = s.card ∧ deg (r s) = n-s.card ∧ (anti (l s) ↔ Independent lt s)

/-- The two enumerations are by ideals and by filters (ideals of the opposite order). -/
structure OrderCuts (C : Cuts X R) (deg : X → ℕ) (anti : X → Prop) : Prop where
  empty : ∀ x, C.eps x = (0 : R)^deg x
  ideals : ∀ x, Enumerates deg anti (deg x) (C.cut x)
  filters : ∀ x, Enumerates deg anti (deg x) (fun f => C.cut x fun a b => f b a)

def sizeChar (deg : X → ℕ) (a : R) (x : X) := a^deg x
noncomputable def middleWeight (deg : X → ℕ) (anti : X → Prop) (a : R) (x : X) :=
  if anti x then a^deg x else 0

variable {C : Cuts X R} {deg : X → ℕ} {anti : X → Prop}

omit [Mul X] in
theorem Enumerates.cancel {n : ℕ} {cut : (X → X → R) → R}
    (e : Enumerates deg anti n cut) (a : R) :
    cut (fun x y => middleWeight deg anti (-a) x * sizeChar deg a y) = 0^n := by
  obtain ⟨lt,l,r,h,hcut,hs⟩ := e
  rw [hcut, ← cancel_lower h a]
  apply sum_congr rfl
  intro s _
  simp [middleWeight, sizeChar, (hs s).1, (hs s).2.1, (hs s).2.2, ite_mul]

theorem OrderCuts.inverse (h : OrderCuts C deg anti) (a : R) :
    star C (middleWeight deg anti (-a)) (sizeChar deg a) = C.eps ∧
    star C (sizeChar deg a) (middleWeight deg anti (-a)) = C.eps := by
  constructor
  · funext x; exact ((h.ideals x).cancel a).trans (h.empty x).symm
  · funext x
    rw [star, h.empty]
    simp_rw [mul_comm (sizeChar deg a _)]
    exact (h.filters x).cancel a

theorem unit_left (g : X → R) : star C C.eps g = g := funext fun x => C.counitL x g
theorem unit_right (g : X → R) : star C g C.eps = g := by
  funext x; unfold star; simp_rw [mul_comm _ (C.eps _)]; exact C.counitR x g

/-- Pointwise in a, over any coefficient ring (including a polynomial ring).
The conclusion is equality of kernels on arbitrary tests. -/
theorem remainder_iff (h : OrderCuts C deg anti) {D : Kernel X R} (hd : Stable C D) (a : R) :
    (∀ b : R, (fun x => D x (fun l r => sizeChar deg b l * sizeChar deg a r)) = sizeChar deg b) ↔
    D = mark C (middleWeight deg anti (-a)) := by
  obtain ⟨ha,hb⟩ := h.inverse a
  constructor
  · intro test
    have hz : sizeChar deg (0 : R) = C.eps := funext fun x => (h.empty x).symm
    have key := test 0
    rw [hz, ← reconstruct C hd, probe, unit_left] at key
    have e := congrArg (fun f => star C f (middleWeight deg anti (-a))) key
    dsimp only at e
    rw [star_assoc, hb, unit_right, unit_left] at e
    exact (reconstruct C hd).symm.trans (congrArg (mark C) e)
  · rintro rfl b
    rw [probe, ha, unit_right]

theorem other_remainder (h : OrderCuts C deg anti) (a b : R) :
    (fun x => mark C (middleWeight deg anti (-b)) x
      (fun l r => sizeChar deg b l * sizeChar deg a r)) = sizeChar deg a := by
  rw [probe, ← star_assoc, (h.inverse b).2, unit_left]

end Hopfkin.Dissect.Middle
