-- P17, Δ5, A5b: corollaries of the dependence order.
-- (a) Refinement: an order containing the dependence order has fewer configurations, all sound.
-- (b) Rows are sound: deciding par/seq from whole effect rows (par iff every cross pair commutes)
--     refines the event-level order, so its configurations are sound checkpoints; it is strictly
--     conservative (`rows_conservative`, on the `mixed_not_seq` instance).
-- (c) Data plus effects: the transitive closure of a data relation and the dependence order. The
--     syntax → events map is an explicit assumption: `data` is any relation on the rerun log's
--     events; if it points forward in the log, the full order is strict.
import Hopfkin.Dissect.DepSP

namespace Hopfkin.Dissect

open Hopfkin List

/-! ### (a) Refinement -/

section Refine
variable {α : Type} {R R' : α → α → Bool}

/-- configurations of a finer order are configurations of the coarser one -/
def Config.coarsen (hR : ∀ x y, R x y = true → R' x y = true) (D : Config R') : Config R :=
  ⟨D.1, fun x y hxy hy => D.2 x y (hR x y hxy) hy⟩

end Refine

variable {I : Nat → Nat → Bool} {n : Nat} {lab : Fin n → Nat}

/-- **(a)** if `R` contains every relation of the dependence order, every configuration of `R`
is a sound checkpoint -/
theorem refine_checkpoint (hI : ∀ a b, I a b = I b a) {R : Fin n → Fin n → Bool}
    (hR : ∀ x y, depB I lab x y = true → R x y = true) (D : Config R) :
    IsDownset I (((finRange n).filter D.1).map lab) ((finRange n).map lab) :=
  config_checkpoint hI (D.coarsen hR)

/-! ### (b) Rows are sound -/

section Rows
variable {m k : Nat} (lab : Fin (m + k) → Nat)

/-- the two blocks' rows commute: every cross pair is independent -/
def RowsCommute (I : Nat → Nat → Bool) : Prop := ∀ i j, I (labL lab i) (labR lab j) = true

open Classical in
/-- the row order: `par` of the block orders `RL`, `RR` if the rows commute, `seq` otherwise
(transported to `Fin (m + k)`). Nesting row orders as block orders gives the order of any
series-parallel grouping of rows. -/
noncomputable def rowOrd (I : Nat → Nat → Bool) (RL : Fin m → Fin m → Bool)
    (RR : Fin k → Fin k → Bool) (x y : Fin (m + k)) : Bool :=
  (if RowsCommute lab I then parR RL RR else seqR RL RR)
    (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)

/-- the dependence order is always below the `seq` of the block orders -/
theorem depB_le_seq (u v : Fin m ⊕ Fin k)
    (h : depB I lab (finSumFinEquiv u) (finSumFinEquiv v) = true) :
    seqR (depB I (labL lab)) (depB I (labR lab)) u v = true := by
  rcases u with i | j <;> rcases v with i' | j' <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, seqR] at h ⊢
  · exact depB_iff.2 ((dep_left_iff lab).1 (depB_iff.1 h))
  · exact absurd (depB_iff.1 h) (not_dep_right_left lab i' j)
  · exact depB_iff.2 ((dep_right_iff lab).1 (depB_iff.1 h))

/-- **(b)** the row order refines the event-level dependence order, whenever its block orders
refine the blocks' dependence orders -/
theorem rowOrd_refines {RL : Fin m → Fin m → Bool} {RR : Fin k → Fin k → Bool}
    (hL : ∀ x y, depB I (labL lab) x y = true → RL x y = true)
    (hR : ∀ x y, depB I (labR lab) x y = true → RR x y = true) (x y : Fin (m + k))
    (h : depB I lab x y = true) : rowOrd lab I RL RR x y = true := by
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective y
  unfold rowOrd
  simp only [Equiv.symm_apply_apply]
  split_ifs with hc
  · rw [depB_par lab hc] at h
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [parR, Bool.false_eq_true] at h ⊢
    · exact hL _ _ h
    · exact hR _ _ h
  · have := depB_le_seq lab u v h
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [seqR, Bool.false_eq_true] at this ⊢
    · exact hL _ _ this
    · exact hR _ _ this

/-- **(b)** configurations of the row order are sound checkpoints -/
theorem rowOrd_checkpoint (hI : ∀ a b, I a b = I b a) {RL : Fin m → Fin m → Bool}
    {RR : Fin k → Fin k → Bool} (hL : ∀ x y, depB I (labL lab) x y = true → RL x y = true)
    (hR : ∀ x y, depB I (labR lab) x y = true → RR x y = true) (D : Config (rowOrd lab I RL RR)) :
    IsDownset I (((finRange (m + k)).filter D.1).map lab) ((finRange (m + k)).map lab) :=
  refine_checkpoint hI (rowOrd_refines lab hL hR) D

end Rows

/-- **(b), strictly conservative.** On `mixed_not_seq` (labels `1, 2 | 3`, only `2, 3` conflict)
the event set `{1, 2}` is a configuration of the dependence order (a sound checkpoint) but not of
the row order, which puts all of `{1, 2}` before `3` -/
theorem rows_conservative :
    DownClosed (depB mixI mixLab) (fun x => decide (x ≠ 0)) ∧
      ¬ DownClosed (rowOrd mixLab mixI (depB mixI (labL mixLab)) (depB mixI (labR mixLab)))
        (fun x => decide (x ≠ 0)) := by
  have h0 : ∀ y, ¬ Dep mixI mixLab 0 y := fun y h => by
    obtain ⟨b, ⟨-, hb⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    have : ∀ b : Fin (2 + 1), mixI (mixLab 0) (mixLab b) = true := by decide
    rw [this] at hb; cases hb
  have hrows : ¬ RowsCommute mixLab mixI := mixed_not_seq.1
  refine ⟨fun x y hxy _ => ?_, fun hD => ?_⟩
  · have hx : x ≠ 0 := fun e => by subst e; exact h0 y (depB_iff.1 hxy)
    simpa using hx
  · have e0 : finSumFinEquiv.symm (0 : Fin (2 + 1)) = Sum.inl (0 : Fin 2) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
    have e2 : finSumFinEquiv.symm (2 : Fin (2 + 1)) = Sum.inr (0 : Fin 1) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
    have h := hD 0 2 (by unfold rowOrd; rw [if_neg hrows, e0, e2]; rfl) (by decide)
    simp at h

/-! ### (c) Data plus effects -/

/-- the full order: data dependence (`data i j`: `i`'s value is used by `j`, children before
parent) together with the effect dependence order, closed transitively -/
def FullDep (data : Fin n → Fin n → Prop) (I : Nat → Nat → Bool) (lab : Fin n → Nat) :
    Fin n → Fin n → Prop :=
  Relation.TransGen fun i j => data i j ∨ Dep I lab i j

open Classical in
noncomputable def fullB (data : Fin n → Fin n → Prop) (I : Nat → Nat → Bool)
    (lab : Fin n → Nat) (i j : Fin n) : Bool :=
  decide (FullDep data I lab i j)

/-- **assumption made explicit**: if data dependence points forward in the log (the value is
computed before it is used), the full order is a strict order -/
theorem fullB_strict {data : Fin n → Fin n → Prop} (hd : ∀ i j, data i j → i < j) :
    IsStrict (fullB data I lab) := by
  have hlt : ∀ i j, FullDep data I lab i j → i < j := fun i j h => by
    induction h with
    | single h => exact h.elim (hd _ _) Dep.lt
    | tail _ h ih => exact ih.trans (h.elim (hd _ _) Dep.lt)
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_⟩
  · simp only [fullB, decide_eq_false_iff_not]; exact fun h => lt_irrefl _ (hlt _ _ h)
  · simp only [fullB, decide_eq_true_eq] at *; exact hxy.trans hyz

/-- **(c)** configurations of the full (data + effects) order are sound checkpoints -/
theorem full_checkpoint (hI : ∀ a b, I a b = I b a) (data : Fin n → Fin n → Prop)
    (D : Config (fullB data I lab)) :
    IsDownset I (((finRange n).filter D.1).map lab) ((finRange n).map lab) :=
  refine_checkpoint hI (fun x y h => by
    simp only [fullB, decide_eq_true_eq]; exact .single (.inr (depB_iff.1 h))) D

end Hopfkin.Dissect
