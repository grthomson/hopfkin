-- P17, A4: frozen-hole counts. `h(d)` = configurations of `T d` reachable with the leftmost leaf
-- frozen (by `reach_config`: the hole is pending). From the label transport of the natural isos
-- (`configRuleL`, `configParL`, `configSeqL`): `h(d+1) = h(d)·a(d)` for `T_{d+1} = r(T_d ∥ T_d)`,
-- `a(d) = #Config(T_d)`, so `h = 1, 2, 10, 260`; and `h = 1` at every depth for `S_{d+1} = r(S_d ; S_d)`.
import Hopfkin.Dissect.Machine
import Hopfkin.Dissect.Tests
import Mathlib.SetTheory.Cardinal.Finite

namespace Hopfkin.Dissect

open SP

variable (p q t : SP)

/-- the root of `rule r t` never helps a premise hole: `rule` adds only the all-done state -/
theorem card_hole_rule (ht : ∀ s : Shape t, Pos t s) :
    Nat.card {x : ConfigT (.rule 0 t) // statC x.2 (.inl (ht x.1)) = .pending} =
      Nat.card {y : ConfigT t // statC y.2 (ht y.1) = .pending} := by
  let Q : ConfigT t ⊕ Shape t → Prop :=
    Sum.elim (fun y => statC y.2 (ht y.1) = .pending) fun _ => False
  have e : {y // Q y} ≃ {x : ConfigT (.rule 0 t) // statC x.2 (.inl (ht x.1)) = .pending} :=
    (configRule t 0).symm.subtypeEquiv fun
      | .inl ⟨s, c⟩ => Iff.of_eq (congrArg (· = Prog.pending)
          ((configRuleL t 0).lab_eq (.inl ⟨s, c⟩) (.inl (ht s)))).symm
      | .inr a => iff_of_false id fun h => by
          cases ((configRuleL t 0).lab_eq (.inr a) (.inl (ht a))).symm.trans h
  have : IsEmpty {b : Shape t // Q (.inr b)} := ⟨fun b => b.2⟩
  rw [← Nat.card_congr e, Nat.card_congr Equiv.subtypeSum, Nat.card_sum,
    Nat.card_of_isEmpty (α := {b // Q (.inr b)}),
    add_zero]
  rfl

/-- `∥`: a hole on the left multiplies by all configurations on the right -/
theorem card_hole_par (hp : ∀ s : Shape p, Pos p s) :
    Nat.card {y : ConfigT (.par p q) // statC y.2 (.inl (hp y.1.1)) = .pending} =
      Nat.card {x : ConfigT p // statC x.2 (hp x.1) = .pending} * Nat.card (ConfigT q) := by
  have e : {w : ConfigT p × ConfigT q // statC w.1.2 (hp w.1.1) = .pending} ≃
      {y : ConfigT (.par p q) // statC y.2 (.inl (hp y.1.1)) = .pending} :=
    (configParT p q).symm.subtypeEquiv fun
      | (⟨s, c⟩, ⟨s', c'⟩) => Iff.of_eq (congrArg (· = Prog.pending)
          ((configParL p q).lab_eq (⟨s, c⟩, ⟨s', c'⟩) (.inl (hp s)))).symm
  exact (Nat.card_congr e).symm.trans ((Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun x : ConfigT p => statC x.2 (hp x.1) = .pending))).trans (Nat.card_prod _ _))

/-- `;`: a hole on the left forces the right to be all pending -/
theorem card_hole_seq (hp : ∀ s : Shape p, Pos p s) :
    Nat.card {y : ConfigT (.seq p q) // statC y.2 (.inl (hp y.1.1)) = .pending} =
      Nat.card {x : ConfigT p // statC x.2 (hp x.1) = .pending} * Nat.card (Shape q) := by
  let Q : ConfigT p × Shape q ⊕ Shape p × ConfigNET q → Prop :=
    Sum.elim (fun w => statC w.1.2 (hp w.1.1) = .pending) fun _ => False
  have e : {w // Q w} ≃ {y : ConfigT (.seq p q) // statC y.2 (.inl (hp y.1.1)) = .pending} :=
    (configSeqT p q).symm.subtypeEquiv fun
      | .inl (⟨s, c⟩, b) => Iff.of_eq (congrArg (· = Prog.pending)
          ((configSeqL p q).lab_eq (.inl (⟨s, c⟩, b)) (.inl (hp s)))).symm
      | .inr (a, ⟨b, c⟩) => iff_of_false id fun h => by
          cases ((configSeqL p q).lab_eq (.inr (a, ⟨b, c⟩)) (.inl (hp a))).symm.trans h
  have : IsEmpty {b : Shape p × ConfigNET q // Q (.inr b)} := ⟨fun b => b.2⟩
  rw [← Nat.card_congr e, Nat.card_congr Equiv.subtypeSum, Nat.card_sum,
    Nat.card_of_isEmpty (α := {b // Q (.inr b)}),
    add_zero]
  exact (Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun x : ConfigT p => statC x.2 (hp x.1) = .pending))).trans (Nat.card_prod _ _)

/-! ### The trees `T` (parallel premises) and `S` (sequential premises) -/

/-- configurations of `T d` with the hole (leftmost leaf) frozen -/
noncomputable def hT (d : ℕ) : ℕ := Nat.card {x : ConfigT (T d) // statC x.2 (holeT d x.1) = .pending}
noncomputable def hS (d : ℕ) : ℕ := Nat.card {x : ConfigT (S d) // statC x.2 (holeS d x.1) = .pending}
noncomputable def aT (d : ℕ) : ℕ := Nat.card (ConfigT (T d))

/-- `hT d` counts exactly the configurations the machine reaches with the hole frozen -/
theorem hT_reach (d : ℕ) (x : ConfigT (T d)) :
    Reach (ord (T d) x.1) (fun i => decide (i = holeT d x.1)) allPending (statB x.2.1) ↔
      statC x.2 (holeT d x.1) = .pending := by
  rw [reach_config (ord_strict _ _)]
  simp only [decide_eq_true_eq, forall_eq, statC, statB]
  cases x.2.1 (holeT d x.1) <;> simp [x.2.2]

/-- **frozen-hole recursion** `h(d+1) = h(d)·a(d)` -/
theorem hT_succ (d : ℕ) : hT (d + 1) = hT d * aT d :=
  (card_hole_rule (.par (T d) (T d)) fun s => .inl (holeT d s.1)).trans
    (card_hole_par (T d) (T d) (holeT d))

theorem card_shape_S : ∀ d, Nat.card (Shape (S d)) = 1
  | 0 => (Nat.card_unique : Nat.card Unit = 1)
  | d + 1 => by
    change Nat.card (Shape (S d) × Shape (S d)) = 1
    rw [Nat.card_prod, card_shape_S d]

/-- in sequence: `h = 1` at every depth -/
theorem hS_succ (d : ℕ) : hS (d + 1) = hS d := by
  have := (card_hole_rule (.seq (S d) (S d)) fun s => .inl (holeS d s.1)).trans
    (card_hole_seq (S d) (S d) (holeS d))
  rw [card_shape_S, mul_one] at this
  exact this

theorem hS_zero : hS 0 = 1 := by rw [hS, Nat.card_eq_fintype_card]; decide
theorem hS_eq_one : ∀ d, hS d = 1
  | 0 => hS_zero
  | d + 1 => (hS_succ d).trans (hS_eq_one d)

theorem hT_values : hT 0 = 1 ∧ hT 1 = 2 ∧ hT 2 = 10 ∧ hT 3 = 260 := by
  have h0 : hT 0 = 1 := by rw [hT, Nat.card_eq_fintype_card]; decide
  have a0 : aT 0 = 2 := by rw [aT, Nat.card_eq_fintype_card]; decide
  have a1 : aT 1 = 5 := by rw [aT, Nat.card_eq_fintype_card]; exact configs_T.1
  have a2 : aT 2 = 26 := by rw [aT, Nat.card_eq_fintype_card]; exact configs_T.2
  have h1 : hT 1 = 2 := by rw [hT_succ, h0, a0]
  have h2 : hT 2 = 10 := by rw [hT_succ, h1, a1]
  exact ⟨h0, h1, h2, by rw [hT_succ, h2, a2]⟩

end Hopfkin.Dissect
