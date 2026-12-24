-- P17 machine: the greedy bound for unit tasks on a finite order (Graham; Brent).
-- A round runs a nonempty set of ready events: all of them, or exactly `p`. Any such schedule
-- has at most |α| / p + S rounds when a level function into [0, S) increases along the order;
-- the rounds that run every ready event raise the least unfinished level, and the others run
-- `p` events each. With the height as level function, S bounds the number of elements on a chain.
import Mathlib.Order.KrullDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Hopfkin.Dissect.Greedy

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- the events not yet run whose predecessors have all run -/
def ready (lt : α → α → Prop) [DecidableRel lt] (D : Finset α) : Finset α :=
  univ.filter fun x => x ∉ D ∧ ∀ y, lt y x → y ∈ D

theorem mem_ready {lt : α → α → Prop} [DecidableRel lt] {D : Finset α} {x : α} :
    x ∈ ready lt D ↔ x ∉ D ∧ ∀ y, lt y x → y ∈ D := by
  simp [ready]

/-- Rounds of a greedy schedule with `p` workers: `D i` has run before round `i`, which runs
`R i`. Every round is nonempty and runs either all ready events or `p` of them. -/
theorem rounds_le (lt : α → α → Prop) [DecidableRel lt] {p n S : ℕ} (hp : 0 < p)
    (δ : α → ℕ) (hδ : ∀ ⦃x y⦄, lt y x → δ y < δ x) (hS : ∀ x, δ x < S)
    (D R : ℕ → Finset α) (h0 : D 0 = ∅)
    (hstep : ∀ i < n, D (i + 1) = D i ∪ R i)
    (hsub : ∀ i < n, R i ⊆ ready lt (D i))
    (hne : ∀ i < n, (R i).Nonempty)
    (hgreedy : ∀ i < n, R i = ready lt (D i) ∨ (R i).card = p) :
    n ≤ Fintype.card α / p + S := by
  classical
  -- `a i = 1` when round `i` runs every ready event
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun i => if R i = ready lt (D i) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, c = fun k => ∑ i ∈ range k, a i := ⟨_, rfl⟩
  have hc0 : c 0 = 0 := by simp [hc]
  have hcs : ∀ k, c (k + 1) = c k + a k := fun k => by simp [hc, sum_range_succ]
  have ha1 : ∀ i, a i ≤ 1 := fun i => by simp only [ha]; split_ifs <;> omega
  -- after the rounds before `k`, every event of level below `c k` has run
  have inv : ∀ k ≤ n, ∀ x, δ x < c k → x ∈ D k := by
    intro k
    induction k with
    | zero => intro _ x hx; omega
    | succ k ih =>
      intro hk x hx
      have hkn : k < n := hk
      rw [hstep k hkn]
      by_cases hxD : x ∈ D k
      · exact mem_union_left _ hxD
      · apply mem_union_right
        by_cases hcl : R k = ready lt (D k)
        · have hak : a k = 1 := by simp [ha, hcl]
          rw [hcl, mem_ready]
          refine ⟨hxD, fun y hy => ih hkn.le y ?_⟩
          have := hδ hy
          have := hcs k
          omega
        · have hak : a k = 0 := by simp [ha, hcl]
          have := hcs k
          exact absurd (ih hkn.le x (by omega)) hxD
  -- at most `S` rounds run every ready event
  have hcS : c n ≤ S := by
    rcases n with _ | m
    · omega
    · obtain ⟨x, hxR⟩ := hne m (by omega)
      have hxr := mem_ready.mp (hsub m (by omega) hxR)
      have h1 : ¬ δ x < c m := fun h' => hxr.1 (inv m (by omega) x h')
      have := ha1 m
      have := hcs m
      have := hS x
      omega
  -- the run events are the disjoint union of the rounds
  have hcard : ∀ k ≤ n, (D k).card = ∑ i ∈ range k, (R i).card := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      have hdisj : Disjoint (D k) (R k) := by
        rw [disjoint_left]
        intro x hxD hxR
        exact (mem_ready.mp (hsub k hkn hxR)).1 hxD
      rw [hstep k hkn, sum_range_succ, ← ih hkn.le, card_union_of_disjoint hdisj]
  -- the other rounds run `p` events each
  have hb : ∀ i ∈ range n, p * (1 - a i) ≤ (R i).card := by
    intro i hi
    have hin := mem_range.mp hi
    by_cases hcl : R i = ready lt (D i)
    · simp [ha, hcl]
    · have hRp : (R i).card = p := (hgreedy i hin).resolve_left hcl
      simp [ha, hcl, hRp]
  have hsum : (∑ i ∈ range n, (1 - a i)) * p ≤ Fintype.card α := by
    rw [sum_mul]
    calc ∑ i ∈ range n, (1 - a i) * p
        = ∑ i ∈ range n, p * (1 - a i) := sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ ∑ i ∈ range n, (R i).card := sum_le_sum hb
      _ = (D n).card := (hcard n le_rfl).symm
      _ ≤ Fintype.card α := card_le_univ _
  have hdiv : ∑ i ∈ range n, (1 - a i) ≤ Fintype.card α / p :=
    (Nat.le_div_iff_mul_le hp).mpr hsum
  have hsplit : c n + ∑ i ∈ range n, (1 - a i) = n := by
    rw [hc]
    simp only
    rw [← sum_add_distrib, sum_congr rfl fun i _ => (by have := ha1 i; omega : a i + (1 - a i) = 1)]
    simp
  omega

/-- The greedy bound in a finite partial order whose chains have at most `S` elements. -/
theorem rounds_le_height [PartialOrder α] [DecidableRel (α := α) (· < ·)] {p n S : ℕ}
    (hp : 0 < p) (hS : ∀ s : LTSeries α, s.length < S)
    (D R : ℕ → Finset α) (h0 : D 0 = ∅)
    (hstep : ∀ i < n, D (i + 1) = D i ∪ R i)
    (hsub : ∀ i < n, R i ⊆ ready (· < ·) (D i))
    (hne : ∀ i < n, (R i).Nonempty)
    (hgreedy : ∀ i < n, R i = ready (· < ·) (D i) ∨ (R i).card = p) :
    n ≤ Fintype.card α / p + S := by
  have hfin : ∀ x : α, Order.height x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (ENat.coe_ne_top (Fintype.card α))
      (Order.height_le_iff'.mpr fun s _ => by exact_mod_cast s.length_lt_card.le)
  refine rounds_le (· < ·) hp (fun x => (Order.height x).toNat) ?_ ?_ D R h0 hstep hsub hne
    hgreedy
  · intro x y hxy
    have h := Order.height_strictMono hxy (lt_top_iff_ne_top.mpr (hfin y))
    rw [← ENat.coe_toNat (hfin y), ← ENat.coe_toNat (hfin x)] at h
    exact_mod_cast h
  · intro x
    show (Order.height x).toNat < S
    have hpos : 0 < S := by simpa using hS (RelSeries.singleton _ x)
    have h : Order.height x ≤ ((S - 1 : ℕ) : ℕ∞) :=
      Order.height_le_iff'.mpr fun s _ => by
        have := hS s
        exact_mod_cast (by omega : s.length ≤ S - 1)
    rw [← ENat.coe_toNat (hfin x)] at h
    have := ENat.coe_le_coe.mp h
    omega

end Hopfkin.Dissect.Greedy
