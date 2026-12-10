-- P17, Δ8 3(d) / Δ9 C5: one execution class. A run of the machine on a finite order evaluates
-- each position once, never before a position below it: a list with no repeats, covering every
-- position, in which no later element is below an earlier one (a linear extension).
--   * `runs_connected`: any two runs are connected by swaps of adjacent incomparable steps;
--   * `swap_run`: a swap of adjacent incomparable steps turns a run into a run;
--   * `swap_square`: at every such swap, the state with the common prefix done and both swapped
--     positions active is a cell. So each swap crosses a filled 2-cell (its four faces are the
--     prefix, the prefix plus either step, and the prefix plus both), and the state space has a
--     single execution class.
-- With 3(d)'s `grow_swap`, this is the missing step of "the growth fold depends only on the order".
-- Contrast, outside our model: two effects that commute but cannot overlap (a mutex). Their state
-- space is the boundary of a square without its interior; the two interleavings are not
-- connected through a 2-cell, so there are two execution classes. In our model two incomparable
-- positions always have the filled square (`swap_square`).
import Hopfkin.Dissect.Cell
import Mathlib.Logic.Relation

namespace Hopfkin.Dissect

variable {α : Type} (lt : α → α → Bool)

/-- no later element is below an earlier one -/
abbrev Ext (l : List α) : Prop := l.Pairwise fun x y => lt y x = false

/-- a (complete) run -/
structure IsRun (l : List α) : Prop where
  nodup : l.Nodup
  cover : ∀ x, x ∈ l
  ext : Ext lt l

/-- swapping two adjacent incomparable steps -/
inductive Swap : List α → List α → Prop
  | mk (as bs : List α) (x y : α) : lt x y = false → lt y x = false →
      Swap (as ++ x :: y :: bs) (as ++ y :: x :: bs)

variable {lt}

theorem Swap.cons {l l' : List α} (z : α) (h : Swap lt l l') : Swap lt (z :: l) (z :: l') := by
  obtain ⟨as, bs, x, y, h1, h2⟩ := h
  exact Swap.mk (z :: as) bs x y h1 h2

theorem swaps_cons {l l' : List α} (z : α) (h : Relation.ReflTransGen (Swap lt) l l') :
    Relation.ReflTransGen (Swap lt) (z :: l) (z :: l') :=
  Relation.ReflTransGen.lift (z :: ·) (fun _ _ => Swap.cons z) h

/-- move `x` to the front past steps incomparable to it -/
theorem bubble (x : α) (bs : List α) :
    ∀ as : List α, (∀ a ∈ as, lt a x = false ∧ lt x a = false) →
      Relation.ReflTransGen (Swap lt) (as ++ x :: bs) (x :: (as ++ bs))
  | [], _ => .refl
  | a :: as, h => by
    have ih := swaps_cons a (bubble x bs as fun b hb => h b (List.mem_cons_of_mem a hb))
    have hs : Swap lt (a :: x :: (as ++ bs)) (x :: a :: (as ++ bs)) :=
      Swap.mk [] _ a x (h a (List.mem_cons_self ..)).1 (h a (List.mem_cons_self ..)).2
    exact ih.tail hs

/-- **any two orderings of the same steps, both respecting the order, are connected by swaps** -/
theorem swaps_of_perm : ∀ (l₂ l₁ : List α), l₁.Perm l₂ → l₁.Nodup → Ext lt l₁ → Ext lt l₂ →
    Relation.ReflTransGen (Swap lt) l₁ l₂
  | [], l₁, hp, _, _, _ => by rw [hp.eq_nil]
  | x :: t, l₁, hp, hn, h₁, h₂ => by
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem (hp.symm.subset (List.mem_cons_self ..))
    have hx : x ∉ as := fun h => by
      have := (List.nodup_append.1 hn).2.2 x h x (List.mem_cons_self ..); exact this rfl
    have hinc : ∀ a ∈ as, lt a x = false ∧ lt x a = false := by
      intro a ha
      refine ⟨?_, (List.pairwise_append.1 h₁).2.2 a ha x (List.mem_cons_self ..)⟩
      have hat : a ∈ t := by
        have : a ∈ x :: t := hp.subset (List.mem_append_left _ ha)
        rcases List.mem_cons.1 this with e | e
        · exact absurd (e ▸ ha) hx
        · exact e
      exact (List.pairwise_cons.1 h₂).1 a hat
    have hsub : (as ++ bs).Sublist (as ++ x :: bs) :=
      (List.Sublist.refl as).append (List.sublist_cons_self x bs)
    have hp' : (as ++ bs).Perm t :=
      (List.Perm.cons_inv (List.perm_middle.symm.trans hp))
    exact (bubble x bs as hinc).trans (swaps_cons x
      (swaps_of_perm t (as ++ bs) hp' (hn.sublist hsub) (h₁.sublist hsub) (List.pairwise_cons.1 h₂).2))

/-- **one execution class** -/
theorem runs_connected [Fintype α] {l₁ l₂ : List α} (h₁ : IsRun lt l₁) (h₂ : IsRun lt l₂) :
    Relation.ReflTransGen (Swap lt) l₁ l₂ :=
  swaps_of_perm l₂ l₁ ((List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).2 fun x =>
    ⟨fun _ => h₂.cover x, fun _ => h₁.cover x⟩) h₁.nodup h₁.ext h₂.ext

/-- swaps keep runs -/
theorem swap_run {l l' : List α} (hs : Swap lt l l') (h : IsRun lt l) : IsRun lt l' := by
  obtain ⟨as, bs, x, y, hxy, hyx⟩ := hs
  have hp : (as ++ x :: y :: bs).Perm (as ++ y :: x :: bs) :=
    List.Perm.append_left as (List.Perm.swap y x bs)
  refine ⟨hp.nodup_iff.1 h.nodup, fun z => hp.subset (h.cover z), ?_⟩
  have he := h.ext
  simp only [Ext, List.pairwise_append, List.pairwise_cons, List.mem_cons] at he ⊢
  obtain ⟨hA, ⟨hx1, hy1, hB⟩, hX⟩ := he
  refine ⟨hA, ⟨fun z hz => ?_, fun z hz => hx1 z (Or.inr hz), hB⟩, fun a ha z hz => ?_⟩
  · rcases hz with rfl | hz
    · exact hxy
    · exact hy1 z hz
  · exact hX a ha z (by rcases hz with h | h | h <;> simp [h])

variable [DecidableEq α]

/-- the square crossed by a swap: the prefix done, the two steps active, the rest pending -/
def square (as : List α) (x y : α) (z : α) : Prog :=
  if z ∈ as then .done else if z = x ∨ z = y then .active else .pending

/-- **each swap crosses a filled 2-cell** -/
theorem swap_square (hirr : ∀ z, lt z z = false) {as bs : List α} {x y : α}
    (h : IsRun lt (as ++ x :: y :: bs)) (hxy : lt x y = false) (hyx : lt y x = false) :
    IsCell lt (square as x y) := by
  intro u v huv hv
  have he := h.ext
  simp only [Ext, List.pairwise_append, List.pairwise_cons, List.mem_cons] at he
  obtain ⟨-, ⟨hx1, hy1, -⟩, hX⟩ := he
  have hu := h.cover u
  simp only [List.mem_append, List.mem_cons] at hu
  unfold square at hv ⊢
  by_cases hua : u ∈ as
  · simp [hua]
  exfalso
  by_cases hva : v ∈ as
  · rcases hu with hu | rfl | rfl | hu
    · exact hua hu
    · rw [hX v hva u (Or.inl rfl)] at huv; cases huv
    · rw [hX v hva u (Or.inr (Or.inl rfl))] at huv; cases huv
    · rw [hX v hva u (Or.inr (Or.inr hu))] at huv; cases huv
  · have hv' : v = x ∨ v = y := by
      by_contra hn; simp [hva, hn] at hv
    rcases hu with hu | rfl | rfl | hu
    · exact hua hu
    · rcases hv' with rfl | rfl
      · rw [hirr] at huv; cases huv
      · rw [hxy] at huv; cases huv
    · rcases hv' with rfl | rfl
      · rw [hyx] at huv; cases huv
      · rw [hirr] at huv; cases huv
    · rcases hv' with rfl | rfl
      · rw [hx1 u (Or.inr hu)] at huv; cases huv
      · rw [hy1 u hu] at huv; cases huv

end Hopfkin.Dissect
