-- P17, one-hole chain rule (paper `cor:tau`, second half). `ChainRule.compPay` gives
-- F_{p∘q} ≃ F_p ∘ τ_q. Restricting to exactly one running event:
--   F¹_{p∘q} ≃ Σ i, (states of p, each block j with a τ_{q_j}-payload, block i running exactly
--                    one event and every other block running none)            (`chainDeriv`).
-- This is ∂_i F_p evaluated at (τ_{q_j}.done, τ_{q_j}.active with nothing running,
-- τ_{q_j}.pending), times F¹_{q_i}: the marked block is in progress (`chainDeriv_marked`).
-- On a chain p no other block is in progress (`chainDeriv_chain`), which is McBride's rule.
import Hopfkin.Dissect.ChainRule

namespace Hopfkin.Dissect

open Classical

/-- number of running positions -/
noncomputable def nrun {γ : Type} [Fintype γ] (b : γ → Prog) : ℕ :=
  (Finset.univ.filter fun x => b x = .active).card

theorem cls_of_nrun {γ : Type} [Fintype γ] (b : γ → Prog) (h : nrun b ≠ 0) :
    cls b = .active := by
  obtain ⟨x, hx⟩ : ∃ x, b x = .active := by
    by_contra hc
    push_neg at hc
    exact h (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => hc x))
  unfold cls
  split_ifs with h1 h2
  · rw [h1 x] at hx; cases hx
  · rw [h2 x] at hx; cases hx
  · rfl

/-- a sum of naturals is one iff exactly one summand is one and the rest vanish -/
noncomputable def sumOneEquiv {α X : Type} [Fintype α] [DecidableEq α] (f : X → α → ℕ) :
    {x : X // ∑ j, f x j = 1} ≃ Σ i : α, {x : X // ∀ j, f x j = if j = i then 1 else 0} :=
  have ex : ∀ x : X, ∑ j, f x j = 1 → ∃ i, ∀ j, f x j = if j = i then 1 else 0 := by
    intro x h
    obtain ⟨i, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
    have hsplit := Finset.add_sum_erase Finset.univ (f x) (Finset.mem_univ i)
    rw [h] at hsplit
    have h1 : f x i = 1 := by omega
    have hr : ∑ j ∈ Finset.univ.erase i, f x j = 0 := by omega
    refine ⟨i, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [h1]
    · simp only [hj, if_false]
      exact (Finset.sum_eq_zero_iff.mp hr) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have uniq : ∀ (x : X) (i i' : α), (∀ j, f x j = if j = i then 1 else 0) →
      (∀ j, f x j = if j = i' then 1 else 0) → i = i' := by
    intro x i i' h h'
    have := (h i).symm.trans (h' i)
    by_contra hne
    simp [hne] at this
  { toFun := fun x => ⟨Classical.choose (ex x.1 x.2), x.1, Classical.choose_spec (ex x.1 x.2)⟩
    invFun := fun y => ⟨y.2.1, by simp [y.2.2]⟩
    left_inv := fun _ => rfl
    right_inv := fun y => by
      obtain ⟨i, x, hx⟩ := y
      refine Sigma.subtype_ext ?_ rfl
      dsimp only
      exact uniq x _ i (Classical.choose_spec (ex x (by simp [hx]))) hx }

variable {α : Type} {β : α → Type} [DecidableEq α] [Fintype α] [∀ i, Fintype (β i)]
  {lp : α → α → Bool} {lq : ∀ i, β i → β i → Bool} {D A P : Type}

omit [DecidableEq α] in
theorem nrun_sigma (c : (Σ i, β i) → Prog) : nrun c = ∑ i, nrun (blk c i) := by
  unfold nrun blk
  rw [← Finset.card_sigma]
  congr 1
  ext ⟨i, x⟩
  simp

/-- **One-hole chain rule**: one running event in `p ∘ q` is one block `i` running one event,
the other blocks running none, glued by a state of `p`. -/
noncomputable def chainDeriv (hne : ∀ i, Nonempty (β i)) :
    {g : G (lexR lp lq) D A P // nrun g.1.1 = 1} ≃
      Σ i : α, {h : Σ c : Cell lp, ∀ j, Tau (lq j) D A P (c.1 j) //
        ∀ j, nrun (h.2 j).1.1.1 = if j = i then 1 else 0} :=
  ((compPay hne).subtypeEquiv fun g => by rw [nrun_sigma]; exact Iff.rfl).trans
    (sumOneEquiv fun (h : Σ c : Cell lp, ∀ j, Tau (lq j) D A P (c.1 j)) j => nrun (h.2 j).1.1.1)

omit [Fintype α] in
/-- the marked block is in progress in the outer state: the derivative `∂_i F_p` -/
theorem chainDeriv_marked {i : α} (h : Σ c : Cell lp, ∀ j, Tau (lq j) D A P (c.1 j))
    (hh : ∀ j, nrun (h.2 j).1.1.1 = if j = i then 1 else 0) : h.1.1 i = .active := by
  rw [← (h.2 i).2]
  exact cls_of_nrun _ (by rw [hh i]; simp)

omit [Fintype α] in
/-- **Chains give McBride's rule**: on a chain `p` no other block is in progress, so the
derivative does not see the blocks that are in progress with nothing running. -/
theorem chainDeriv_chain (hp : ∀ i j, i ≠ j → lp i j = true ∨ lp j i = true) {i : α}
    (h : Σ c : Cell lp, ∀ j, Tau (lq j) D A P (c.1 j))
    (hh : ∀ j, nrun (h.2 j).1.1.1 = if j = i then 1 else 0) (j : α) (hj : j ≠ i) :
    h.1.1 j ≠ .active := by
  intro ha
  have hi := chainDeriv_marked h hh
  rcases hp i j (Ne.symm hj) with h' | h'
  · rw [h.1.antichain hi ha] at h'; cases h'
  · rw [h.1.antichain ha hi] at h'; cases h'

end Hopfkin.Dissect
