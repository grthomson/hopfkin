-- P17, Δ8 item 4(c)–(d): the matrix form of the cell laws. For a nonempty finite order `P`,
-- `M_P(s, t)` sums `x ^ #active` over the homomorphisms `P → Σ` (cells) with earliest status `s`
-- and latest status `t`, in the order d < a < p (codes 0, 1, 2). It lives in any commutative
-- semiring: with `x = 1` it counts cells; with `x` a formal variable (e.g. `Polynomial.X`) it is
-- graded by the number of active positions.
--   * `Mx_seq`: M_{P;Q} = M_P · R · M_Q, where R(t, s) = 1 iff (t, s) is an allowed pair;
--   * `Mx_par`: M_{P∥Q}(s, u) = Σ_{min(s₁,s₂)=s, max(t₁,t₂)=u} M_P(s₁,t₁) · M_Q(s₂,t₂) (min–max
--     convolution).
-- Read by grade (Python checked both, graded and ungraded, on all 529 pairs of posets with ≤ 3
-- elements):
--   * grade 0 (no active position: configurations): the Loday–Ronco (infinitesimal) law for `;`,
--     the bialgebra law for `∥`;
--   * grade 1 (one active position: dissections): McBride's chain rule, i.e. Joni–Rota's
--     rule for the derivative;
--   * `Q` a single position in `P ; Q`: the B₊ cocycle law (the root pending over any cell of `P`,
--     or active / done above an all-done `P`).
-- (d) Comment only: the checkpoint coproduct Σ_{D ∈ J(P)} P|D ⊗ P|Dᶜ is the Joni–Rota incidence
-- coalgebra of the configuration lattice J(P), restricted to intervals [∅, D] ⊗ [D, P].
import Hopfkin.Dissect.Classifier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace Hopfkin.Dissect

open Finset

variable {α β γ : Type} {R : Type} [CommSemiring R] (x : R)

instance {σ : Type} [Fintype α] (lt : α → α → Bool) (ok : σ → σ → Bool) (f : α → σ) :
    Decidable (IsHom lt ok f) := by unfold IsHom; infer_instance

/-- the number of active positions -/
def actN [Fintype γ] (f : γ → Prog) : Nat := ∑ a, if f a = .active then 1 else 0

/-- `M_P(s, t)` -/
def Mx [Fintype α] [DecidableEq α] [Nonempty α] (lt : α → α → Bool) (s t : Nat) : R :=
  ∑ f : α → Prog, if IsHom lt ok3 f ∧ lo f = s ∧ hi f = t then x ^ actN f else 0

/-- the allowed-pairs matrix -/
def rM (t s : Nat) : R := if okN t s then 1 else 0

/-! ### Collapsing index sums -/

section Collapse
variable [Fintype γ] (P : γ → Prop) [DecidablePred P] (k l : γ → Nat) (hk : ∀ g, k g < 3)
  (hl : ∀ g, l g < 3) (w : γ → R)
include hk hl

theorem collapse2 (c : Nat → Nat → R) :
    ∑ s ∈ range 3, ∑ t ∈ range 3, (∑ g, if P g ∧ k g = s ∧ l g = t then w g else 0) * c s t =
      ∑ g, if P g then w g * c (k g) (l g) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hP : P g
  · simp [hP, ite_and, Finset.sum_ite_eq, hk g, hl g]
  · simp [hP]

omit hk in
theorem collapseR (s : Nat) (c : Nat → R) :
    ∑ t ∈ range 3, (∑ g, if P g ∧ k g = s ∧ l g = t then w g else 0) * c t =
      ∑ g, if P g ∧ k g = s then w g * c (l g) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hP : P g ∧ k g = s
  · rw [if_pos hP, Finset.sum_eq_single (l g)]
    · rw [if_pos ⟨hP.1, hP.2, rfl⟩]
    · intro t _ ht; rw [if_neg fun h => ht h.2.2.symm, zero_mul]
    · intro h; exact absurd (mem_range.2 (hl g)) h
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun t _ => by
      rw [if_neg fun h => hP ⟨h.1, h.2.1⟩, zero_mul]

omit hl in
theorem collapseL (u : Nat) (c : Nat → R) :
    ∑ s ∈ range 3, c s * (∑ g, if P g ∧ k g = s ∧ l g = u then w g else 0) =
      ∑ g, if P g ∧ l g = u then c (k g) * w g else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hP : P g ∧ l g = u
  · rw [if_pos hP, Finset.sum_eq_single (k g)]
    · rw [if_pos ⟨hP.1, rfl, hP.2⟩]
    · intro s _ hs; rw [if_neg fun h => hs h.2.1.symm, mul_zero]
    · intro h; exact absurd (mem_range.2 (hk g)) h
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun s _ => by
      rw [if_neg fun h => hP ⟨h.1, h.2.2⟩, mul_zero]

end Collapse

/-! ### Ends and actives of a glued map -/

section Glue
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α → Prog) (h : β → Prog)

omit [Nonempty α] [Nonempty β] in
theorem actN_elim : actN (Sum.elim g h) = actN g + actN h := Fintype.sum_sum_type _

theorem lo_elim : lo (Sum.elim g h) = min (lo g) (lo h) := by
  obtain ⟨c, hc⟩ := exists_lo (Sum.elim g h)
  obtain ⟨a, ha⟩ := exists_lo g; obtain ⟨b, hb⟩ := exists_lo h
  have h1 : lo (Sum.elim g h) ≤ code (g a) := lo_le (Sum.elim g h) (.inl a)
  have h2 : lo (Sum.elim g h) ≤ code (h b) := lo_le (Sum.elim g h) (.inr b)
  rcases c with c | c
  · have := lo_le g c; change _ = code (g c) at hc; omega
  · have := lo_le h c; change _ = code (h c) at hc; omega

theorem hi_elim : hi (Sum.elim g h) = max (hi g) (hi h) := by
  obtain ⟨c, hc⟩ := exists_hi (Sum.elim g h)
  obtain ⟨a, ha⟩ := exists_hi g; obtain ⟨b, hb⟩ := exists_hi h
  have h1 : code (g a) ≤ hi (Sum.elim g h) := le_hi (Sum.elim g h) (.inl a)
  have h2 : code (h b) ≤ hi (Sum.elim g h) := le_hi (Sum.elim g h) (.inr b)
  rcases c with c | c
  · have := le_hi g c; change _ = code (g c) at hc; omega
  · have := le_hi h c; change _ = code (h c) at hc; omega

theorem lo_le_hi (f : α → Prog) : lo f ≤ hi f := by
  obtain ⟨a, -⟩ := exists_lo f; exact (lo_le f a).trans (le_hi f a)

end Glue

/-- sums over maps on `α ⊕ β` are double sums -/
theorem sum_elim [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (T : (α ⊕ β → Prog) → R) :
    ∑ f, T f = ∑ g : α → Prog, ∑ h : β → Prog, T (Sum.elim g h) :=
  (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β Prog) _ (fun p => T (Sum.elim p.1 p.2))
    fun f => by simp [Equiv.sumArrowEquivProdArrow]).trans (Fintype.sum_prod_type _)

theorem isHom_par_elim (lp : α → α → Bool) (lq : β → β → Bool) {σ : Type} (ok : σ → σ → Bool)
    (g : α → σ) (h : β → σ) :
    IsHom (parR lp lq) ok (Sum.elim g h) ↔ IsHom lp ok g ∧ IsHom lq ok h :=
  ⟨fun H => ⟨fun a b hab => H (.inl a) (.inl b) hab, fun a b hab => H (.inr a) (.inr b) hab⟩,
   fun ⟨H₁, H₂⟩ u v huv => by
    rcases u with a | a <;> rcases v with b | b
    · exact H₁ a b huv
    · simp [parR] at huv
    · simp [parR] at huv
    · exact H₂ a b huv⟩

variable [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
  (lp : α → α → Bool) (lq : β → β → Bool)

omit [DecidableEq α] [DecidableEq β] in
/-- one term of `M_{P;Q}`: a glued map is a cell iff both halves are and the glue pair is allowed -/
theorem seq_term (g : α → Prog) (h : β → Prog) (s u : Nat) :
    (if IsHom (seqR lp lq) ok3 (Sum.elim g h) ∧ lo (Sum.elim g h) = s ∧ hi (Sum.elim g h) = u
      then x ^ actN (Sum.elim g h) else 0) =
    if IsHom lp ok3 g ∧ lo g = s then
      x ^ actN g * (if IsHom lq ok3 h ∧ hi h = u then rM (hi g) (lo h) * x ^ actN h else 0)
    else 0 := by
  simp only [hom_seq, Sum.elim_comp_inl, Sum.elim_comp_inr, lo_elim, hi_elim, actN_elim, pow_add]
  by_cases hok : okN (hi g) (lo h)
  · have hle : hi g ≤ lo h := by unfold okN at hok; omega
    rw [min_eq_left ((lo_le_hi g).trans hle), max_eq_right (hle.trans (lo_le_hi h))]
    by_cases hg : IsHom lp ok3 g <;> by_cases hh : IsHom lq ok3 h <;> by_cases h1 : lo g = s <;>
      by_cases h2 : hi h = u <;> simp [hg, hh, h1, h2, hok, rM]
  · simp [hok, rM]

/-- **ordinal sum**: M_{P;Q} = M_P · R · M_Q -/
theorem Mx_seq (s u : Nat) :
    Mx x (seqR lp lq) s u = ∑ t ∈ range 3, ∑ s' ∈ range 3, Mx x lp s t * rM t s' * Mx x lq s' u := by
  have hC : ∀ t, ∑ s' ∈ range 3, Mx x lp s t * rM t s' * Mx x lq s' u = Mx x lp s t *
      ∑ h : β → Prog, if IsHom lq ok3 h ∧ hi h = u then rM t (lo h) * x ^ actN h else 0 := fun t => by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    unfold Mx
    exact collapseL (IsHom lq ok3) lo hi lo_lt (fun h => x ^ actN h) u (rM t)
  rw [Finset.sum_congr rfl fun t _ => hC t]
  unfold Mx
  rw [collapseR (IsHom lp ok3) lo hi hi_lt (fun g => x ^ actN g) s (fun t =>
    ∑ h : β → Prog, if IsHom lq ok3 h ∧ hi h = u then rM t (lo h) * x ^ actN h else 0),
    sum_elim (α := α) (β := β)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl fun h _ => seq_term x lp lq g h s u]
  by_cases hA : IsHom lp ok3 g ∧ lo g = s
  · rw [if_pos hA, Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => if_pos hA
  · rw [if_neg hA]; exact Finset.sum_eq_zero fun h _ => if_neg hA

/-- **disjoint union**: M_{P∥Q} is the min–max convolution of M_P and M_Q -/
theorem Mx_par (s u : Nat) :
    Mx x (parR lp lq) s u = ∑ s₁ ∈ range 3, ∑ t₁ ∈ range 3, ∑ s₂ ∈ range 3, ∑ t₂ ∈ range 3,
      if min s₁ s₂ = s ∧ max t₁ t₂ = u then Mx x lp s₁ t₁ * Mx x lq s₂ t₂ else 0 := by
  have hD : ∀ s₁ t₁, (∑ s₂ ∈ range 3, ∑ t₂ ∈ range 3,
      if min s₁ s₂ = s ∧ max t₁ t₂ = u then Mx x lp s₁ t₁ * Mx x lq s₂ t₂ else 0) =
      Mx x lp s₁ t₁ * ∑ h : β → Prog, if IsHom lq ok3 h then
        x ^ actN h * (if min s₁ (lo h) = s ∧ max t₁ (hi h) = u then (1 : R) else 0) else 0 :=
      fun s₁ t₁ => by
    have e : ∀ s₂ t₂, (if min s₁ s₂ = s ∧ max t₁ t₂ = u then Mx x lp s₁ t₁ * Mx x lq s₂ t₂ else 0) =
        Mx x lp s₁ t₁ * (Mx x lq s₂ t₂ * if min s₁ s₂ = s ∧ max t₁ t₂ = u then (1 : R) else 0) :=
      fun _ _ => by split_ifs <;> simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold Mx
    exact collapse2 (IsHom lq ok3) lo hi lo_lt hi_lt (fun h => x ^ actN h)
      (fun s₂ t₂ => if min s₁ s₂ = s ∧ max t₁ t₂ = u then (1 : R) else 0)
  rw [Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun t₁ _ => hD s₁ t₁]
  unfold Mx
  rw [collapse2 (IsHom lp ok3) lo hi lo_lt hi_lt (fun g => x ^ actN g) (fun s₁ t₁ =>
    ∑ h : β → Prog, if IsHom lq ok3 h then
      x ^ actN h * (if min s₁ (lo h) = s ∧ max t₁ (hi h) = u then (1 : R) else 0) else 0),
    sum_elim (α := α) (β := β)]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : IsHom lp ok3 g
  · rw [if_pos hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [isHom_par_elim, lo_elim, hi_elim, actN_elim, pow_add]
    by_cases hh : IsHom lq ok3 h <;> by_cases hc : min (lo g) (lo h) = s ∧ max (hi g) (hi h) = u <;>
      simp [hg, hh, hc]
  · rw [if_neg hg]
    exact Finset.sum_eq_zero fun h _ => if_neg fun H => hg ((isHom_par_elim _ _ _ _ _).1 H.1).1

end Hopfkin.Dissect
