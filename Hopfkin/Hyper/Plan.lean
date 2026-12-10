-- Plans as finite labelled DAGs, cuts as order ideals (P1), and plan maps (P1b).
-- No Hopf algebra objects: every identity is a bijection or a card equality on finsets of nodes.
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace Hopfkin

/-- A plan: nodes are rule applications, fillers or events; `j ∈ kids i` says piece `j` must be
done before its parent `i`. Kids have smaller indices, so the plan is acyclic. -/
structure Plan (α : Type) where
  n    : Nat
  lab  : Fin n → α
  kids : Fin n → List (Fin n)
  acyc : ∀ i, ∀ j ∈ kids i, j < i

namespace Plan

variable {α β : Type} (P : Plan α)

/-- descendants within depth `k` -/
def belowF : Nat → Fin P.n → Finset (Fin P.n)
  | 0, _ => ∅
  | k + 1, i => (P.kids i).toFinset.biUnion fun j => insert j (belowF k j)

/-- everything `i` depends on (transitive closure of `kids`; depth `n` suffices) -/
def below (i : Fin P.n) : Finset (Fin P.n) := P.belowF P.n i

/-- a cut: an order ideal, the pending pieces (call-by-value reading) -/
def IsCut (D : Finset (Fin P.n)) : Prop := ∀ i ∈ D, P.below i ⊆ D

instance : DecidablePred P.IsCut := fun D => by unfold IsCut; infer_instance

def cuts : Finset (Finset (Fin P.n)) := Finset.univ.powerset.filter P.IsCut

@[simp] theorem mem_cuts {P : Plan α} {D : Finset (Fin P.n)} : D ∈ P.cuts ↔ P.IsCut D := by
  simp [cuts]

/-! ### `below` -/

variable {P}

theorem mem_belowF_succ {k : Nat} {i x : Fin P.n} :
    x ∈ P.belowF (k + 1) i ↔ ∃ j ∈ P.kids i, x = j ∨ x ∈ P.belowF k j := by
  simp [belowF]

theorem belowF_mono : ∀ {k k' : Nat}, k ≤ k' → ∀ i, P.belowF k i ⊆ P.belowF k' i
  | 0, _, _, _ => by simp [belowF]
  | k + 1, k' + 1, h, i => by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_belowF_succ.mp hx
    exact mem_belowF_succ.mpr ⟨j, hj, hx.imp id fun hx => belowF_mono (by omega) j hx⟩
  | _ + 1, 0, h, _ => by omega

theorem belowF_lt : ∀ {k : Nat} {i x : Fin P.n}, x ∈ P.belowF k i → x < i
  | 0, _, _, hx => by simp [belowF] at hx
  | k + 1, i, x, hx => by
    obtain ⟨j, hj, rfl | hx⟩ := mem_belowF_succ.mp hx
    · exact P.acyc i _ hj
    · exact lt_trans (belowF_lt hx) (P.acyc i j hj)

/-- depth `i` already reaches everything below `i` -/
theorem belowF_sat : ∀ (m : Nat) (i : Fin P.n), i.val = m → ∀ k, P.belowF k i ⊆ P.belowF m i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi k x hx
    cases k with
    | zero => simp [belowF] at hx
    | succ k =>
      obtain ⟨j, hj, hx⟩ := mem_belowF_succ.mp hx
      have hji : j.val < m := hi ▸ P.acyc i j hj
      have hx' : x ∈ P.belowF (j.val + 1) i :=
        mem_belowF_succ.mpr ⟨j, hj, hx.imp id fun hx => ih j.val hji j rfl k hx⟩
      exact belowF_mono (by omega) i hx'

theorem belowF_sub_below (k : Nat) (i : Fin P.n) : P.belowF k i ⊆ P.below i :=
  (belowF_sat i.val i rfl k).trans (belowF_mono i.isLt.le i)

theorem below_lt {i x : Fin P.n} (hx : x ∈ P.below i) : x < i := belowF_lt hx

theorem kid_below {i j : Fin P.n} (h : j ∈ P.kids i) : j ∈ P.below i :=
  belowF_sub_below 1 i (mem_belowF_succ.mpr ⟨j, h, Or.inl rfl⟩)

theorem belowF_trans : ∀ {k : Nat} {i j : Fin P.n}, j ∈ P.belowF k i →
    ∀ m x, x ∈ P.belowF m j → x ∈ P.belowF (m + k) i
  | 0, _, _, hj, _, _, _ => by simp [belowF] at hj
  | k + 1, i, j, hj, m, x, hx => by
    obtain ⟨c, hc, rfl | hj⟩ := mem_belowF_succ.mp hj
    · exact belowF_mono (by omega) i (mem_belowF_succ.mpr ⟨_, hc, Or.inr hx⟩)
    · exact mem_belowF_succ.mpr ⟨c, hc, Or.inr (belowF_trans hj m x hx)⟩

theorem below_trans {i j x : Fin P.n} (hj : j ∈ P.below i) (hx : x ∈ P.below j) :
    x ∈ P.below i :=
  belowF_sub_below _ i (belowF_trans hj _ x hx)

/-- **Cuts are the `kids`-closed sets.** -/
theorem isCut_iff_kids {D : Finset (Fin P.n)} :
    P.IsCut D ↔ ∀ i ∈ D, ∀ j ∈ P.kids i, j ∈ D := by
  refine ⟨fun h i hi j hj => h i hi (kid_below hj), fun h => ?_⟩
  have key : ∀ k, ∀ i ∈ D, P.belowF k i ⊆ D := by
    intro k
    induction k with
    | zero => intro i _; simp [belowF]
    | succ k ih =>
      intro i hi x hx
      obtain ⟨j, hj, rfl | hx⟩ := mem_belowF_succ.mp hx
      · exact h i hi _ hj
      · exact ih j (h i hi j hj) hx
  exact fun i hi => key P.n i hi

/-! ### P1. Cut calculus -/

variable (P)

theorem cut_empty : P.IsCut ∅ := by simp [IsCut]
theorem cut_univ : P.IsCut Finset.univ := fun _ _ => Finset.subset_univ _

variable {P}

theorem cut_union {D E : Finset (Fin P.n)} (hD : P.IsCut D) (hE : P.IsCut E) :
    P.IsCut (D ∪ E) := by
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact (hD i hi).trans Finset.subset_union_left
  · exact (hE i hi).trans Finset.subset_union_right

theorem cut_inter {D E : Finset (Fin P.n)} (hD : P.IsCut D) (hE : P.IsCut E) :
    P.IsCut (D ∩ E) := by
  intro i hi
  rw [Finset.mem_inter] at hi
  exact Finset.subset_inter (hD i hi.1) (hE i hi.2)

/-- a cut of the sub-plan induced on `S` (induced order, no re-indexing) -/
def IsCutIn (P : Plan α) (S D : Finset (Fin P.n)) : Prop :=
  D ⊆ S ∧ ∀ i ∈ D, P.below i ∩ S ⊆ D

instance (P : Plan α) (S : Finset (Fin P.n)) : DecidablePred (P.IsCutIn S) :=
  fun D => by unfold IsCutIn; infer_instance

variable (P)

/-- **Coassociativity on node sets: staged cutting = flat cutting.** Nested pairs `D₁ ⊆ D₂` of
cuts correspond bijectively to pairs `(D₁, E)` with `D₁` a cut and `E` a cut of the sub-plan on
`D₁ᶜ`, by `(D₁, D₂) ↦ (D₁, D₂ \ D₁)` and back `(D₁, E) ↦ (D₁, D₁ ∪ E)`. -/
theorem cut_chain_equiv :
    ((P.cuts ×ˢ P.cuts).filter fun p => p.1 ⊆ p.2).card =
      ((P.cuts ×ˢ Finset.univ.powerset).filter fun p => P.IsCutIn p.1ᶜ p.2).card := by
  apply Finset.card_nbij' (fun p => (p.1, p.2 \ p.1)) (fun p => (p.1, p.1 ∪ p.2))
  · rintro ⟨D₁, D₂⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_cuts] at h
    obtain ⟨⟨h₁, h₂⟩, hsub⟩ := h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_cuts, Finset.mem_powerset,
      Finset.subset_univ, and_true, IsCutIn]
    refine ⟨h₁, fun x hx => by simp [(Finset.mem_sdiff.mp hx).2], fun i hi x hx => ?_⟩
    rw [Finset.mem_inter, Finset.mem_compl] at hx
    exact Finset.mem_sdiff.mpr ⟨h₂ i (Finset.mem_sdiff.mp hi).1 hx.1, hx.2⟩
  · rintro ⟨D₁, E⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_cuts, Finset.mem_powerset,
      Finset.subset_univ, and_true, IsCutIn] at h
    obtain ⟨h₁, hES, hE⟩ := h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_cuts]
    refine ⟨⟨h₁, fun i hi x hx => ?_⟩, Finset.subset_union_left⟩
    by_cases hx₁ : x ∈ D₁
    · exact Finset.mem_union_left _ hx₁
    rcases Finset.mem_union.mp hi with hi | hi
    · exact absurd (h₁ i hi hx) hx₁
    · exact Finset.mem_union_right _ (hE i hi (Finset.mem_inter.mpr ⟨hx, by simpa using hx₁⟩))
  · rintro ⟨D₁, D₂⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter] at h
    simp [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨D₁, E⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, IsCutIn] at h
    have hd : Disjoint D₁ E := Finset.disjoint_right.mpr fun x hx => by
      simpa using h.2.1 hx
    simp [Finset.union_sdiff_cancel_left hd]

/-! ### P1b. Plan maps -/

variable {P}

/-- **Rule ↦ rule.** An order isomorphism of plans maps cuts to cuts. -/
theorem isCut_map {Q : Plan β} (φ : Fin P.n ≃ Fin Q.n)
    (hφ : ∀ i j, j ∈ P.below i ↔ φ j ∈ Q.below (φ i)) (D : Finset (Fin P.n)) :
    P.IsCut D ↔ Q.IsCut (D.map φ.toEmbedding) := by
  constructor
  · intro h i' hi' x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
    have : φ.symm x ∈ P.below i := (hφ i (φ.symm x)).mpr (by simpa using hx)
    exact Finset.mem_map_equiv.mpr (h i hi this)
  · intro h i hi j hj
    have := h (φ i) (Finset.mem_map_of_mem _ hi) ((hφ i j).mp hj)
    simpa [Finset.mem_map_equiv] using this

theorem card_cuts_map {Q : Plan β} (φ : Fin P.n ≃ Fin Q.n)
    (hφ : ∀ i j, j ∈ P.below i ↔ φ j ∈ Q.below (φ i)) : P.cuts.card = Q.cuts.card := by
  apply Finset.card_nbij' (fun D => D.map φ.toEmbedding) (fun E => E.map φ.symm.toEmbedding)
  · intro D hD
    simp only [Finset.mem_coe, mem_cuts] at hD ⊢
    exact (isCut_map φ hφ D).mp hD
  · intro E hE
    simp only [Finset.mem_coe, mem_cuts] at hE ⊢
    have : (E.map φ.symm.toEmbedding).map φ.toEmbedding = E := by
      ext x; simp [Finset.mem_map_equiv]
    rw [isCut_map φ hφ, this]
    exact hE
  · intro D _; ext x; simp [Finset.mem_map_equiv]
  · intro E _; ext x; simp [Finset.mem_map_equiv]

end Plan

end Hopfkin
