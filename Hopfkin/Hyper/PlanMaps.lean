-- P1b, continued: refinement (rule ↦ block) creates cuts; extra order (lax maps) removes them.
import Hopfkin.Hyper.Plan

namespace Hopfkin

namespace Plan

variable {α : Type}

/-! ### Small plans and their cuts -/

/-- one node -/
def single : Plan Unit := ⟨1, fun _ => (), fun _ => [], by simp⟩
/-- a two-node chain: node 1 needs node 0 (a block replacing one rule) -/
def chain2 : Plan Unit :=
  ⟨2, fun _ => (), fun i => if i = 1 then [0] else [], by decide⟩
/-- two incomparable nodes -/
def pair2 : Plan Unit := ⟨2, fun _ => (), fun _ => [], by simp⟩

/-- **Refinement creates splits (smallest case).** One node has 2 cuts; the two-node chain that
refines it has 3. -/
theorem single_chain2_cuts : single.cuts.card = 2 ∧ chain2.cuts.card = 3 := by decide

/-- **Extra order removes cuts (smallest case).** Two incomparable nodes have 4 cuts; adding the
edge `0 → 1` leaves 3. -/
theorem pair2_chain2_cuts : pair2.cuts.card = 4 ∧ chain2.cuts.card = 3 := by decide

/-! ### Rule ↦ block: every node becomes a chain of two -/

variable (P : Plan α)

/-- the block of node `k` of the refinement -/
def blk (k : Fin (2 * P.n)) : Fin P.n := ⟨k.val / 2, by have := k.isLt; omega⟩

/-- **Refinement by chains of length 2.** Node `i` becomes `2i` (bottom) then `2i + 1` (top);
the bottom needs the tops of `i`'s kids, the top needs the bottom. -/
@[reducible] def refine2 : Plan α where
  n := 2 * P.n
  lab k := P.lab (P.blk k)
  kids k := if k.val % 2 = 1 then [⟨k.val - 1, by have := k.isLt; omega⟩]
    else (P.kids (P.blk k)).map fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  acyc := by
    intro k j hj
    by_cases hodd : k.val % 2 = 1
    · rw [if_pos hodd, List.mem_singleton] at hj
      subst hj; rw [Fin.lt_def]; simp only; omega
    · rw [if_neg hodd] at hj
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
      have := P.acyc _ c hc
      rw [Fin.lt_def] at this ⊢; simp only [blk] at this; simp only; omega

/-- the cut of the refinement that takes whole blocks -/
def lift (D : Finset (Fin P.n)) : Finset (Fin (2 * P.n)) := Finset.univ.filter fun k => P.blk k ∈ D

variable {P}

theorem mem_lift {D : Finset (Fin P.n)} {k : Fin (2 * P.n)} : k ∈ P.lift D ↔ P.blk k ∈ D := by
  simp [lift]

theorem blk_even (i : Fin P.n) (h : 2 * i.val < 2 * P.n) : P.blk ⟨2 * i.val, h⟩ = i :=
  Fin.ext (by simp [blk])

theorem blk_odd (i : Fin P.n) (h : 2 * i.val + 1 < 2 * P.n) : P.blk ⟨2 * i.val + 1, h⟩ = i :=
  Fin.ext (by simp only [blk]; omega)

theorem lift_isCut {D : Finset (Fin P.n)} : P.IsCut D ↔ P.refine2.IsCut (P.lift D) := by
  rw [isCut_iff_kids, isCut_iff_kids]
  constructor
  · intro h k hk j hj
    have hk' : P.blk k ∈ D := mem_lift.mp hk
    refine mem_lift.mpr ?_
    by_cases hodd : k.val % 2 = 1
    · simp only [if_pos hodd, List.mem_singleton] at hj; subst hj
      have hn2 : P.refine2.n = 2 * P.n := rfl
      have : P.blk ⟨k.val - 1, by have := k.isLt; omega⟩ = P.blk k :=
        Fin.ext (by simp only [blk]; omega)
      exact this ▸ hk'
    · simp only [if_neg hodd] at hj
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
      rw [blk_odd]
      exact h _ hk' c hc
  · intro h i hi j hj
    have hk : P.blk ⟨2 * i.val, by have := i.isLt; omega⟩ ∈ D := (blk_even i _).symm ▸ hi
    have hkid : (⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (2 * P.n)) ∈
        P.refine2.kids (⟨2 * i.val, by have := i.isLt; omega⟩ : Fin (2 * P.n)) := by
      simp only [show ¬ (2 * i.val % 2 = 1) by omega, if_false, blk_even]
      exact List.mem_map.mpr ⟨j, hj, rfl⟩
    have := mem_lift.mp (h _ (mem_lift.mpr hk) _ hkid)
    rwa [blk_odd] at this

variable (P)

/-- cuts of the refinement that split no block -/
def NonSplit (D' : Finset (Fin (2 * P.n))) : Prop :=
  ∀ k k', P.blk k = P.blk k' → (k ∈ D' ↔ k' ∈ D')

instance : DecidablePred P.NonSplit := fun D' => by unfold NonSplit; infer_instance

private theorem lift_image {D' : Finset (Fin (2 * P.n))} (h : P.NonSplit D') :
    P.lift (D'.image P.blk) = D' := by
  ext k
  rw [mem_lift, Finset.mem_image]
  exact ⟨fun ⟨k', hk', he⟩ => (h k' k he).mp hk', fun hk => ⟨k, hk, rfl⟩⟩

/-- **Non-splitting cuts of the refinement are the cuts of the plan** (bijection `lift`, inverse
`image blk`). -/
theorem card_nonSplit : (P.refine2.cuts.filter P.NonSplit).card = P.cuts.card := by
  apply Finset.card_nbij' (fun D' => D'.image P.blk) P.lift
  · intro D' hD'
    simp only [Finset.mem_coe, Finset.mem_filter] at hD' ⊢
    refine mem_cuts.mpr ?_
    rw [lift_isCut, lift_image P hD'.2]; exact mem_cuts.mp hD'.1
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter] at hD ⊢
    exact ⟨mem_cuts.mpr (lift_isCut.mp (mem_cuts.mp hD)), fun k k' he => by
      rw [mem_lift, mem_lift, he]⟩
  · intro D' hD'
    simp only [Finset.mem_coe, Finset.mem_filter] at hD'
    exact lift_image P hD'.2
  · intro D _
    ext i
    rw [Finset.mem_image]
    refine ⟨fun ⟨k, hk, he⟩ => he ▸ mem_lift.mp hk, fun hi => ⟨⟨2 * i.val, by
      have := i.isLt; omega⟩, mem_lift.mpr ((blk_even i _).symm ▸ hi), blk_even i _⟩⟩

/-- **Refinement creates splits.** A nonempty plan has strictly more cuts after every node
becomes a chain of two: the lone bottom of block 0 is a cut that splits its block. -/
theorem card_cuts_lt_refine2 (hn : 0 < P.n) : P.cuts.card < P.refine2.cuts.card := by
  rw [← card_nonSplit]
  apply Finset.card_lt_card
  apply Finset.filter_ssubset.mpr
  let b : Fin (2 * P.n) := ⟨0, by omega⟩
  let t : Fin (2 * P.n) := ⟨1, by omega⟩
  refine ⟨{b}, mem_cuts.mpr ?_, fun h => ?_⟩
  · rw [isCut_iff_kids]
    intro k hk j hj
    rw [Finset.mem_singleton] at hk; subst hk
    simp only [b, show ¬ ((0 : Nat) % 2 = 1) by omega, if_false] at hj
    obtain ⟨c, hc, -⟩ := List.mem_map.mp hj
    have := P.acyc _ c hc
    simp [blk, Fin.lt_def] at this
  · have hbt : P.blk b = P.blk t := Fin.ext (by simp [blk, b, t])
    have := (h b t hbt).mp (Finset.mem_singleton_self b)
    simp [b, t] at this

/-! ### Extra order (lax maps) -/

/-- the same nodes with other kids -/
def reKid (kids' : Fin P.n → List (Fin P.n)) (acyc' : ∀ i, ∀ j ∈ kids' i, j < i) : Plan α :=
  ⟨P.n, P.lab, kids', acyc'⟩

/-- **Extra order.** If `Q` (same nodes) has at least `P`'s order, then `Q.cuts ⊆ P.cuts`, with
equality iff `Q`'s order is already `P`'s. -/
theorem extra_order (kids' : Fin P.n → List (Fin P.n)) (acyc' : ∀ i, ∀ j ∈ kids' i, j < i)
    (hsub : ∀ i, P.below i ⊆ (P.reKid kids' acyc').below i) :
    (P.reKid kids' acyc').cuts ⊆ P.cuts ∧
      ((P.reKid kids' acyc').cuts = P.cuts ↔ ∀ i, (P.reKid kids' acyc').below i ⊆ P.below i) := by
  set Q := P.reKid kids' acyc'
  have hsubset : Q.cuts ⊆ P.cuts := by
    intro D hD
    exact mem_cuts.mpr fun i hi => (hsub i).trans (mem_cuts.mp hD i hi)
  refine ⟨hsubset, ⟨fun heq i => ?_, fun h => ?_⟩⟩
  · have hD : P.IsCut (insert i (P.below i)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.subset_insert _ _
      · exact fun y hy => Finset.mem_insert_of_mem (below_trans hx hy)
    have hQ : Q.IsCut (insert i (P.below i)) := mem_cuts.mp (heq ▸ mem_cuts.mpr hD)
    intro y hy
    rcases Finset.mem_insert.mp (hQ i (Finset.mem_insert_self _ _) hy) with rfl | hy'
    · exact absurd (below_lt hy) (lt_irrefl _)
    · exact hy'
  · ext D
    refine ⟨fun hD => hsubset hD, fun hD => ?_⟩
    exact mem_cuts.mpr fun i hi => (h i).trans (mem_cuts.mp hD i hi)

end Plan

end Hopfkin
