-- Set partitions as kernels: a map `c : Fin n → α` groups `Fin n` into blocks of equal value.
-- The maps into `I` with kernel `π` are the injections `π.parts ↪ I` (the Faà di Bruno factor
-- `|I|^(|π|)` falling). Pure combinatorics, used by `DepthMulti`.
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Hopfkin

open Finset

variable {n : Nat} {α : Type*} [DecidableEq α]

instance (c : Fin n → α) : DecidableRel (Setoid.ker c).r := fun a b => decEq (c a) (c b)

/-- the set partition of `Fin n` into blocks on which `c` is constant -/
def kerPart (c : Fin n → α) : Finpartition (univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Setoid.ker c)

theorem mem_kerPart {c : Fin n → α} {a b : Fin n} : b ∈ (kerPart c).part a ↔ c a = c b :=
  Finpartition.mem_part_ofSetoid_iff_rel

theorem parts_eq_image {β : Type*} [DecidableEq β] {s : Finset β} (P : Finpartition s) :
    P.parts = s.image P.part := by
  ext B; simp only [mem_image]; constructor
  · intro hB; obtain ⟨a, ha, rfl⟩ := P.part_surjOn hB; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact P.part_mem.2 ha

theorem finpartition_ext_part {β : Type*} [DecidableEq β] {s : Finset β} {P Q : Finpartition s}
    (h : ∀ a ∈ s, P.part a = Q.part a) : P = Q := by
  ext1; rw [parts_eq_image P, parts_eq_image Q]; exact image_congr fun a ha => h a ha

/-- `c` has kernel `π` iff `c` separates exactly the blocks of `π` -/
theorem kerPart_eq_iff {c : Fin n → α} {π : Finpartition (univ : Finset (Fin n))} :
    kerPart c = π ↔ ∀ a b, c a = c b ↔ π.part a = π.part b := by
  constructor
  · rintro rfl a b
    rw [← mem_kerPart]
    exact ((kerPart c).mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).trans eq_comm
  · intro h
    refine finpartition_ext_part fun a _ => ?_
    ext b
    rw [mem_kerPart, h]
    exact ((π.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).trans eq_comm).symm

variable (I : Finset α) (π : Finpartition (univ : Finset (Fin n)))

/-- the maps into `I` with kernel `π` -/
def fiber : Finset (Fin n → α) := (Fintype.piFinset fun _ => I).filter fun c => kerPart c = π

/-- the block of `k` -/
def blockOf (k : Fin n) : {B // B ∈ π.parts} := ⟨π.part k, π.part_mem.2 (mem_univ k)⟩

/-- an injection of the blocks into `I`, read as a map constant on blocks -/
def ofEmb (e : {B // B ∈ π.parts} ↪ {a // a ∈ I}) : Fin n → α := fun k => (e (blockOf π k)).1

variable {I π}

theorem ofEmb_mem (e : {B // B ∈ π.parts} ↪ {a // a ∈ I}) : ofEmb I π e ∈ fiber I π := by
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (e _).2, kerPart_eq_iff.2 fun a b => ?_⟩
  simp only [ofEmb, blockOf, ← Subtype.ext_iff, e.injective.eq_iff, Subtype.mk.injEq]

omit [DecidableEq α] in
theorem ofEmb_injective : Function.Injective (ofEmb I π) := by
  intro e e' h
  ext ⟨B, hB⟩
  obtain ⟨a, -, rfl⟩ := π.part_surjOn hB
  exact congrFun h a

/-- a representative of a block -/
noncomputable def rep (B : {B // B ∈ π.parts}) : Fin n := (π.nonempty_of_mem_parts B.2).choose

theorem part_rep (B : {B // B ∈ π.parts}) : π.part (rep B) = B.1 :=
  π.part_eq_of_mem B.2 (π.nonempty_of_mem_parts B.2).choose_spec

theorem ofEmb_surj {c : Fin n → α} (hc : c ∈ fiber I π) : ∃ e, ofEmb I π e = c := by
  obtain ⟨hI, hk⟩ := mem_filter.1 hc
  have hI' := Fintype.mem_piFinset.1 hI
  have hrel := kerPart_eq_iff.1 hk
  refine ⟨⟨fun B => ⟨c (rep B), hI' _⟩, fun B B' h => ?_⟩, funext fun k => ?_⟩
  · have := (hrel _ _).1 (Subtype.ext_iff.1 h)
    rw [part_rep, part_rep] at this
    exact Subtype.ext this
  · exact (hrel _ _).2 (part_rep _)

omit [DecidableEq α] in
theorem card_emb (I : Finset α) (π : Finpartition (univ : Finset (Fin n))) :
    #(univ : Finset ({B // B ∈ π.parts} ↪ {a // a ∈ I})) = (#I).descFactorial #π.parts := by
  rw [card_univ, Fintype.card_embedding_eq]
  exact congrArg₂ _ (Fintype.card_coe I) (Fintype.card_coe _)

/-- **The Faà di Bruno factor.** The maps into `I` with kernel `π` number `|I|` falling `|π|`. -/
theorem card_fiber : #(fiber I π) = (#I).descFactorial #π.parts := by
  rw [← card_emb I π]
  refine (card_nbij (ofEmb I π) (fun e _ => ofEmb_mem e) (fun e _ e' _ h => ofEmb_injective h)
    fun c hc => ?_).symm
  obtain ⟨e, rfl⟩ := ofEmb_surj hc
  exact ⟨e, mem_coe.2 (mem_univ e), rfl⟩

/-- grouping all maps by kernel: `|I|^n = Σ_π |I|^(|π|) falling` (Stirling, second kind) -/
theorem pow_eq_sum_descFactorial (I : Finset α) (n : Nat) :
    #I ^ n = ∑ π : Finpartition (univ : Finset (Fin n)), (#I).descFactorial #π.parts := by
  have h := card_eq_sum_card_fiberwise (s := Fintype.piFinset fun _ : Fin n => I)
    (t := univ) (f := kerPart) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at h
  rw [h]; exact sum_congr rfl fun π _ => card_fiber

end Hopfkin
