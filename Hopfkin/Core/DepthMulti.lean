-- P15, chain rule with several filler holes `v₁ … vₙ`: a composite instance picks one copy of each
-- `vₖ` in the resumed result. Grouping its components by trunk part is a set partition `π` of
-- `{1 … n}`; for fixed `π` the composites are (injection of blocks into trunk copies) × (filler
-- copies), which gives the Faà di Bruno count `Σ_π |I|^(|π|) falling · ∏ₖ |Jₖ|`.
import Hopfkin.Core.DepthChain
import Hopfkin.Core.KerPartition

namespace Hopfkin

open Finset

variable {n : Nat}

/-- composite instances: one copy of each filler hole `vs k` in `res` -/
def comp (vs : Fin n → Nat) (res : Tm) : Finset (Fin n → Inst) :=
  Fintype.piFinset fun k => (instances (vs k) res).toFinset

/-- the trunk part of each component -/
def trunkOf (D : Nat) (x : Fin n → Inst) : Fin n → Inst := fun k => (splitAt D (x k)).1

/-- the composite with distinct trunk copies `e` (one per block of `π`) and filler copies `j` -/
def assembleComp (I : Finset Inst) (π : Finpartition (univ : Finset (Fin n)))
    (p : ({B // B ∈ π.parts} ↪ {a // a ∈ I}) × (Fin n → Inst)) : Fin n → Inst :=
  fun k => p.2 k ∪ ofEmb I π p.1 k

/-- **The grouping bijection (filled term).** For each set partition `π` of the filler holes,
`(e, j) ↦ (k ↦ jₖ ∪ e(block of k))` is a bijection from (injections of the blocks into the trunk
copies `I`) × (copies `jₖ` of each `vₖ` in the filler) onto the composite instances whose
components share a trunk copy exactly when they lie in one block of `π`. -/
theorem multi_bijOn {u D : Nat} {vs : Fin n → Nat} {r dv : Tm} (hu : ∀ k, u ≠ vs k)
    (hr : ∀ k, instances (vs k) r = []) (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ k, ∀ j ∈ instances (vs k) dv, ∀ s ∈ j, D < depthOf s.1)
    (π : Finpartition (univ : Finset (Fin n))) :
    Set.BijOn (assembleComp (instances u r).toFinset π)
      ↑((univ : Finset ({B // B ∈ π.parts} ↪ {a // a ∈ (instances u r).toFinset})) ×ˢ
        Fintype.piFinset fun k => (instances (vs k) dv).toFinset)
      ↑((comp vs (fillUniform u dv r)).filter fun x => kerPart (trunkOf D x) = π) := by
  set I := (instances u r).toFinset
  have mem : ∀ k m, m ∈ instances (vs k) (fillUniform u dv r) ↔
      ∃ i ∈ instances u r, ∃ j ∈ instances (vs k) dv, j ∪ i = m := by
    intro k m
    rw [instances_fillUniform dv (hu k) r (hr k), List.mem_flatMap]
    simp only [List.mem_map]
  have split : ∀ k {i j}, i ∈ instances u r → j ∈ instances (vs k) dv →
      splitAt D (j ∪ i) = (i, j) := fun k i j hi' hj' => splitAt_union (hi i hi') (hj k j hj')
  -- the parts of an assembleCompd composite
  have parts : ∀ p ∈ (univ : Finset ({B // B ∈ π.parts} ↪ {a // a ∈ I})) ×ˢ
      Fintype.piFinset (fun k => (instances (vs k) dv).toFinset), ∀ k,
      splitAt D (assembleComp I π p k) = (ofEmb I π p.1 k, p.2 k) := by
    intro p hp k
    have hj' := List.mem_toFinset.1 (Fintype.mem_piFinset.1 (mem_product.1 hp).2 k)
    exact split k (List.mem_toFinset.1 (p.1 _).2) hj'
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun x hx => ?_⟩
  · have hp' := (mem_product.1 hp).2
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => List.mem_toFinset.2 ((mem k _).2
      ⟨_, List.mem_toFinset.1 (p.1 _).2, _,
        List.mem_toFinset.1 (Fintype.mem_piFinset.1 hp' k), rfl⟩), ?_⟩
    have : trunkOf D (assembleComp I π p) = ofEmb I π p.1 :=
      funext fun k => congrArg Prod.fst (parts p hp k)
    rw [this]; exact (mem_filter.1 (ofEmb_mem p.1)).2
  · have h1 : ∀ k, (ofEmb I π p.1 k, p.2 k) = (ofEmb I π q.1 k, q.2 k) := fun k => by
      rw [← parts p hp k, ← parts q hq k, h]
    exact Prod.ext (ofEmb_injective (funext fun k => (Prod.mk.inj (h1 k)).1))
      (funext fun k => (Prod.mk.inj (h1 k)).2)
  · obtain ⟨hx, hk⟩ := mem_filter.1 hx
    have hx' := fun k => (mem k (x k)).1 (List.mem_toFinset.1 (Fintype.mem_piFinset.1 hx k))
    have hsp : ∀ k, (splitAt D (x k)).1 ∈ instances u r ∧
        (splitAt D (x k)).2 ∈ instances (vs k) dv := fun k => by
      obtain ⟨i, hi', j, hj', he⟩ := hx' k
      rw [← he, split k hi' hj']; exact ⟨hi', hj'⟩
    have hf : trunkOf D x ∈ fiber I π :=
      mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => List.mem_toFinset.2 (hsp k).1, hk⟩
    obtain ⟨e, he⟩ := ofEmb_surj hf
    refine ⟨(e, fun k => (splitAt D (x k)).2), mem_product.2 ⟨mem_univ _,
      Fintype.mem_piFinset.2 fun k => List.mem_toFinset.2 (hsp k).2⟩, funext fun k => ?_⟩
    simp only [assembleComp, he, trunkOf]
    exact union_splitAt D (x k)

/-- **chain_rule_multi.** Resume a trunk result with final copies of `?u` (`Slots u r`) with a
filler `d` (running to `dv`) whose holes are `vs k`. Every resumed result `res`:
* groups each composite instance `x` into the set partition `kerPart (trunkOf D x)` of the
  filler holes: two components share a block iff they share a trunk copy;
* for each set partition `π`, its composites with grouping `π` are in bijection (`assembleComp`)
  with (injections of the blocks into the trunk copies) × (filler copies);
* hence (Faà di Bruno) `#composites = Σ_π |I|^(|π|) falling · ∏ₖ |Jₖ|`,
  where `∏ₖ = ∏_{B ∈ π} ∏_{k ∈ B}` groups the filler factor by block. -/
theorem chain_rule_multi {E : EffCtx} {u D m : Nat} {vs : Fin n → Nat} {r d dv : Tm}
    {ld : List Nat} (hs : Slots u r) (hd : eval E m d = some (dv, ld))
    (hind : ∀ e ∈ ld, ∀ g ∈ pend E (fillUniform u dv r), E.indep e g = true)
    (hu : ∀ k, u ≠ vs k) (hr : ∀ k, instances (vs k) r = [])
    (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ k, ∀ j ∈ instances (vs k) dv, ∀ s ∈ j, D < depthOf s.1) :
    (∃ k, eval E k (fillUniform u d r) =
        some (fillUniform u dv r, (instances u r).flatMap fun _ => ld)) ∧
    ∀ k res l, eval E k (fillUniform u d r) = some (res, l) →
      (∀ x ∈ comp vs res, ∀ a b, b ∈ (kerPart (trunkOf D x)).part a ↔
        trunkOf D x a = trunkOf D x b) ∧
      (∀ π : Finpartition (univ : Finset (Fin n)),
        Set.BijOn (assembleComp (instances u r).toFinset π)
          ↑((univ : Finset ({B // B ∈ π.parts} ↪ {a // a ∈ (instances u r).toFinset})) ×ˢ
            Fintype.piFinset fun k => (instances (vs k) dv).toFinset)
          ↑((comp vs res).filter fun x => kerPart (trunkOf D x) = π)) ∧
      #(comp vs res) = ∑ π : Finpartition (univ : Finset (Fin n)),
        (#(instances u r).toFinset).descFactorial #π.parts *
          ∏ k, #(instances (vs k) dv).toFinset := by
  obtain ⟨k₀, h₀⟩ := eval_fill_slots E hs hd hind
  refine ⟨⟨k₀, h₀⟩, fun k res l h => ?_⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj (eval_det E h h₀)
  have hb := multi_bijOn (D := D) hu hr hi hj
  refine ⟨fun x _ a b => mem_kerPart, hb, ?_⟩
  rw [card_eq_sum_card_fiberwise (t := univ) (f := fun x => kerPart (trunkOf D x))
    (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun π _ => ?_
  rw [← (card_nbij _ (hb π).mapsTo (hb π).injOn (hb π).surjOn), card_product, card_emb,
    Fintype.card_piFinset]

end Hopfkin
