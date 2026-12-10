-- P15, chain rule at the evaluation level: the `?v`-names of a resumed result are `{j ∪ i}`,
-- bijective with the pairs (final trunk copy `i` of `?u`, filler copy `j` of `?v`).
import Hopfkin.Core.DepthEval
import Mathlib.Data.Set.Function

namespace Hopfkin

/-- `(i, j) ↦ j ∪ i` is a bijection from the (dependent) pairs onto the composite names, when
trunk sites sit at depth `≤ D` and filler sites deeper -/
theorem pairs_bijOn {D : Nat} {I : List Inst} {J : Inst → List Inst}
    (hi : ∀ i ∈ I, ∀ s ∈ i, depthOf s.1 ≤ D) (hj : ∀ i ∈ I, ∀ j ∈ J i, ∀ s ∈ j, D < depthOf s.1) :
    Set.BijOn (fun p : Inst × Inst => p.2 ∪ p.1) {p | p.1 ∈ I ∧ p.2 ∈ J p.1}
      {n | n ∈ I.flatMap fun i => (J i).map (· ∪ i)} := by
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun n hn => ?_⟩
  · simp only [Set.mem_setOf_eq, List.mem_flatMap, List.mem_map] at hp ⊢
    exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  · obtain ⟨h1, h2⟩ := transport_name_inj (hi _ hp.1) (hi _ hq.1) (hj _ hp.1 _ hp.2)
      (hj _ hq.1 _ hq.2) h
    exact Prod.ext h1 h2
  · simp only [Set.mem_setOf_eq, List.mem_flatMap, List.mem_map] at hn
    obtain ⟨i, hi', j, hj', rfl⟩ := hn
    exact ⟨(i, j), ⟨hi', hj'⟩, rfl⟩

/-- **chain_rule_eval (per copy).** Trunk result `r` with final copies of `?u` (`Slots u r`); copy
`i` gets filler `Φ i`, which runs to `Φv i`. Resuming terminates with the filled result, and for
every resumed result the `?v`-names are `{j ∪ i | i ∈ inst u r, j ∈ inst v (Φv i)}`, in bijection
with the pairs, and distinct when the copies are. -/
theorem chain_rule_eval_family {E : EffCtx} {u v D : Nat} {r : Tm} {Φ Φv : Inst → Tm}
    {L : Inst → List Nat} (hs : Slots u r)
    (hΦ : ∀ i ∈ instances u r, ∃ m, eval E m (Φ i) = some (Φv i, L i))
    (hind : ∀ i ∈ instances u r, ∀ e ∈ L i,
      ∀ g ∈ pend E (fillFamily u (fun i => transport i (Φv i)) r), E.indep e g = true)
    (huv : u ≠ v) (hr : instances v r = [])
    (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ i ∈ instances u r, ∀ j ∈ instances v (Φv i), ∀ s ∈ j, D < depthOf s.1) :
    (∃ k, eval E k (fillFamily u (fun i => transport i (Φ i)) r) =
        some (fillFamily u (fun i => transport i (Φv i)) r, (instances u r).flatMap L)) ∧
    ∀ k res l, eval E k (fillFamily u (fun i => transport i (Φ i)) r) = some (res, l) →
      instances v res = (instances u r).flatMap (fun i => (instances v (Φv i)).map (· ∪ i)) ∧
      Set.BijOn (fun p : Inst × Inst => p.2 ∪ p.1)
        {p | p.1 ∈ instances u r ∧ p.2 ∈ instances v (Φv p.1)} {n | n ∈ instances v res} ∧
      ((instances u r).Nodup → (∀ i ∈ instances u r, (instances v (Φv i)).Nodup) →
        (instances v res).Nodup) := by
  obtain ⟨k₀, h₀⟩ := eval_fillFamily_slots E hs hΦ hind
  refine ⟨⟨k₀, h₀⟩, fun k res l h => ?_⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj (eval_det E h h₀)
  obtain ⟨heq, hnd⟩ := chain_rule_family r Φv huv hr hi hj
  exact ⟨heq, heq ▸ pairs_bijOn hi hj, hnd⟩

/-- **chain_rule_eval (uniform).** As above with one filler `d` (running to `dv`) for every copy. -/
theorem chain_rule_eval {E : EffCtx} {u v D m : Nat} {r d dv : Tm} {ld : List Nat}
    (hs : Slots u r) (hd : eval E m d = some (dv, ld))
    (hind : ∀ e ∈ ld, ∀ g ∈ pend E (fillUniform u dv r), E.indep e g = true)
    (huv : u ≠ v) (hr : instances v r = [])
    (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ j ∈ instances v dv, ∀ s ∈ j, D < depthOf s.1) :
    (∃ k, eval E k (fillUniform u d r) =
        some (fillUniform u dv r, (instances u r).flatMap fun _ => ld)) ∧
    ∀ k res l, eval E k (fillUniform u d r) = some (res, l) →
      instances v res = (instances u r).flatMap (fun i => (instances v dv).map (· ∪ i)) ∧
      Set.BijOn (fun p : Inst × Inst => p.2 ∪ p.1)
        {p | p.1 ∈ instances u r ∧ p.2 ∈ instances v dv} {n | n ∈ instances v res} ∧
      ((instances u r).Nodup → (instances v dv).Nodup → (instances v res).Nodup) := by
  obtain ⟨k₀, h₀⟩ := eval_fill_slots E hs hd hind
  refine ⟨⟨k₀, h₀⟩, fun k res l h => ?_⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj (eval_det E h h₀)
  obtain ⟨heq, -, hnd⟩ := chain_rule_uniform r dv huv hr hi hj
  exact ⟨heq, heq ▸ pairs_bijOn (J := fun _ => instances v dv) hi (fun _ _ => hj), hnd⟩

/-! ### Two levels (T5): resuming a resumed result -/

theorem slots_transport {v : Nat} (i : Inst) {t : Tm} (h : Slots v t) : Slots v (transport i t) := by
  induction h with
  | hole j => exact .hole _
  | other j hw => exact .other _ hw
  | val hv hn => exact .val (done_mapNames _ hv) (by rwa [transport, holeNames_mapNames])
  | pair _ _ iha ihb => exact .pair iha ihb

/-- filling final copies of `?u` with a result whose `?v` copies are final keeps them final -/
theorem slots_fill {u v : Nat} {dv : Tm} (hdv : Slots v dv) {r : Tm} (hs : Slots u r)
    (hvr : v ∉ holeNames r) : Slots v (fillUniform u dv r) := by
  induction hs with
  | hole i => simpa [fillUniform] using slots_transport i hdv
  | other i hw =>
    rename_i w
    have : w ≠ v := fun h => hvr (by simp [holeNames, h])
    simpa [fillUniform, hw] using Slots.other (u := v) i this
  | val hv hu =>
    rw [fillUniform_eq_fillFamily, fill_of_not_mem _ _ hu]; exact .val hv hvr
  | pair _ _ iha ihb =>
    simp only [holeNames, List.mem_append, not_or] at hvr
    exact .pair (iha hvr.1) (ihb hvr.2)

/-- **Three levels.** Resume the trunk with `d₁` (hole `?u`), then the result with `d₂` (hole
`?v` of `d₁`): the second run evaluates to the trunk filled with the resumed filler (so the
interleaved order and "resume the filler first" agree), and the `?w`-names are
`{k ∪ j ∪ i}`, distinct when the three levels are depth-separated. -/
theorem chain_rule_eval₂ {E : EffCtx} {u v w D D' m₁ m₂ : Nat} {r d₁ dv₁ d₂ dv₂ : Tm}
    {l₁ l₂ : List Nat} (hs : Slots u r) (hs₁ : Slots v dv₁)
    (hd₁ : eval E m₁ d₁ = some (dv₁, l₁)) (hd₂ : eval E m₂ d₂ = some (dv₂, l₂))
    (hind₁ : ∀ e ∈ l₁, ∀ g ∈ pend E (fillUniform u dv₁ r), E.indep e g = true)
    (hind₂ : ∀ e ∈ l₂, ∀ g ∈ pend E (fillUniform v dv₂ (fillUniform u dv₁ r)), E.indep e g = true)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hvr : v ∉ holeNames r)
    (hwr : instances w r = []) (hw₁ : instances w dv₁ = []) (hDD : D ≤ D')
    (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ j ∈ instances v dv₁, ∀ s ∈ j, D < depthOf s.1 ∧ depthOf s.1 ≤ D')
    (hk : ∀ k ∈ instances w dv₂, ∀ s ∈ k, D' < depthOf s.1) :
    (∃ q, eval E q (fillUniform u d₁ r) =
      some (fillUniform u dv₁ r, (instances u r).flatMap fun _ => l₁)) ∧
    (∃ q L, eval E q (fillUniform v d₂ (fillUniform u dv₁ r)) =
      some (fillUniform u (fillUniform v dv₂ dv₁) r, L)) ∧
    instances w (fillUniform u (fillUniform v dv₂ dv₁) r) = (instances u r).flatMap (fun i =>
      (instances v dv₁).flatMap fun j => (instances w dv₂).map fun k => k ∪ (j ∪ i)) ∧
    ((instances u r).Nodup → (instances v dv₁).Nodup → (instances w dv₂).Nodup →
      (instances w (fillUniform u (fillUniform v dv₂ dv₁) r)).Nodup) := by
  have hvr' : instances v r = [] := instances_of_not_mem r hvr
  have hfill := fill_fill (u := u) (w := v) dv₂ dv₁ r hvr
  have hw1 : instances w (fillUniform u dv₁ r) = [] := by
    rw [instances_fillUniform dv₁ huw r hwr, hw₁]; simp
  obtain ⟨-, -, hnd₁⟩ := chain_rule_uniform r dv₁ huv hvr' hi fun j hj' s hs => (hj j hj' s hs).1
  have hi' : ∀ j ∈ instances v (fillUniform u dv₁ r), ∀ s ∈ j, depthOf s.1 ≤ D' := by
    intro n hn s hs
    rw [instances_fillUniform dv₁ huv r hvr', List.mem_flatMap] at hn
    obtain ⟨i, hi₁, hn⟩ := hn
    obtain ⟨j, hj₁, rfl⟩ := List.mem_map.mp hn
    rcases Finset.mem_union.mp hs with hs | hs
    · exact (hj j hj₁ s hs).2
    · exact (hi i hi₁ s hs).trans hDD
  obtain ⟨heq₂, -, hnd₂⟩ := chain_rule_uniform (fillUniform u dv₁ r) dv₂ hvw hw1 hi' hk
  have htri : instances w (fillUniform u (fillUniform v dv₂ dv₁) r) = (instances u r).flatMap
      (fun i => (instances v dv₁).flatMap fun j => (instances w dv₂).map fun k => k ∪ (j ∪ i)) := by
    rw [← hfill, heq₂, instances_fillUniform dv₁ huv r hvr']
    simp [List.flatMap_assoc, List.flatMap_map]
  refine ⟨eval_fill_slots E hs hd₁ hind₁, ?_, htri, fun hu hv hw => ?_⟩
  · obtain ⟨q, hq⟩ := eval_fill_slots E (slots_fill hs₁ hs hvr) hd₂ hind₂
    exact ⟨q, _, hfill ▸ hq⟩
  · rw [← hfill]; exact hnd₂ (hnd₁ hu hv) hw

end Hopfkin
