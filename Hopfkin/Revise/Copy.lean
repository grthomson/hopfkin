-- P16, R3: revising one copy. With final copies of `?u` and per-copy fillers, the resume log is
-- one block per trunk copy (keyed by the copy's name); revising copy `i₀` replaces its block, and
-- the names of every other copy are unchanged (the P15 depth split identifies the copy).
import Hopfkin.Core.DepthChain
import Hopfkin.Revise.Causal

namespace Hopfkin

theorem flatMap_update_of_not_mem {β : Type} (L : Inst → List β) (i₀ : Inst) (x : List β) :
    ∀ J : List Inst, i₀ ∉ J → J.flatMap (Function.update L i₀ x) = J.flatMap L
  | [], _ => rfl
  | i :: J, h => by
    have hi : i ≠ i₀ := fun e => h (by simp [e])
    simp [Function.update_of_ne hi, flatMap_update_of_not_mem L i₀ x J (fun h' => h (by simp [h']))]

/-- **Revised resume.** Copy `i₀` gets a new filler `d'` (running to `dv'` with log `l'`): the
resume evaluates every other copy's filler as before, and the log changes only in `i₀`'s block. -/
theorem eval_revise_copy (E : EffCtx) {u : Nat} {r : Tm} {Φ Φv : Inst → Tm} {L : Inst → List Nat}
    {I₁ I₂ : List Inst} {i₀ : Inst} {d' dv' : Tm} {l' : List Nat} (hs : Slots u r)
    (hI : instances u r = I₁ ++ i₀ :: I₂) (hnd : (instances u r).Nodup)
    (hΦ : ∀ i ∈ instances u r, ∃ m, eval E m (Φ i) = some (Φv i, L i))
    (hd' : ∃ m, eval E m d' = some (dv', l'))
    (hind : ∀ i ∈ instances u r, ∀ e ∈ Function.update L i₀ l' i,
      ∀ g ∈ pend E (fillFamily u (fun i => transport i (Function.update Φv i₀ dv' i)) r),
        E.indep e g = true) :
    ∃ k, eval E k (fillFamily u (fun i => transport i (Function.update Φ i₀ d' i)) r) =
      some (fillFamily u (fun i => transport i (Function.update Φv i₀ dv' i)) r,
        I₁.flatMap L ++ l' ++ I₂.flatMap L) := by
  have hΦ' : ∀ i ∈ instances u r, ∃ m, eval E m (Function.update Φ i₀ d' i) =
      some (Function.update Φv i₀ dv' i, Function.update L i₀ l' i) := by
    intro i hi
    by_cases h : i = i₀
    · subst h; simpa using hd'
    · simpa [Function.update_of_ne h] using hΦ i hi
  obtain ⟨k, hk⟩ := eval_fillFamily_slots E hs hΦ' hind
  rw [hI] at hnd
  have h₁ : i₀ ∉ I₁ := fun h => (List.nodup_append.1 hnd).2.2 i₀ h i₀ (by simp) rfl
  have h₂ : i₀ ∉ I₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine ⟨k, hk.trans ?_⟩
  rw [hI, List.flatMap_append, List.flatMap_cons, Function.update_self,
    flatMap_update_of_not_mem L i₀ l' I₁ h₁, flatMap_update_of_not_mem L i₀ l' I₂ h₂,
    List.append_assoc]

/-- **revise_copy_sound (events).** History: trunk log `lp`, then the resume blocks. Revising copy
`i₀`: the rollback point is a checkpoint, and (no irreversible caused event) rollback, refill
and re-running the rolled-back dependents is trace-equivalent to resuming the trunk's result
with the revised family. Blocks of copies not caused by `i₀` stay in the history untouched. -/
theorem revise_copy_sound {E : EffCtx} (hI : ∀ a b, E.indep a b = E.indep b a) (irr : Nat → Bool)
    {u : Nat} {r : Tm} {Φ Φv : Inst → Tm} {L : Inst → List Nat} {I₁ I₂ : List Inst} {i₀ : Inst}
    {d' dv' : Tm} {l' lp : List Nat} (hs : Slots u r) (hIu : instances u r = I₁ ++ i₀ :: I₂)
    (hnd : (instances u r).Nodup)
    (hΦ : ∀ i ∈ instances u r, ∃ m, eval E m (Φ i) = some (Φv i, L i))
    (hd' : ∃ m, eval E m d' = some (dv', l'))
    (hind : ∀ i ∈ instances u r, ∀ e ∈ Function.update L i₀ l' i,
      ∀ g ∈ pend E (fillFamily u (fun i => transport i (Function.update Φv i₀ dv' i)) r),
        E.indep e g = true)
    (hrev : ∀ e ∈ upF E.indep (L i₀) l' (I₂.flatMap L), irr e = false) :
    let A := lp ++ I₁.flatMap L
    let B := I₂.flatMap L
    IsDownset E.indep (keepF E.indep A (L i₀) l' B) (lp ++ (instances u r).flatMap L) ∧
    (∃ k, eval E k (fillFamily u (fun i => transport i (Function.update Φ i₀ d' i)) r) =
      some (fillFamily u (fun i => transport i (Function.update Φv i₀ dv' i)) r,
        I₁.flatMap L ++ l' ++ B)) ∧
    TraceEq E.indep (rollback irr (keepF E.indep A (L i₀) l' B) (upF E.indep (L i₀) l' B) ++ l' ++
      (causal E.indep (L i₀ ++ l') B).2) (lp ++ (I₁.flatMap L ++ l' ++ B)) := by
  intro A B
  have hlog : lp ++ (instances u r).flatMap L = A ++ L i₀ ++ B := by
    simp [A, B, hIu, List.flatMap_append, List.append_assoc]
  refine ⟨hlog ▸ (revise_point hI A (L i₀) l' B).2.1, eval_revise_copy E hs hIu hnd hΦ hd' hind, ?_⟩
  simpa [A, B, List.append_assoc] using revise_sound hI irr (A := A) hrev

/-- if the revised copy's events commute with the later copies', exactly its own block is
rolled back -/
theorem revise_copy_exact {I : Nat → Nat → Bool} {f f' B : List Nat}
    (h : ∀ a ∈ f ++ f', ∀ b ∈ B, I a b = true) : upF I f f' B = f ∧ causal I (f ++ f') B = (B, []) :=
  have hc := causal_indep I B (f ++ f') h
  ⟨by simp [upF, hc], hc⟩

/-- **revise_copy_sound (names).** Revising copy `i₀` leaves every name whose trunk part is not
`i₀` as it was: such a name is a `?v`-copy of the old result iff it is one of the new. -/
theorem revise_copy_names {u v D : Nat} {r : Tm} {Φv : Inst → Tm} {i₀ : Inst} {dv' : Tm}
    (huv : u ≠ v) (hr : instances v r = [])
    (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ i ∈ instances u r, ∀ j ∈ instances v (Φv i), ∀ s ∈ j, D < depthOf s.1)
    (hj' : ∀ j ∈ instances v dv', ∀ s ∈ j, D < depthOf s.1) (n : Inst)
    (hn : (splitAt D n).1 ≠ i₀) :
    n ∈ instances v (fillFamily u (fun i => transport i (Φv i)) r) ↔
      n ∈ instances v (fillFamily u (fun i => transport i (Function.update Φv i₀ dv' i)) r) := by
  have hj₂ : ∀ i ∈ instances u r, ∀ j ∈ instances v (Function.update Φv i₀ dv' i), ∀ s ∈ j,
      D < depthOf s.1 := by
    intro i hi' j hj₁ s hs
    by_cases h : i = i₀
    · subst h; exact hj' j (by simpa using hj₁) s hs
    · exact hj i hi' j (by simpa [Function.update_of_ne h] using hj₁) s hs
  rw [(chain_rule_family r Φv huv hr hi hj).1,
    (chain_rule_family r (Function.update Φv i₀ dv') huv hr hi hj₂).1]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, hi', j, hj₁, rfl⟩
    have hne : i ≠ i₀ := by rwa [splitAt_union (hi i hi') (hj i hi' j hj₁)] at hn
    exact ⟨i, hi', j, by simpa [Function.update_of_ne hne] using hj₁, rfl⟩
  · rintro ⟨i, hi', j, hj₁, rfl⟩
    have hne : i ≠ i₀ := by rwa [splitAt_union (hi i hi') (hj₂ i hi' j hj₁)] at hn
    exact ⟨i, hi', j, by simpa [Function.update_of_ne hne] using hj₁, rfl⟩

end Hopfkin
