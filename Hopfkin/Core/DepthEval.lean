-- P15, evaluation level: resuming a trunk result whose `?u` copies are final. The `?v`-names of
-- the resumed result are `{j ∪ i}`, one per (trunk copy `i`, filler copy `j`).
import Hopfkin.Core.Depth
import Hopfkin.Core.Equivariance
import Hopfkin.Core.EvalFacts

namespace Hopfkin

/-! ### New evaluation lemma 1: transport is a tag chain, so it commutes with evaluation -/

theorem tag_eq_mapNames (p : Site) : ∀ t, tag p t = mapNames (insert p) t := by
  intro t; induction t <;> simp_all [tag, mapNames, Inst.add]

theorem tagC_eq_mapNames (c : List Site) : ∀ t, tagC c t = mapNames (· ∪ c.toFinset) t := by
  induction c with
  | nil => intro t; simpa using (mapNames_id t).symm
  | cons p c ih =>
    intro t
    simp only [tagC, List.foldl_cons] at ih ⊢
    rw [ih, tag_eq_mapNames, mapNames_comp]
    congr 1; funext n; ext s; simp

theorem transport_eq_tagC (i : Inst) (d : Tm) : transport i d = tagC i.toList d := by
  rw [tagC_eq_mapNames, Finset.toList_toFinset]; rfl

/-- a filler evaluated in place at copy `i` gives its result, transported to `i`, same log -/
theorem eval_transport (E : EffCtx) (i : Inst) {n : Nat} {d dv : Tm} {l : List Nat}
    (h : eval E n d = some (dv, l)) : eval E n (transport i d) = some (transport i dv, l) := by
  rw [transport_eq_tagC, transport_eq_tagC]; exact eval_tagC E _ h

theorem holeNames_mapNames (f : Inst → Inst) : ∀ t, holeNames (mapNames f t) = holeNames t := by
  intro t; induction t <;> simp_all [holeNames, mapNames]

theorem done_mapNames (f : Inst → Inst) {v : Tm} (h : Done v) : Done (mapNames f v) := by
  induction v <;> simp_all [Done, mapNames]

/-! ### Final copies -/

/-- **`?u` is complete in `r` (final copies).** Every copy of `?u` sits where nothing more will
run: `r` is built by pairs from copies of `?u`, other holes, and completed values without `?u`.
A copy in such a position cannot be duplicated by resuming; copies the trunk would make after a
fill (e.g. `letbox x = box ?u in (x, x)`) are already made, and named, in `r`. -/
inductive Slots (u : Nat) : Tm → Prop
  | hole (i : Inst) : Slots u (.hole u i)
  | other {w : Nat} (i : Inst) : w ≠ u → Slots u (.hole w i)
  | val {v : Tm} : Done v → u ∉ holeNames v → Slots u v
  | pair {a b : Tm} : Slots u a → Slots u b → Slots u (.pair a b)

theorem fill_of_not_mem {u : Nat} (F : Inst → Tm) : ∀ t, u ∉ holeNames t → fillFamily u F t = t := by
  intro t; induction t with
  | hole w i => intro h; simp only [holeNames, List.mem_singleton] at h; simp [fillFamily, Ne.symm h]
  | _ => simp_all [fillFamily, holeNames]

theorem instances_of_not_mem {u : Nat} : ∀ t, u ∉ holeNames t → instances u t = [] := by
  intro t; induction t with
  | hole w i => intro h; simp only [holeNames, List.mem_singleton] at h; simp [instances, Ne.symm h]
  | _ => simp_all [instances, holeNames]

theorem fillUniform_eq_fillFamily (u : Nat) (d : Tm) :
    ∀ t, fillUniform u d t = fillFamily u (fun i => transport i d) t := by
  intro t; induction t <;> simp_all [fillUniform, fillFamily]

theorem eval_done_self (E : EffCtx) : ∀ {v : Tm}, Done v → ∃ k, eval E k v = some (v, [])
  | .const _, _ => ⟨1, rfl⟩
  | .box _, _ => ⟨1, rfl⟩
  | .lam _ _, _ => ⟨1, rfl⟩
  | .pair a b, h => by
    obtain ⟨ka, ha⟩ := eval_done_self E h.1
    obtain ⟨kb, hb⟩ := eval_done_self E h.2
    refine ⟨max ka kb + 1, ?_⟩
    have ha' := eval_le E (Nat.le_max_left ka kb) ha
    have hb' := eval_le E (Nat.le_max_right ka kb) hb
    simp only [eval, evalG] at ha' hb' ⊢
    rw [ha', hb']; simp [pend_done E h.1, mayRunAhead_nil]

/-! ### New evaluation lemma 2: resuming final copies evaluates each filler in place -/

/-- **Resume on final copies (per-copy fillers).** If `?u` is complete in `r` and the filler of copy
`i` evaluates to `Φv i` with log `L i`, then filling and resuming evaluates every filler in place:
the result is `r` with each copy `i` replaced by `Φv i` transported to `i`, and the log is the
copies' logs in order. Side condition (effects): a later copy's log may run ahead of an earlier
copy's pending work, i.e. `L i` is independent of the pending footprint of the filled result. -/
theorem eval_fillFamily_slots (E : EffCtx) {u : Nat} {Φ Φv : Inst → Tm} {L : Inst → List Nat} :
    ∀ {r : Tm}, Slots u r → (∀ i ∈ instances u r, ∃ m, eval E m (Φ i) = some (Φv i, L i)) →
      (∀ i ∈ instances u r, ∀ e ∈ L i,
        ∀ g ∈ pend E (fillFamily u (fun i => transport i (Φv i)) r), E.indep e g = true) →
      ∃ k, eval E k (fillFamily u (fun i => transport i (Φ i)) r) =
        some (fillFamily u (fun i => transport i (Φv i)) r, (instances u r).flatMap L) := by
  intro r hs
  induction hs with
  | hole i =>
    intro hΦ _
    obtain ⟨m, hm⟩ := hΦ i (by simp [instances])
    exact ⟨m, by simpa [fillFamily, instances] using eval_transport E i hm⟩
  | other i hw =>
    intro _ _; exact ⟨1, by simp [fillFamily, instances, hw, eval, evalG]⟩
  | val hv hu =>
    intro _ _
    obtain ⟨k, hk⟩ := eval_done_self E hv
    exact ⟨k, by rw [fill_of_not_mem _ _ hu, fill_of_not_mem _ _ hu, instances_of_not_mem _ hu]; exact hk⟩
  | pair ha hb iha ihb =>
    rename_i a b
    intro hΦ hind
    simp only [instances, List.mem_append, fillFamily, pend, List.mem_append] at hΦ hind
    obtain ⟨ka, hka⟩ := iha (fun i hi => hΦ i (Or.inl hi))
      (fun i hi e he g hg => hind i (Or.inl hi) e he g (Or.inl hg))
    obtain ⟨kb, hkb⟩ := ihb (fun i hi => hΦ i (Or.inr hi))
      (fun i hi e he g hg => hind i (Or.inr hi) e he g (Or.inr hg))
    refine ⟨max ka kb + 1, ?_⟩
    have ha' := eval_le E (Nat.le_max_left ka kb) hka
    have hb' := eval_le E (Nat.le_max_right ka kb) hkb
    have hmay : mayRunAhead E (pend E (fillFamily u (fun i => transport i (Φv i)) a))
        ((instances u b).flatMap L) = true := by
      simp only [mayRunAhead, List.all_eq_true, List.mem_flatMap]
      rintro e ⟨i, hi, he⟩ g hg
      exact hind i (Or.inr hi) e he g (Or.inl hg)
    simp only [eval, evalG, fillFamily] at ha' hb' hmay ⊢
    rw [ha', hb']; simp [hmay, instances]

/-- uniform version: every copy gets the same filler `d`, evaluating to `dv` with log `ld` -/
theorem eval_fill_slots (E : EffCtx) {u m : Nat} {r d dv : Tm} {ld : List Nat} (hs : Slots u r)
    (hd : eval E m d = some (dv, ld))
    (hind : ∀ e ∈ ld, ∀ g ∈ pend E (fillUniform u dv r), E.indep e g = true) :
    ∃ k, eval E k (fillUniform u d r) =
      some (fillUniform u dv r, (instances u r).flatMap fun _ => ld) := by
  rw [fillUniform_eq_fillFamily, fillUniform_eq_fillFamily]
  rw [fillUniform_eq_fillFamily] at hind
  exact eval_fillFamily_slots E (Φ := fun _ => d) (Φv := fun _ => dv) (L := fun _ => ld) hs
    (fun _ _ => ⟨m, hd⟩) (fun _ _ e he g hg => hind e he g hg)

end Hopfkin
