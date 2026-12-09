-- P15, option 1: fresh-numbered fills with flat names. Node ids encode their fill depth
-- (`Nat.pair depth localId`); a fill moves the filler one level below its hole. Key transport is
-- still union; the chain rule is `union_inj` under depth-separated ids.
import Hopfkin.Core.Fresh
import Hopfkin.Core.Plug
import Hopfkin.Core.Fill
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas

namespace Hopfkin

/-! ### Depth-encoded ids -/

/-- the depth of a node id `Nat.pair depth localId` -/
def depthOf (b : Nat) : Nat := (Nat.unpair b).1

/-- the same local id one level deeper -/
def shiftId (b : Nat) : Nat := Nat.pair ((Nat.unpair b).1 + 1) (Nat.unpair b).2

@[simp] theorem depthOf_pair (k l : Nat) : depthOf (Nat.pair k l) = k := by simp [depthOf]
@[simp] theorem depthOf_shiftId (b : Nat) : depthOf (shiftId b) = depthOf b + 1 := by
  simp [depthOf, shiftId]

/-- relabel a site's node id -/
def mapSite (f : Nat → Nat) (s : Site) : Site := (f s.1, s.2)

/-- relabel node ids everywhere: binders and the sites inside names -/
def mapIds (f : Nat → Nat) : Tm → Tm
  | .pair a b       => .pair (mapIds f a) (mapIds f b)
  | .box t          => .box (mapIds f t)
  | .letbox b x t u => .letbox (f b) x (mapIds f t) (mapIds f u)
  | .ite c t u      => .ite c (mapIds f t) (mapIds f u)
  | .hole u i       => .hole u (i.image (mapSite f))
  | .fam u i        => .fam u (i.image (mapSite f))
  | .eff k t        => .eff k (mapIds f t)
  | .rep b k x t    => .rep (f b) k x (mapIds f t)
  | .lam x t        => .lam x (mapIds f t)
  | .app g a        => .app (mapIds f g) (mapIds f a)
  | .beta x s a     => .beta x (mapIds f s) (mapIds f a)
  | .opn t          => .opn (mapIds f t)
  | t               => t

/-- a term authored at depth 0: its local ids `k` become `Nat.pair 0 k` -/
def atDepth0 (t : Tm) : Tm := mapIds (Nat.pair 0) (number t)

/-- move every id one level deeper -/
def shiftIds : Tm → Tm := mapIds shiftId

/-- move every id `n` levels deeper -/
def shiftBy : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => shiftIds (shiftBy n t)

/-- **Depth-aware fill.** Hole `u` lives at depth `D`; its filler (authored at depth 0) moves to
depth `D + 1`, then is placed by ordinary uniform fill with key transport. -/
def fillAt (u D : Nat) (d : Tm) : Tm → Tm := fillUniform u (shiftBy (D + 1) d)

/-- the levelled view of a flat name: its sites split by depth, outermost first -/
def levels (i : Inst) : List (Finset Site) :=
  (List.range (i.sup (fun s => depthOf s.1) + 1)).map fun k => i.filter fun s => depthOf s.1 = k

/-- **W1 (Hazel's assumption).** Each hole name occurs at most once across the source term and
all fillers. The chain-rule theorems use its consequence `instances v r = []` (the filler's hole
`v` does not occur in the trunk). -/
def W1 (ts : List Tm) : Prop := (ts.flatMap holeNames).Nodup

instance (ts : List Tm) : Decidable (W1 ts) := by unfold W1; infer_instance

/-! ### Splitting a name by depth: the chain-rule bijection -/

/-- the sites at depth `≤ D` (outer) and `> D` (inner) -/
def splitAt (D : Nat) (n : Inst) : Inst × Inst :=
  (n.filter fun s => depthOf s.1 ≤ D, n.filter fun s => D < depthOf s.1)

theorem splitAt_union {D : Nat} {i j : Inst} (hi : ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ s ∈ j, D < depthOf s.1) : splitAt D (j ∪ i) = (i, j) := by
  simp only [splitAt, Finset.filter_union, Prod.mk.injEq]
  constructor
  · rw [Finset.filter_false_of_mem fun s hs => by have := hj s hs; omega,
      Finset.filter_true_of_mem hi, Finset.empty_union]
  · rw [Finset.filter_true_of_mem hj, Finset.filter_false_of_mem fun s hs => by
      have := hi s hs; omega, Finset.union_empty]

theorem union_splitAt (D : Nat) (n : Inst) : (splitAt D n).2 ∪ (splitAt D n).1 = n := by
  ext s
  simp only [splitAt, Finset.mem_union, Finset.mem_filter]
  by_cases hd : depthOf s.1 ≤ D
  · exact ⟨fun h => h.elim And.left And.left, fun h => Or.inr ⟨h, hd⟩⟩
  · exact ⟨fun h => h.elim And.left And.left, fun h => Or.inl ⟨h, by omega⟩⟩

/-- **Transport is injective on depth-separated names** (the chain-rule bijection). -/
theorem transport_name_inj {D : Nat} {i i' j j' : Inst} (hi : ∀ s ∈ i, depthOf s.1 ≤ D)
    (hi' : ∀ s ∈ i', depthOf s.1 ≤ D) (hj : ∀ s ∈ j, D < depthOf s.1)
    (hj' : ∀ s ∈ j', D < depthOf s.1) (h : j ∪ i = j' ∪ i') : i = i' ∧ j = j' := by
  have := (splitAt_union hi hj).symm.trans (h ▸ splitAt_union hi' hj')
  simpa using this

/-! ### Instances of a filled term -/

theorem instances_mapNames (v : Nat) (f : Inst → Inst) :
    ∀ t, instances v (mapNames f t) = (instances v t).map f := by
  intro t; induction t <;> simp_all [instances, mapNames]; split <;> simp

/-- With `v` not in the trunk (W1), the `v`-copies of a uniform fill are `j ∪ i` for each copy
`i` of `u` and each copy `j` of `v` in the filler. -/
theorem instances_fillUniform {u v : Nat} (d : Tm) (huv : u ≠ v) :
    ∀ r, instances v r = [] →
      instances v (fillUniform u d r) = (instances u r).flatMap fun i => (instances v d).map (· ∪ i)
  := by
  intro r
  induction r with
  | hole w i =>
    intro hr
    by_cases hw : w = u
    · subst hw; simp [fillUniform, instances, transport, instances_mapNames]
    · simp_all [fillUniform, instances]
  | _ => intro hr; simp_all [instances, fillUniform, List.append_eq_nil_iff]

/-- **Chain rule, uniform (names).** After filling hole `u` of a trunk result `r` with a filler
result `dv` (W1: no `v` in `r`), the `v`-copies are exactly `{j ∪ i}`, one per pair (copy `i` of
`u`, copy `j` of `v` in `dv`). If trunk sites sit at depth `≤ D` and filler sites deeper, the
pairs are recovered by `splitAt D`, so distinct pairs give distinct names. -/
theorem chain_rule_uniform {u v D : Nat} (r dv : Tm) (huv : u ≠ v) (hr : instances v r = [])
    (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ j ∈ instances v dv, ∀ s ∈ j, D < depthOf s.1) :
    instances v (fillUniform u dv r) =
        (instances u r).flatMap (fun i => (instances v dv).map (· ∪ i)) ∧
      (∀ n ∈ instances v (fillUniform u dv r),
        (splitAt D n).1 ∈ instances u r ∧ (splitAt D n).2 ∈ instances v dv) ∧
      ((instances u r).Nodup → (instances v dv).Nodup →
        (instances v (fillUniform u dv r)).Nodup) := by
  have heq := instances_fillUniform dv huv r hr
  refine ⟨heq, fun n hn => ?_, fun hu hv => ?_⟩
  · rw [heq, List.mem_flatMap] at hn
    obtain ⟨i, hi', hn⟩ := hn
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hn
    rw [splitAt_union (hi i hi') (hj j hj')]
    exact ⟨hi', hj'⟩
  · rw [heq, List.nodup_flatMap]
    refine ⟨fun i hi' => hv.map_on fun j hj' j' hj'' h =>
      (transport_name_inj (hi i hi') (hi i hi') (hj j hj') (hj j' hj'') h).2, ?_⟩
    refine hu.imp_of_mem fun {i i'} hi₁ hi₂ hne => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro n hn hn'
    obtain ⟨j, hj₁, rfl⟩ := List.mem_map.mp hn
    obtain ⟨j', hj₂, he⟩ := List.mem_map.mp hn'
    exact hne (transport_name_inj (hi i' hi₂) (hi i hi₁) (hj j' hj₂) (hj j hj₁) he).1.symm

/-- **Chain rule, per instance (dependent sum).** Copy `i` of `u` receives its own filler result
`Φ i`, transported to `i`: the `v`-copies are `{j ∪ i | i ∈ inst u r, j ∈ inst v (Φ i)}`, and they
are distinct when the names are depth-separated. -/
theorem chain_rule_family {u v D : Nat} (r : Tm) (Φ : Inst → Tm) (huv : u ≠ v)
    (hr : instances v r = [])
    (hi : ∀ i ∈ instances u r, ∀ s ∈ i, depthOf s.1 ≤ D)
    (hj : ∀ i ∈ instances u r, ∀ j ∈ instances v (Φ i), ∀ s ∈ j, D < depthOf s.1) :
    instances v (fillFamily u (fun i => transport i (Φ i)) r) =
        (instances u r).flatMap (fun i => (instances v (Φ i)).map (· ∪ i)) ∧
      ((instances u r).Nodup → (∀ i ∈ instances u r, (instances v (Φ i)).Nodup) →
        (instances v (fillFamily u (fun i => transport i (Φ i)) r)).Nodup) := by
  have heq : ∀ r, instances v r = [] → instances v (fillFamily u (fun i => transport i (Φ i)) r) =
      (instances u r).flatMap (fun i => (instances v (Φ i)).map (· ∪ i)) := by
    intro r
    induction r with
    | hole w i =>
      intro hr
      by_cases hw : w = u
      · subst hw; simp [fillFamily, instances, transport, instances_mapNames]
      · simp_all [fillFamily, instances]
    | _ => intro hr; simp_all [instances, fillFamily, List.append_eq_nil_iff]
  refine ⟨heq r hr, fun hu hv => ?_⟩
  rw [heq r hr, List.nodup_flatMap]
  refine ⟨fun i hi' => (hv i hi').map_on fun j hj' j' hj'' h =>
    (transport_name_inj (hi i hi') (hi i hi') (hj i hi' j hj') (hj i hi' j' hj'') h).2, ?_⟩
  refine hu.imp_of_mem fun {i i'} hi₁ hi₂ hne => ?_
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro n hn hn'
  obtain ⟨j, hj₁, rfl⟩ := List.mem_map.mp hn
  obtain ⟨j', hj₂, he⟩ := List.mem_map.mp hn'
  exact hne (transport_name_inj (hi i' hi₂) (hi i hi₁) (hj i' hi₂ j' hj₂) (hj i hi₁ j hj₁) he).1.symm

/-! ### Associativity of nested fills (T5, term level) -/

theorem mapIds_transport (f : Nat → Nat) (i : Inst) :
    ∀ e, mapIds f (transport i e) = transport (i.image (mapSite f)) (mapIds f e) := by
  intro e; induction e <;> simp_all [mapIds, transport, mapNames, Finset.image_union]

theorem mapIds_fill (f : Nat → Nat) (w : Nat) (e : Tm) :
    ∀ d, mapIds f (fillUniform w e d) = fillUniform w (mapIds f e) (mapIds f d) := by
  intro d; induction d with
  | hole w' i => by_cases h : w' = w <;> simp [fillUniform, mapIds, h, mapIds_transport]
  | _ => simp_all [mapIds, fillUniform]

theorem shiftBy_fill (n w : Nat) (e d : Tm) :
    shiftBy n (fillUniform w e d) = fillUniform w (shiftBy n e) (shiftBy n d) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shiftBy, ih, shiftIds, mapIds_fill]

theorem fill_transport (w : Nat) (e : Tm) (i : Inst) :
    ∀ d, fillUniform w e (transport i d) = transport i (fillUniform w e d) := by
  intro d; induction d with
  | hole w' j =>
    by_cases h : w' = w
    · simp only [transport, mapNames, fillUniform, h, if_true, mapNames_comp]
      congr 1; funext k; simp [Finset.union_assoc]
    · simp [transport, mapNames, fillUniform, h]
  | _ => simp_all [transport, mapNames, fillUniform]

/-- filling `w` after `u` = filling `u` with the `w`-filled filler, when the trunk has no `w` -/
theorem fill_fill {u w : Nat} (e d : Tm) :
    ∀ t, w ∉ holeNames t → fillUniform w e (fillUniform u d t) = fillUniform u (fillUniform w e d) t
  := by
  intro t; induction t with
  | hole w' i =>
    intro ht
    have hw : w' ≠ w := fun h => ht (by simp [holeNames, h])
    by_cases h : w' = u
    · simp [fillUniform, h, fill_transport]
    · simp [fillUniform, h, hw]
  | _ => intro ht; simp_all [fillUniform, holeNames]

/-- **Nested fills associate (T5).** Filling hole `w` of filler `d₁` first (inner-first, `w` at
depth 0 of `d₁`) and then `u` (depth `D`) gives the same term as filling `u` first and then `w`
at its new depth `D + 1` (outer-first). Hence rerun names agree for both orders. -/
theorem fillAt_assoc {u w D : Nat} (d₁ d₂ t : Tm) (ht : w ∉ holeNames t) :
    fillAt u D (fillAt w 0 d₂ d₁) t = fillAt w (D + 1) d₂ (fillAt u D d₁ t) := by
  simp only [fillAt, shiftBy_fill, fill_fill _ _ t ht]
  congr 2
  induction D with
  | zero => rfl
  | succ D ih => simp only [shiftBy] at ih ⊢; rw [ih]

end Hopfkin
