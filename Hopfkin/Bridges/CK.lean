-- P17, Δ6, A6b″(c): the par/rule fragment and Connes–Kreimer.
-- hopfkin has no CK module; the only Lean CK code is the Std-only spike
-- `ck-process-lab/lean-spike-2026-09-12/Cocycle.lean` (a separate project, not a dependency).
-- Its definitions (planar decorated forests, `append`, `graft` = B₊, the admissible-cut
-- coproduct `delta` as a list of (pruned, trunk) pairs) are restated below verbatim up to
-- naming, so the correspondence is checked against that code, not imported from it.
-- Results: the CK split `(d, p) ∈ delta m` satisfies the unit, leaf, bialgebra and cocycle laws
-- (`ck_laws_*`); hence on the par/rule fragment the fold theorem specialises to CK (`ck_fold_split`):
-- the admissible cuts of `⟦t⟧` are exactly the configurations of `t`, and they are equinumerous
-- with multiplicity (`ck_card`). With `fold_unique`, `⟦·⟧` is the unique map sending `par` to the
-- forest product and `rule r` to `B₊^{r}`, i.e. CK's universal property for `B₊`.
--
-- Context (Δ7; Yeats–Zalel 2024, §2.3). CK is the sub-Hopf algebra of forests (roots maximal) in
-- the Hopf algebra of posets: product = disjoint union, coproduct = Σ downset ⊗ upset. An
-- admissible cut of a forest is exactly a downset/upset split of its poset (roots maximal: the
-- pruned part is the downset, the trunk the upset). So `ck_fold_split` is the poset statement
-- `pom_fold_split` (`PomLaws.lean`: the fold into pomsets is the dependence order, and its
-- splits are its configurations) read through that embedding, on the fragment whose dependence
-- orders are forests. Not mechanised here: the embedding map itself (forests → `PomQ`) and its
-- compatibility with the coproducts; the two theorems are proved separately, from the same
-- fold theorem. The forests here are planar; the poset image forgets the planar order.
--
-- Provenance (Δ8 1(c)). Source: `ck-process-lab/lean-spike-2026-09-12/Cocycle.lean`, namespace
-- `CKSpike`, from the unpacked archive `ck-process-lab-2026-09-11` — **not a git checkout, so no
-- commit exists**; the file is identified by SHA-256
-- `9315db7ac451b8e3ac1ddbaa5c23d2968605d22bfef84a5da478c9271c9bf2ae` (13 337 bytes).
-- Restated here (source line → this file), with `Type u` specialised to `Type`:
--   `Forest` (l. 8), `Forest.append` (l. 16), `Forest.graft` (l. 20), `Forest.tensorProduct`
--   (l. 33), `Forest.graftRight` (l. 37), `Forest.delta` (l. 42), `grafting_cocycle` (l. 53,
--   reproved). New here (not in the spike): `append_nil`, `append_assoc`, `tensorProduct_one`,
--   `mem_tensorProduct`, `length_tensorProduct`, `mem_delta_append`, `length_delta_append`.
-- Forests are **planar** (ordered): `append` concatenates sibling lists and is not commutative,
-- so `par a b` and `par b a` fold to different forests; `delta` lists cuts with multiplicity.
--
-- Kock (2017): the bialgebra of P-trees (operadic trees with open leaves; not connected; its B₊
-- are not Hochschild cocycles) maps onto CK by taking cores (forgetting the open leaves). Our
-- all-par (par/rule) fragment lands in that core image, i.e. CK itself, where `graft` *is* a
-- cocycle (`ck_laws_cocycle`); it is not Kock's bialgebra of P-trees.
import Hopfkin.Dissect.FoldConverse
import Hopfkin.Dissect.PomLaws
import Mathlib.SetTheory.Cardinal.Finite

namespace Hopfkin.Bridges

open Hopfkin.Dissect

/-! ### The CK spike's definitions (restated) -/

inductive Forest (α : Type) where
  | nil : Forest α
  | node : α → Forest α → Forest α → Forest α
  deriving DecidableEq

namespace Forest
variable {α : Type}

def append : Forest α → Forest α → Forest α
  | nil, g => g
  | node a f r, g => node a f (append r g)

/-- B₊ with decoration `a` -/
def graft (a : α) (f : Forest α) : Forest α := node a f nil

def tensorProduct (xs ys : List (Forest α × Forest α)) : List (Forest α × Forest α) :=
  xs.flatMap fun x => ys.map fun y => (append x.1 y.1, append x.2 y.2)

def graftRight (a : α) (x : Forest α × Forest α) : Forest α × Forest α := (x.1, graft a x.2)

/-- admissible cuts, as (pruned, trunk) pairs -/
def delta : Forest α → List (Forest α × Forest α)
  | nil => [(nil, nil)]
  | node a f r => tensorProduct ((graft a f, nil) :: (delta f).map (graftRight a)) (delta r)

/-! ### Facts about the CK coproduct -/

theorem append_nil : ∀ f : Forest α, append f nil = f
  | nil => rfl
  | node a f r => by rw [append, append_nil r]

theorem append_assoc : ∀ f g h : Forest α, append (append f g) h = append f (append g h)
  | nil, _, _ => rfl
  | node a f r, g, h => by simp only [append, append_assoc r g h]

theorem tensorProduct_one (xs : List (Forest α × Forest α)) :
    tensorProduct xs [(nil, nil)] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tensorProduct, append_nil] at *

theorem mem_tensorProduct {xs ys : List (Forest α × Forest α)} {x : Forest α × Forest α} :
    x ∈ tensorProduct xs ys ↔ ∃ a ∈ xs, ∃ b ∈ ys, x = (append a.1 b.1, append a.2 b.2) := by
  simp only [tensorProduct, List.mem_flatMap, List.mem_map]
  exact exists_congr fun a => and_congr_right' (exists_congr fun b => by
    rw [and_congr_right_iff]; exact fun _ => eq_comm)

theorem length_tensorProduct (xs ys : List (Forest α × Forest α)) :
    (tensorProduct xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [tensorProduct]
  | cons x xs ih =>
    simp only [tensorProduct, List.flatMap_cons, List.length_append, List.length_map] at *
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem grafting_cocycle (a : α) (f : Forest α) :
    delta (graft a f) = (graft a f, nil) :: (delta f).map (graftRight a) := by
  simp [graft, delta, tensorProduct_one]

/-- **the CK coproduct is multiplicative** (bialgebra law), at the level of cuts -/
theorem mem_delta_append (f g : Forest α) (x : Forest α × Forest α) :
    x ∈ delta (append f g) ↔
      ∃ a ∈ delta f, ∃ b ∈ delta g, x = (append a.1 b.1, append a.2 b.2) := by
  induction f generalizing x with
  | nil =>
    simp only [delta, List.mem_singleton, exists_eq_left]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨b, hb, e⟩ => e ▸ hb⟩
  | node a f r _ ihr =>
    simp only [append, delta, mem_tensorProduct, ihr]
    constructor
    · rintro ⟨u, hu, v, ⟨w, hw, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, hu, w, hw, rfl⟩, b, hb, by simp [append_assoc]⟩
    · rintro ⟨_, ⟨u, hu, w, hw, rfl⟩, b, hb, rfl⟩
      exact ⟨u, hu, _, ⟨w, hw, b, hb, rfl⟩, by simp [append_assoc]⟩

theorem length_delta_append (f g : Forest α) :
    (delta (append f g)).length = (delta f).length * (delta g).length := by
  induction f with
  | nil => simp [delta, append]
  | node a f r _ ihr =>
    simp only [append, delta, length_tensorProduct, ihr, Nat.mul_assoc]

end Forest

open Forest

/-! ### The par/rule fragment as a CK instance -/

/-- the CK target: leaves are `B₊^{none}(1)`, `rule r` is `B₊^{some r}`, `par` the forest product;
`seqM` is unused on the fragment (set to the product) -/
def ckAlg : ResAlg (Forest (Option Nat)) where
  unit := .nil
  leaf := graft none .nil
  seqM := append
  parM := append
  rootM r x := graft (some r) x
  split m d p := (d, p) ∈ delta m

theorem ck_laws_unit : SplitUnit ckAlg := fun d p => by
  show (d, p) ∈ delta .nil ↔ _
  simp [delta]; rfl

theorem ck_laws_leaf : SplitLeaf ckAlg := fun d p => by
  show (d, p) ∈ delta (graft none .nil) ↔ _
  rw [grafting_cocycle]
  simp [delta, graftRight]; rfl

theorem ck_laws_bialg (P) : BialgLaw ckAlg P := fun x y _ _ d p => by
  show (d, p) ∈ delta (append x y) ↔ _
  rw [mem_delta_append]
  constructor
  · rintro ⟨⟨d₁, p₁⟩, h₁, ⟨d₂, p₂⟩, h₂, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨d₁, p₁, d₂, p₂, h₁, h₂, rfl, rfl⟩
  · rintro ⟨d₁, p₁, d₂, p₂, h₁, h₂, rfl, rfl⟩
    exact ⟨(d₁, p₁), h₁, (d₂, p₂), h₂, rfl⟩

theorem ck_laws_cocycle (P) : CocycleLaw ckAlg P := fun r x _ d p => by
  show (d, p) ∈ delta (graft (some r) x) ↔ _
  rw [grafting_cocycle, List.mem_cons, List.mem_map]
  constructor
  · rintro (e | ⟨⟨d', p'⟩, h, e⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact .inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact .inl ⟨p', h, rfl⟩
  · rintro (⟨p₁, h, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inr ⟨(d, p₁), h, rfl⟩
    · exact .inl rfl

/-- **the fold theorem specialises to CK on the par/rule fragment**: the admissible cuts of
`⟦t⟧` are exactly the pairs `(⟦t|D⟧, ⟦t|Dᶜ⟧)` for `D` a configuration of `t`.
Read through the forest ↪ poset embedding (Yeats–Zalel 2024 §2.3; see the header): the
dependence order of `t` is a forest with roots maximal, and its downset ⊗ upset splits — its
configurations and their complements — are the admissible cuts (pruned ⊗ trunk) of `⟦t⟧`. -/
theorem ck_fold_split (t : SP) (h : NoSeq t) (s : Shape t) (d p : Forest (Option Nat)) :
    (d, p) ∈ delta (den ckAlg t s) ↔ Spl ckAlg t s d p :=
  fold_split_noSeq rfl rfl ck_laws_unit ck_laws_leaf (ck_laws_bialg _) (ck_laws_cocycle _) t h s d p

/-- **with multiplicity**: the number of admissible cuts of `⟦t⟧` is the number of
configurations of `t` -/
theorem ck_card : ∀ (t : SP), NoSeq t → ∀ s : Shape t,
    (delta (den ckAlg t s)).length = Nat.card (Config (ord t s))
  | .K, _, () => by rw [Nat.card_eq_fintype_card]; rfl
  | .I, _, () => by rw [Nat.card_eq_fintype_card]; rfl
  | .sum p _, h, .inl a => ck_card p h.1 a
  | .sum _ q, h, .inr b => ck_card q h.2 b
  | .par p q, h, s => by
    show (delta (append (den ckAlg p s.1) (den ckAlg q s.2))).length = _
    rw [length_delta_append, ck_card p h.1 s.1, ck_card q h.2 s.2]
    exact ((Nat.card_congr (configPar (ord p s.1) (ord q s.2))).trans (Nat.card_prod _ _)).symm
  | .rule r p, h, s => by
    show (delta (graft (some r) (den ckAlg p s))).length = _
    rw [grafting_cocycle, List.length_cons, List.length_map, ck_card p h s]
    exact ((Nat.card_congr ((configSeq (ord p s) fun _ _ : Unit => false).trans
      ((Equiv.refl _).sumCongr neRoot))).trans (by rw [Nat.card_sum, (Nat.card_unique : Nat.card Unit = 1)])).symm

/-! ### The split laws alone do not make a fold factor through the order (Δ8 1(a)) -/

/-- `a ∥ (a ; 0)` -/
abbrev ckT₁ : SP := .par .I (.rule 0 .I)
/-- `(a ; 0) ∥ a` -/
abbrev ckT₂ : SP := .par (.rule 0 .I) .I

/-- the two have isomorphic labelled dependence orders (swap the factors) -/
def ckIso : PomIso (depPom ckT₁ ((), ())) (depPom ckT₂ ((), ())) :=
  ⟨Equiv.sumComm _ _, by rintro (⟨⟩ | ⟨⟨⟩ | ⟨⟩⟩) (⟨⟩ | ⟨⟨⟩ | ⟨⟩⟩) <;> rfl,
    by rintro (⟨⟩ | ⟨⟨⟩ | ⟨⟩⟩) <;> rfl⟩

/-- **`ck_not_factor`**: `ckAlg` satisfies the unit, leaf, bialgebra and cocycle laws on the
par/rule fragment (`ck_fold_split`), yet folds the two isomorphic orders to different planar
forests. So `resumable_factors_pom` needs `par_comm` (`OrderLaws`), not only the split laws. -/
theorem ck_not_factor : den ckAlg ckT₁ ((), ()) ≠ den ckAlg ckT₂ ((), ()) := by decide

end Hopfkin.Bridges
