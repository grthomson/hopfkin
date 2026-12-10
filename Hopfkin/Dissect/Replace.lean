-- P17, Δ8 item 2 (A7 corollary) and Δ8c (in-flight checkpoints). A replacement `R` gives each
-- action label (`none` for a leaf, `some r` for a root `r`) a shaped term. `sub R t s` replaces
-- every action of `t` by its term: a leaf by `R none`, and `rule r p` by `sub p ; R (some r)` (the
-- root's replacement runs after the premises). The positions of `sub R t s` are blocks over those
-- of `t` (`posSub`), and its order is the lexicographic sum (`posSub_ord`). So each block is a
-- module (hence convex) of the dependence order, and contracting the blocks gives back `t`'s
-- order (a poset).
-- Results (replacements nonempty):
--   * `cellSub`: Cell(σ t) ≃ cells of `t` carrying block cells of matching class. `cellSplit`
--     reads this as Σ c : Cell t, Π i, {b : Cell(σ i) // cls b = c i}: done actions carry the
--     all-done cell, pending ones the all-pending cell, active ones a *proper* cell. Labels are
--     carried position by position (`cellSub_lab`);
--   * `fold_sub`: the fold of `σ t` is the fold of `t` in the algebra whose leaf is `⟦R none⟧`
--     and whose root `r` is `· ; ⟦R (some r)⟧`, for every interpretation, with no laws needed;
--   * `inflight_split` (Δ8c): for a resumable interpretation the splits of `⟦σ t⟧` are exactly
--     the in-flight checkpoints of `t`. These are a cell of `t` (done / active / pending) with a
--     configuration in each block of the matching class. Corollary of `fold_split` and
--     `compConfig`;
--   * `sub_needs_nonempty`: with an empty replacement the cell isomorphism fails (3 vs 1).
import Hopfkin.Dissect.PomLaws
import Hopfkin.Dissect.Nested

namespace Hopfkin.Dissect

/-- a replacement: a shaped term for each action label -/
abbrev Repl : Type := Option Nat → Σ q : SP, Shape q

variable (R : Repl)

/-- replace every action by its term -/
def sub : (t : SP) → Shape t → Σ u : SP, Shape u
  | .K, _ => ⟨.K, ()⟩
  | .I, _ => R none
  | .sum p _, .inl a => sub p a
  | .sum _ q, .inr b => sub q b
  | .seq p q, s => ⟨.seq (sub p s.1).1 (sub q s.2).1, ((sub p s.1).2, (sub q s.2).2)⟩
  | .par p q, s => ⟨.par (sub p s.1).1 (sub q s.2).1, ((sub p s.1).2, (sub q s.2).2)⟩
  | .rule r p, s => ⟨.seq (sub p s).1 (R (some r)).1, ((sub p s).2, (R (some r)).2)⟩

/-- the positions and order of a replacement term -/
abbrev PosR (o : Option Nat) : Type := Pos (R o).1 (R o).2
abbrev ordR (o : Option Nat) : PosR R o → PosR R o → Bool := ord (R o).1 (R o).2
/-- the positions and order of the result -/
abbrev PosS (t : SP) (s : Shape t) : Type := Pos (sub R t s).1 (sub R t s).2
abbrev ordS (t : SP) (s : Shape t) : PosS R t s → PosS R t s → Bool := ord (sub R t s).1 (sub R t s).2

/-- the positions of `σ t`: a block over each position of `t` -/
def posSub : (t : SP) → (s : Shape t) → PosS R t s ≃ Σ i : Pos t s, PosR R (posLab t s i)
  | .K, _ => ⟨fun x => Empty.elim x, fun x => Empty.elim x.1, fun x => Empty.elim x, fun x => Empty.elim x.1⟩
  | .I, _ => (Equiv.uniqueSigma fun _ : Unit => PosR R none).symm
  | .sum p _, .inl a => posSub p a
  | .sum _ q, .inr b => posSub q b
  | .seq p q, s => ((posSub p s.1).sumCongr (posSub q s.2)).trans
      (Equiv.sumSigmaDistrib fun i : Pos p s.1 ⊕ Pos q s.2 => PosR R (posLab (.seq p q) s i)).symm
  | .par p q, s => ((posSub p s.1).sumCongr (posSub q s.2)).trans
      (Equiv.sumSigmaDistrib fun i : Pos p s.1 ⊕ Pos q s.2 => PosR R (posLab (.par p q) s i)).symm
  | .rule r p, s => ((posSub p s).sumCongr (Equiv.uniqueSigma fun _ : Unit => PosR R (some r)).symm).trans
      (Equiv.sumSigmaDistrib fun i : Pos p s ⊕ Unit => PosR R (posLab (.rule r p) s i)).symm

section Lex
variable {α β : Type} [DecidableEq α] [DecidableEq β] {γ : α ⊕ β → Type}

theorem lex_inl {lp : α ⊕ β → α ⊕ β → Bool} {la : α → α → Bool} (h : ∀ a b, lp (.inl a) (.inl b) = la a b)
    (L : ∀ i, γ i → γ i → Bool) (u v : Σ a, γ (.inl a)) :
    lexR lp L ⟨.inl u.1, u.2⟩ ⟨.inl v.1, v.2⟩ = lexR la (fun a => L (.inl a)) u v := by
  obtain ⟨i, x⟩ := u; obtain ⟨j, y⟩ := v
  by_cases e : i = j
  · subst e; simp only [lexR_same, h]
  · rw [lexR_diff (fun h' => e (Sum.inl_injective h')), lexR_diff e, h]

theorem lex_inr {lp : α ⊕ β → α ⊕ β → Bool} {lb : β → β → Bool} (h : ∀ a b, lp (.inr a) (.inr b) = lb a b)
    (L : ∀ i, γ i → γ i → Bool) (u v : Σ b, γ (.inr b)) :
    lexR lp L ⟨.inr u.1, u.2⟩ ⟨.inr v.1, v.2⟩ = lexR lb (fun b => L (.inr b)) u v := by
  obtain ⟨i, x⟩ := u; obtain ⟨j, y⟩ := v
  by_cases e : i = j
  · subst e; simp only [lexR_same, h]
  · rw [lexR_diff (fun h' => e (Sum.inr_injective h')), lexR_diff e, h]

end Lex

/-- **the order of `σ t` is the lexicographic sum** of `t`'s order and the blocks' -/
theorem posSub_ord : ∀ (t : SP) (s : Shape t) (x y : PosS R t s),
    lexR (ord t s) (fun i => ordR R (posLab t s i)) (posSub R t s x) (posSub R t s y) = ordS R t s x y
  | .K, _, x, _ => Empty.elim x
  | .I, _, x, y => by
    show lexR _ _ ⟨(), x⟩ ⟨(), y⟩ = _
    rw [lexR_same]; rfl
  | .sum p _, .inl a, x, y => posSub_ord p a x y
  | .sum _ q, .inr b, x, y => posSub_ord q b x y
  | .seq p q, s, .inl x, .inl y => (lex_inl (fun _ _ => rfl) _ _ _).trans (posSub_ord p s.1 x y)
  | .seq p q, s, .inr x, .inr y => (lex_inr (fun _ _ => rfl) _ _ _).trans (posSub_ord q s.2 x y)
  | .seq p q, s, .inl x, .inr y => lexR_diff Sum.inl_ne_inr _ _
  | .seq p q, s, .inr x, .inl y => lexR_diff Sum.inr_ne_inl _ _
  | .par p q, s, .inl x, .inl y => (lex_inl (fun _ _ => rfl) _ _ _).trans (posSub_ord p s.1 x y)
  | .par p q, s, .inr x, .inr y => (lex_inr (fun _ _ => rfl) _ _ _).trans (posSub_ord q s.2 x y)
  | .par p q, s, .inl x, .inr y => lexR_diff Sum.inl_ne_inr _ _
  | .par p q, s, .inr x, .inl y => lexR_diff Sum.inr_ne_inl _ _
  | .rule r p, s, .inl x, .inl y => (lex_inl (fun _ _ => rfl) _ _ _).trans (posSub_ord p s x y)
  | .rule r p, s, .inr x, .inr y =>
    (lexR_same (lp := ord (.rule r p) s) (lq := fun i => ordR R (posLab (.rule r p) s i))
      (Sum.inr ()) (x : PosR R (some r)) (y : PosR R (some r))).trans rfl
  | .rule r p, s, .inl x, .inr y => lexR_diff Sum.inl_ne_inr _ _
  | .rule r p, s, .inr x, .inl y => lexR_diff Sum.inr_ne_inl _ _

variable {R}

/-- **A7 corollary, cells** (replacements nonempty): Cell(σ t) is the cells of `t` whose
positions carry block cells of matching class -/
def cellSub (hne : ∀ o, Nonempty (PosR R o)) (t : SP) (s : Shape t) :
    Cell (ordS R t s) ≃ {f : ∀ i, Cell (ordR R (posLab t s i)) // IsCell (ord t s) fun i => cls (f i).1} :=
  (cellCongr (posSub R t s) (posSub_ord R t s)).trans (compCell fun _ => hne _)

theorem cellSub_lab (hne : ∀ o, Nonempty (PosR R o)) (t : SP) (s : Shape t) (c : Cell (ordS R t s))
    (i : Pos t s) (x : PosR R (posLab t s i)) :
    ((cellSub hne t s c).1 i).1 x = c.1 ((posSub R t s).symm ⟨i, x⟩) := rfl

/-- the same, as an outer cell with a block cell of the right class at each position: done
positions carry the all-done cell, pending the all-pending, active a proper cell -/
def cellSplit {α : Type} {β : α → Type} [DecidableEq α] [∀ i, Fintype (β i)] (lp : α → α → Bool)
    (lq : ∀ i, β i → β i → Bool) :
    {f : ∀ i, Cell (lq i) // IsCell lp fun i => cls (f i).1} ≃
      Σ c : Cell lp, {g : ∀ i, Cell (lq i) // ∀ i, cls (g i).1 = c.1 i} where
  toFun f := ⟨⟨_, f.2⟩, f.1, fun _ => rfl⟩
  invFun g := ⟨g.2.1, by
    have : (fun i => cls (g.2.1 i).1) = g.1.1 := funext g.2.2
    rw [this]; exact g.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨c, hc⟩, g, hg⟩
    exact Sigma.subtype_ext (Subtype.ext (funext hg)) rfl

/-- **A7 corollary**, as stated: Cell(σ t) ≅ cells `c` of `t` with, at each position `i`, a cell of
`σ i` of class `c i` (proper exactly where `c` is active) -/
def cellSub' (hne : ∀ o, Nonempty (PosR R o)) (t : SP) (s : Shape t) :
    Cell (ordS R t s) ≃ Σ c : Cell (ord t s),
      {g : ∀ i, Cell (ordR R (posLab t s i)) // ∀ i, cls (g i).1 = c.1 i} :=
  (cellSub hne t s).trans (cellSplit _ _)

/-! ### The fold respects replacement -/

variable {M : Type} (A : ResAlg M)

/-- the interpretation of `t` seen through `R`: a leaf is `⟦R none⟧`, root `r` is `· ; ⟦R (some r)⟧` -/
def subAlg (R : Repl) : ResAlg M :=
  { A with leaf := den A (R none).1 (R none).2, rootM := fun r x => A.seqM x (den A (R (some r)).1 (R (some r)).2) }

/-- **the fold of `σ t` is the fold of `t` through `R`** (every interpretation) -/
theorem fold_sub (R : Repl) : ∀ (t : SP) (s : Shape t), den A (sub R t s).1 (sub R t s).2 = den (subAlg A R) t s
  | .K, _ => rfl
  | .I, _ => rfl
  | .sum p _, .inl a => fold_sub R p a
  | .sum _ q, .inr b => fold_sub R q b
  | .seq p q, s => by
    show A.seqM (den A (sub R p s.1).1 (sub R p s.1).2) (den A (sub R q s.2).1 (sub R q s.2).2) =
      A.seqM (den (subAlg A R) p s.1) (den (subAlg A R) q s.2)
    rw [fold_sub R p, fold_sub R q]
  | .par p q, s => by
    show A.parM (den A (sub R p s.1).1 (sub R p s.1).2) (den A (sub R q s.2).1 (sub R q s.2).2) =
      A.parM (den (subAlg A R) p s.1) (den (subAlg A R) q s.2)
    rw [fold_sub R p, fold_sub R q]
  | .rule r p, s => by
    show A.seqM (den A (sub R p s).1 (sub R p s).2) (den A (R (some r)).1 (R (some r)).2) =
      A.seqM (den (subAlg A R) p s) (den A (R (some r)).1 (R (some r)).2)
    rw [fold_sub R p]

/-! ### In-flight checkpoints (Δ8c) -/

/-- configurations of `σ t` are in-flight checkpoints of `t`: block configurations whose classes
form a cell of `t` -/
def configSub (hne : ∀ o, Nonempty (PosR R o)) (t : SP) (s : Shape t) :
    Config (ordS R t s) ≃
      {f : ∀ i, Config (ordR R (posLab t s i)) // IsCell (ord t s) fun i => cls (statB (f i).1)} :=
  (Equiv.subtypeEquiv (Equiv.arrowCongr (posSub R t s) (Equiv.refl Bool)) fun D => by
    constructor
    · intro h u v huv hv
      have := h ((posSub R t s).symm u) ((posSub R t s).symm v)
        (by rw [← posSub_ord]; simpa using huv) (by simpa using hv)
      simpa using this
    · intro h x y hxy hy
      have := h (posSub R t s x) (posSub R t s y) (by rw [posSub_ord]; exact hxy) (by simpa using hy)
      simpa using this).trans (compConfig fun _ => hne _)

/-- the done mask of an in-flight checkpoint, on the positions of `σ t` -/
def ckMask (t : SP) (s : Shape t) (f : ∀ i, Config (ordR R (posLab t s i))) (u : PosS R t s) : Bool :=
  (f (posSub R t s u).1).1 (posSub R t s u).2

/-- **checkpoints at cells are respected by any resumable fold**: the splits of `⟦σ t⟧` are
exactly the (done, pending) folds of the in-flight checkpoints of `t` -/
theorem inflight_split (hA : Laws A (Img A)) (hne : ∀ o, Nonempty (PosR R o)) (t : SP) (s : Shape t)
    (d p : M) : A.split (den A (sub R t s).1 (sub R t s).2) d p ↔
      ∃ f : {f : ∀ i, Config (ordR R (posLab t s i)) // IsCell (ord t s) fun i => cls (statB (f i).1)},
        d = (restrict _ _ (ckMask t s f.1)).fold A ∧
        p = (restrict _ _ fun u => !ckMask t s f.1 u).fold A := by
  rw [fold_split hA]
  have hm : ∀ D, ckMask t s (configSub hne t s D).1 = D.1 := fun D => funext fun u => by
    show D.1 ((posSub R t s).symm (posSub R t s u)) = D.1 u
    rw [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨D, h₁, h₂⟩; exact ⟨configSub hne t s D, by rw [hm]; exact h₁, by rw [hm]; exact h₂⟩
  · rintro ⟨f, h₁, h₂⟩
    obtain ⟨D, rfl⟩ := (configSub hne t s).surjective f
    exact ⟨D, by rw [hm] at h₁; exact h₁, by rw [hm] at h₂; exact h₂⟩

/-! ### An empty replacement breaks the cell isomorphism -/

/-- a leaf stays a leaf; the root `0` is replaced by the empty term -/
def rEmpty : Repl := fun o => o.elim ⟨.I, ()⟩ fun _ => ⟨.K, ()⟩

/-- `σ (a ; 0) = a ; ∅` has 3 cells, but `a ; 0` has a single cell whose root carries a cell of
class `cls ∅ = done` (only all-done) -/
theorem sub_needs_nonempty :
    Fintype.card (Cell (ordS rEmpty (.rule 0 .I) ())) = 3 ∧
      Fintype.card {f : ∀ i, Cell (ordR rEmpty (posLab (.rule 0 .I) () i)) //
        IsCell (ord (.rule 0 .I) ()) fun i => cls (f i).1} = 1 := by
  decide

end Hopfkin.Dissect
