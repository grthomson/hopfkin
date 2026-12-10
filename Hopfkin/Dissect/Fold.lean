-- P17, A6b: the fold theorem, for the concrete SP syntax with rule nodes.
-- A *resumable interpretation* is a target `M` with `unit`, `leaf`, `seqM`, `parM`, `rootM r` and
-- a split relation `split m d p` ("(d, p) is a (done, pending) split of m"), satisfying local laws
-- on folded values:
--   * bialgebra law (`parM`): split is multiplicative;
--   * infinitesimal law (`seqM`): Loday–Ronco (split the left with the right pending, or the right
--     with the left done);
--   * cocycle law (`rootM r`): B₊ (root pending over any split of the premises, or all done);
--   * plus `unit`/`leaf` splits and the unit laws the empty restriction needs.
-- `Spl t s` are the syntactic splits `(⟦t|D⟧, ⟦t|Dᶜ⟧)`, `D` a configuration; `t|D` restricts a
-- shape to a set of positions (again an SP term). Each constructor's `Spl` decomposes exactly as
-- its law (`spl_par`, `spl_seq`, `spl_rule`); `fold_split` follows by induction.
import Hopfkin.Dissect.SP

namespace Hopfkin.Dissect

universe u

/-- concrete SP terms (shapes): what a restriction of a shape to some positions is -/
inductive SPTerm where
  | nil
  | leaf
  | seq (a b : SPTerm)
  | par (a b : SPTerm)
  | rule (r : Nat) (a : SPTerm)
  deriving DecidableEq, Repr

/-- the restriction of a shape to the positions in `D`: dropped leaves become `nil`, a dropped root
leaves its premises -/
def restrict : (t : SP) → (s : Shape t) → (Pos t s → Bool) → SPTerm
  | .K, _, _ => .nil
  | .I, _, D => bif D () then .leaf else .nil
  | .sum p _, .inl a, D => restrict p a D
  | .sum _ q, .inr b, D => restrict q b D
  | .seq p q, s, D => .seq (restrict p s.1 (D ∘ Sum.inl)) (restrict q s.2 (D ∘ Sum.inr))
  | .par p q, s, D => .par (restrict p s.1 (D ∘ Sum.inl)) (restrict q s.2 (D ∘ Sum.inr))
  | .rule r p, s, D =>
      bif D (Sum.inr ()) then .rule r (restrict p s (D ∘ Sum.inl)) else restrict p s (D ∘ Sum.inl)

/-- a shape as a term -/
abbrev embed (t : SP) (s : Shape t) : SPTerm := restrict t s fun _ => true

/-- a target with the term operations and a (done, pending) split relation -/
structure ResAlg (M : Type u) where
  unit : M
  leaf : M
  seqM : M → M → M
  parM : M → M → M
  rootM : Nat → M → M
  split : M → M → M → Prop

variable {M : Type u} (A : ResAlg M)

/-- the fold from the syntax -/
def SPTerm.fold : SPTerm → M
  | .nil => A.unit
  | .leaf => A.leaf
  | .seq a b => A.seqM (a.fold) (b.fold)
  | .par a b => A.parM (a.fold) (b.fold)
  | .rule r a => A.rootM r (a.fold)

/-- the fold is the unique map commuting with the operations -/
theorem SPTerm.fold_unique (h : SPTerm → M) (h0 : h .nil = A.unit) (h1 : h .leaf = A.leaf)
    (hs : ∀ a b, h (.seq a b) = A.seqM (h a) (h b)) (hp : ∀ a b, h (.par a b) = A.parM (h a) (h b))
    (hr : ∀ r a, h (.rule r a) = A.rootM r (h a)) : ∀ t, h t = t.fold A
  | .nil => h0
  | .leaf => h1
  | .seq a b => by rw [hs, fold_unique h h0 h1 hs hp hr a, fold_unique h h0 h1 hs hp hr b]; rfl
  | .par a b => by rw [hp, fold_unique h h0 h1 hs hp hr a, fold_unique h h0 h1 hs hp hr b]; rfl
  | .rule r a => by rw [hr, fold_unique h h0 h1 hs hp hr a]; rfl

/-- the denotation of a shape -/
abbrev den (t : SP) (s : Shape t) : M := (embed t s).fold A

/-- values of the fold -/
def Img (m : M) : Prop := ∃ u : SPTerm, m = u.fold A

/-- the syntactic splits of a shape, through the fold -/
def Spl (t : SP) (s : Shape t) (d p : M) : Prop :=
  ∃ D : Config (ord t s), d = (restrict t s D.1).fold A ∧ p = (restrict t s fun x => !D.1 x).fold A

/-! ### The laws, on the values satisfying `P` -/

structure UnitLaws (P : M → Prop) : Prop where
  seq_unit_l : ∀ y, P y → A.seqM A.unit y = y
  seq_unit_r : ∀ x, P x → A.seqM x A.unit = x
  par_unit : A.parM A.unit A.unit = A.unit

def SplitUnit : Prop := ∀ d p, A.split A.unit d p ↔ d = A.unit ∧ p = A.unit

def SplitLeaf : Prop :=
  ∀ d p, A.split A.leaf d p ↔ (d = A.leaf ∧ p = A.unit) ∨ (d = A.unit ∧ p = A.leaf)

/-- **bialgebra law**: the split of `parM` is multiplicative -/
def BialgLaw (P : M → Prop) : Prop := ∀ x y, P x → P y → ∀ d p, A.split (A.parM x y) d p ↔
  ∃ d₁ p₁ d₂ p₂, A.split x d₁ p₁ ∧ A.split y d₂ p₂ ∧ d = A.parM d₁ d₂ ∧ p = A.parM p₁ p₂

/-- **infinitesimal law**: the split of `seqM` is Loday–Ronco -/
def InfLaw (P : M → Prop) : Prop := ∀ x y, P x → P y → ∀ d p, A.split (A.seqM x y) d p ↔
  (∃ p₁, A.split x d p₁ ∧ p = A.seqM p₁ y) ∨ (∃ d₂, A.split y d₂ p ∧ d = A.seqM x d₂)

/-- **cocycle law**: the split of `rootM r` is B₊'s -/
def CocycleLaw (P : M → Prop) : Prop := ∀ r x, P x → ∀ d p, A.split (A.rootM r x) d p ↔
  (∃ p₁, A.split x d p₁ ∧ p = A.rootM r p₁) ∨ (d = A.rootM r x ∧ p = A.unit)

/-- the local laws of a resumable interpretation, on the values satisfying `P` -/
structure Laws (P : M → Prop) : Prop where
  units : UnitLaws A P
  split_unit : SplitUnit A
  split_leaf : SplitLeaf A
  bialg : BialgLaw A P
  inf : InfLaw A P
  cocycle : CocycleLaw A P

variable {A}

theorem img_fold (u : SPTerm) : Img A (u.fold A) := ⟨u, rfl⟩

/-- the empty restriction denotes the unit -/
theorem fold_false (hs : A.seqM A.unit A.unit = A.unit) (hp : A.parM A.unit A.unit = A.unit) :
    ∀ t s, (restrict t s fun _ => false).fold A = A.unit
  | .K, _ => rfl
  | .I, _ => rfl
  | .sum p _, .inl a => fold_false hs hp p a
  | .sum _ q, .inr b => fold_false hs hp q b
  | .seq p q, s => (congrArg₂ A.seqM (fold_false hs hp p s.1) (fold_false hs hp q s.2)).trans hs
  | .par p q, s => (congrArg₂ A.parM (fold_false hs hp p s.1) (fold_false hs hp q s.2)).trans hp
  | .rule _ p, s => fold_false hs hp p s

theorem UnitLaws.fold_false (hU : UnitLaws A (Img A)) :
    ∀ t s, (restrict t s fun _ => false).fold A = A.unit :=
  Hopfkin.Dissect.fold_false (hU.seq_unit_l _ (img_fold .nil)) hU.par_unit

section DC
variable {α β : Type} {lp : α → α → Bool} {lq : β → β → Bool}

theorem dc_seq_left {D : α → Bool} (h : DownClosed lp D) :
    DownClosed (seqR lp lq) (Sum.elim D fun _ => false) := fun
  | .inl x, .inl y, hxy, hy => h x y hxy hy
  | .inr _, .inr _, _, hy => by simp at hy
  | .inl _, .inr _, _, hy => by simp at hy
  | .inr _, .inl _, hxy, _ => by simp [seqR] at hxy

theorem dc_seq_right {D : β → Bool} (h : DownClosed lq D) :
    DownClosed (seqR lp lq) (Sum.elim (fun _ => true) D) := fun
  | .inl _, _, _, _ => rfl
  | .inr x, .inr y, hxy, hy => h x y hxy hy
  | .inr _, .inl _, hxy, _ => by simp [seqR] at hxy

theorem dc_inl {D : α ⊕ β → Bool} (h : DownClosed (seqR lp lq) D) : DownClosed lp (D ∘ Sum.inl) :=
  fun x y hxy hy => h (.inl x) (.inl y) hxy hy

theorem dc_inr {D : α ⊕ β → Bool} (h : DownClosed (seqR lp lq) D) : DownClosed lq (D ∘ Sum.inr) :=
  fun x y hxy hy => h (.inr x) (.inr y) hxy hy

end DC

/-! ### Each constructor's syntactic splits decompose as its law -/

theorem spl_K (s : Shape .K) (d p : M) : Spl A .K s d p ↔ d = A.unit ∧ p = A.unit := by
  constructor
  · rintro ⟨D, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨⟨fun _ => false, fun x => Empty.elim x⟩, rfl, rfl⟩

theorem spl_I (s : Shape .I) (d p : M) :
    Spl A .I s d p ↔ (d = A.leaf ∧ p = A.unit) ∨ (d = A.unit ∧ p = A.leaf) := by
  constructor
  · rintro ⟨⟨D, hD⟩, rfl, rfl⟩
    change Unit → Bool at D
    cases h : D ()
    · exact .inr ⟨by simp [restrict, h, SPTerm.fold], by simp [restrict, h, SPTerm.fold]⟩
    · exact .inl ⟨by simp [restrict, h, SPTerm.fold], by simp [restrict, h, SPTerm.fold]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨fun _ => true, fun _ _ h => by simp [ord] at h⟩, rfl, rfl⟩
    · exact ⟨⟨fun _ => false, fun _ _ h => by simp [ord] at h⟩, rfl, rfl⟩

theorem spl_par (p q : SP) (s : Shape (.par p q)) (d r : M) : Spl A (.par p q) s d r ↔
    ∃ d₁ p₁ d₂ p₂, Spl A p s.1 d₁ p₁ ∧ Spl A q s.2 d₂ p₂ ∧ d = A.parM d₁ d₂ ∧ r = A.parM p₁ p₂ := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    exact ⟨_, _, _, _, ⟨(configPar (ord p s.1) (ord q s.2) D).1, rfl, rfl⟩,
      ⟨(configPar (ord p s.1) (ord q s.2) D).2, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨_, _, _, _, ⟨D₁, rfl, rfl⟩, ⟨D₂, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨(configPar (ord p s.1) (ord q s.2)).symm (D₁, D₂), rfl, rfl⟩

theorem spl_seq (hU : UnitLaws A (Img A)) (p q : SP) (s : Shape (.seq p q)) (d r : M) :
    Spl A (.seq p q) s d r ↔ (∃ p₁, Spl A p s.1 d p₁ ∧ r = A.seqM p₁ (den A q s.2)) ∨
      (∃ d₂, Spl A q s.2 d₂ r ∧ d = A.seqM (den A p s.1) d₂) := by
  have hz := hU.fold_false
  constructor
  · rintro ⟨D, rfl, rfl⟩
    by_cases h : ∃ y, D.1 (.inr y) = true
    · obtain ⟨y, hy⟩ := h
      have hl : (fun x => D.1 (.inl x)) = fun _ => true :=
        funext fun x => D.2 (.inl x) (.inr y) rfl hy
      have hl' : (fun x => !D.1 (.inl x)) = fun _ => false := funext fun x => by
        simp [show D.1 (.inl x) = true from congrFun hl x]
      refine .inr ⟨(restrict q s.2 (D.1 ∘ Sum.inr)).fold A,
        ⟨⟨D.1 ∘ Sum.inr, dc_inr D.2⟩, rfl, ?_⟩, ?_⟩
      · show A.seqM ((restrict p s.1 fun x => !D.1 (.inl x)).fold A) _ = _
        rw [hl', hz, hU.seq_unit_l _ (img_fold _)]; rfl
      · show A.seqM ((restrict p s.1 fun x => D.1 (.inl x)).fold A) _ = _
        rw [hl]
    · push_neg at h
      have hr : (fun y => D.1 (.inr y)) = fun _ => false := funext fun y => by simpa using h y
      have hr' : (fun y => !D.1 (.inr y)) = fun _ => true := funext fun y => by simpa using h y
      refine .inl ⟨(restrict p s.1 fun x => !D.1 (.inl x)).fold A,
        ⟨⟨D.1 ∘ Sum.inl, dc_inl D.2⟩, ?_, rfl⟩, ?_⟩
      · show A.seqM _ ((restrict q s.2 fun y => D.1 (.inr y)).fold A) = _
        rw [hr, hz, hU.seq_unit_r _ (img_fold _)]
      · show A.seqM _ ((restrict q s.2 fun y => !D.1 (.inr y)).fold A) = _
        rw [hr']; rfl
  · rintro (⟨p₁, ⟨D₁, rfl, rfl⟩, rfl⟩ | ⟨d₂, ⟨D₂, rfl, rfl⟩, rfl⟩)
    · refine ⟨⟨Sum.elim D₁.1 fun _ => false, dc_seq_left D₁.2⟩, ?_, rfl⟩
      show _ = A.seqM ((restrict p s.1 D₁.1).fold A) ((restrict q s.2 fun _ => false).fold A)
      rw [hz, hU.seq_unit_r _ (img_fold _)]
    · refine ⟨⟨Sum.elim (fun _ => true) D₂.1, dc_seq_right D₂.2⟩, rfl, ?_⟩
      show _ = A.seqM ((restrict p s.1 fun _ => false).fold A) _
      rw [hz, hU.seq_unit_l _ (img_fold _)]; rfl

theorem spl_rule (hz : ∀ t s, (restrict t s fun _ => false).fold A = A.unit) (r : Nat) (p : SP)
    (s : Shape (.rule r p)) (d q : M) : Spl A (.rule r p) s d q ↔
      (∃ p₁, Spl A p s d p₁ ∧ q = A.rootM r p₁) ∨ (d = A.rootM r (den A p s) ∧ q = A.unit) := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    cases hr : D.1 (Sum.inr ())
    · refine .inl ⟨(restrict p s fun x => !D.1 (.inl x)).fold A,
        ⟨⟨D.1 ∘ Sum.inl, dc_inl D.2⟩, ?_, rfl⟩, ?_⟩
      · simp only [restrict, hr, cond_false]
      · simp only [restrict, hr, Bool.not_false, cond_true]; rfl
    · have hl : (fun x => D.1 (.inl x)) = fun _ => true :=
        funext fun x => D.2 (.inl x) (.inr ()) rfl (by rw [hr])
      have hl' : (fun x => !D.1 (.inl x)) = fun _ => false := funext fun x => by
        simp [show D.1 (.inl x) = true from congrFun hl x]
      refine .inr ⟨?_, ?_⟩
      · simp only [restrict, hr, cond_true]
        show A.rootM r ((restrict p s fun x => D.1 (.inl x)).fold A) = _
        rw [hl]
      · simp only [restrict, hr, Bool.not_true, cond_false]
        show (restrict p s fun x => !D.1 (.inl x)).fold A = _
        rw [hl', hz]
  · rintro (⟨p₁, ⟨D₁, rfl, rfl⟩, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨Sum.elim D₁.1 fun _ => false, dc_seq_left D₁.2⟩, rfl, rfl⟩
    · exact ⟨⟨fun _ => true, fun _ _ _ _ => rfl⟩, rfl, (hz p s).symm⟩

/-! ### The fold theorem -/

section Congr
variable {S₁ S₂ T₁ T₂ : M → M → Prop} {x y d r : M}

theorem par_congr (h₁ : ∀ a b, S₁ a b ↔ T₁ a b) (h₂ : ∀ a b, S₂ a b ↔ T₂ a b) :
    (∃ d₁ p₁ d₂ p₂, S₁ d₁ p₁ ∧ S₂ d₂ p₂ ∧ d = A.parM d₁ d₂ ∧ r = A.parM p₁ p₂) ↔
      ∃ d₁ p₁ d₂ p₂, T₁ d₁ p₁ ∧ T₂ d₂ p₂ ∧ d = A.parM d₁ d₂ ∧ r = A.parM p₁ p₂ :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (h₁ _ _) (and_congr_left' (h₂ _ _))

theorem seq_congr (h₁ : ∀ a b, S₁ a b ↔ T₁ a b) (h₂ : ∀ a b, S₂ a b ↔ T₂ a b) :
    ((∃ p₁, S₁ d p₁ ∧ r = A.seqM p₁ y) ∨ (∃ d₂, S₂ d₂ r ∧ d = A.seqM x d₂)) ↔
      ((∃ p₁, T₁ d p₁ ∧ r = A.seqM p₁ y) ∨ (∃ d₂, T₂ d₂ r ∧ d = A.seqM x d₂)) :=
  or_congr (exists_congr fun _ => and_congr_left' (h₁ _ _))
    (exists_congr fun _ => and_congr_left' (h₂ _ _))

theorem rule_congr {k : Nat} (h₁ : ∀ a b, S₁ a b ↔ T₁ a b) :
    ((∃ p₁, S₁ d p₁ ∧ r = A.rootM k p₁) ∨ (d = A.rootM k x ∧ r = A.unit)) ↔
      ((∃ p₁, T₁ d p₁ ∧ r = A.rootM k p₁) ∨ (d = A.rootM k x ∧ r = A.unit)) :=
  or_congr (exists_congr fun _ => and_congr_left' (h₁ _ _)) Iff.rfl

end Congr

/-- **A6b, the fold theorem.** If the laws hold on folded values, the semantic splits of `⟦t⟧`
are exactly the syntactic ones `(⟦t|D⟧, ⟦t|Dᶜ⟧)`, `D` a configuration of `t` -/
theorem fold_split (hA : Laws A (Img A)) :
    ∀ (t : SP) (s : Shape t) (d p : M), A.split (den A t s) d p ↔ Spl A t s d p
  | .K, s, d, p => (hA.split_unit d p).trans (spl_K s d p).symm
  | .I, s, d, p => (hA.split_leaf d p).trans (spl_I s d p).symm
  | .sum p _, .inl a, d, q => fold_split hA p a d q
  | .sum _ q, .inr b, d, p => fold_split hA q b d p
  | .par p q, s, d, r => by
    rw [spl_par]
    refine (hA.bialg _ _ (img_fold _) (img_fold _) d r).trans ?_
    exact par_congr (fold_split hA p s.1) (fold_split hA q s.2)
  | .seq p q, s, d, r => by
    rw [spl_seq hA.units]
    refine (hA.inf _ _ (img_fold _) (img_fold _) d r).trans ?_
    exact seq_congr (fold_split hA p s.1) (fold_split hA q s.2)
  | .rule r p, s, d, q => by
    rw [spl_rule hA.units.fold_false]
    refine (hA.cocycle r _ (img_fold _) d q).trans ?_
    exact rule_congr (fold_split hA p s)

end Hopfkin.Dissect
