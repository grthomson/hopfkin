-- P17, A2c and the composition law of A2e. Composition substitutes a block (a finite order) at
-- every position of `p`; the order between blocks comes from `p` (the lexicographic sum). Blocks
-- are classified done / pending / active ("started": neither all done nor all pending).
-- * cells:   `A_{p∘q} = A_p(Q(d), Q(p), A_q − Q(d) − Q(p))` when no block is empty;
-- * configurations: `σ(p∘q) = A_p(Q(d), Q(p), σq⁺)` (the a = 0 case);
-- * causal splits (positional chain rule): block-uniform relations off the focus block.
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.Subst

namespace Hopfkin.Dissect

variable {α : Type} {β : α → Type} [DecidableEq α] (lp : α → α → Bool) (lq : ∀ i, β i → β i → Bool)

/-- the composite order: by blocks, then inside a block -/
def lexR : (Σ i, β i) → (Σ i, β i) → Bool
  | ⟨i, x⟩, ⟨j, y⟩ => lp i j || if h : i = j then lq j (h ▸ x) y else false

variable {lp lq}

theorem lexR_same (i : α) (x y : β i) : lexR lp lq ⟨i, x⟩ ⟨i, y⟩ = (lp i i || lq i x y) := by
  simp [lexR]

theorem lexR_diff {i j : α} (h : i ≠ j) (x : β i) (y : β j) : lexR lp lq ⟨i, x⟩ ⟨j, y⟩ = lp i j := by
  simp [lexR, h]

/-- class of a block: all done, all pending, or started -/
def cls {γ : Type} [Fintype γ] (b : γ → Prog) : Prog :=
  if ∀ x, b x = .done then .done else if ∀ x, b x = .pending then .pending else .active

theorem cls_eq_done {γ : Type} [Fintype γ] (b : γ → Prog) : cls b = .done ↔ ∀ x, b x = .done := by
  unfold cls; split_ifs with h1 h2 <;> simp_all

theorem cls_ne_pending {γ : Type} [Fintype γ] [Nonempty γ] (b : γ → Prog) :
    cls b ≠ .pending ↔ ∃ x, b x ≠ .pending := by
  unfold cls
  split_ifs with h1 h2
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    obtain ⟨x⟩ := ‹Nonempty γ›; exact ⟨x, by simp [h1 x]⟩
  · simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_not]; exact h2
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]; push_neg at h2; exact h2

def blk (c : (Σ i, β i) → Prog) (i : α) : β i → Prog := fun x => c ⟨i, x⟩

variable [∀ i, Fintype (β i)]

/-- **The composite cell condition** (blocks nonempty): a labelling is a cell of the composite iff
every block is a cell and the block classes form a cell of `p`. -/
theorem isCell_lex_iff (hne : ∀ i, Nonempty (β i)) (c : (Σ i, β i) → Prog) :
    IsCell (lexR lp lq) c ↔ (∀ i, IsCell (lq i) (blk c i)) ∧ IsCell lp fun i => cls (blk c i) := by
  constructor
  · intro hc
    refine ⟨fun i x y hxy hy => hc ⟨i, x⟩ ⟨i, y⟩ (by simp [lexR_same, hxy]) hy, fun i j hij hj => ?_⟩
    haveI := hne j
    obtain ⟨y, hy⟩ := (cls_ne_pending _).1 hj
    exact (cls_eq_done _).2 fun x => hc ⟨i, x⟩ ⟨j, y⟩ (by simp [lexR, hij]) hy
  · rintro ⟨hb, hp⟩ ⟨i, x⟩ ⟨j, y⟩ h hy
    cases hij : lp i j
    · simp only [lexR, hij, Bool.false_or] at h
      split at h
      · next e => subst e; exact hb i x y h hy
      · cases h
    · haveI := hne j
      exact (cls_eq_done _).1 (hp i j hij ((cls_ne_pending _).2 ⟨y, hy⟩)) x

/-- **A2e, composition law, as an isomorphism preserving every label** (blocks nonempty):
`A_{p∘q} = A_p(Q(d), Q(p), A_q − Q(d) − Q(p))`. A block in class done is a `Q(d)`-structure, in class
pending a `Q(p)`-structure, in class active a cell neither all done nor all pending. -/
def compCell (hne : ∀ i, Nonempty (β i)) :
    Cell (lexR lp lq) ≃ {f : ∀ i, Cell (lq i) // IsCell lp fun i => cls (f i).1} where
  toFun c := ⟨fun i => ⟨blk c.1 i, ((isCell_lex_iff hne c.1).1 c.2).1 i⟩,
    ((isCell_lex_iff hne c.1).1 c.2).2⟩
  invFun f := ⟨fun u => (f.1 u.1).1 u.2, (isCell_lex_iff hne _).2 ⟨fun i => (f.1 i).2, f.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- labels are carried position by position (`⟨i, x⟩ ↦ x` in block `i`) -/
theorem compCell_lab (hne : ∀ i, Nonempty (β i)) (c : Cell (lexR lp lq)) (i : α) (x : β i) :
    ((compCell hne c).1 i).1 x = c.1 ⟨i, x⟩ := rfl

theorem downClosed_iff_isCell {γ : Type} (lt : γ → γ → Bool) (D : γ → Bool) :
    DownClosed lt D ↔ IsCell lt (statB D) := by
  refine ⟨fun h => statB_isCell ⟨D, h⟩, fun h x y hxy hy => ?_⟩
  have := h x y hxy (by simp [statB, hy])
  unfold statB at this; cases hD : D x <;> simp_all

/-- **A2c, progress states:** `σ(p∘q) = A_p(Q(d), Q(p), σq⁺)` (blocks nonempty): a configuration
of the composite is a configuration of each block whose classes form a cell of `p`; the started
blocks are the configurations neither all done nor all pending. -/
def compConfig (hne : ∀ i, Nonempty (β i)) :
    Config (lexR lp lq) ≃ {f : ∀ i, Config (lq i) // IsCell lp fun i => cls (statB (f i).1)} where
  toFun D := ⟨fun i => ⟨fun x => D.1 ⟨i, x⟩, (downClosed_iff_isCell _ _).2
      (((isCell_lex_iff hne _).1 ((downClosed_iff_isCell _ _).1 D.2)).1 i)⟩,
    ((isCell_lex_iff hne _).1 ((downClosed_iff_isCell _ _).1 D.2)).2⟩
  invFun f := ⟨fun u => (f.1 u.1).1 u.2, (downClosed_iff_isCell _ _).2 ((isCell_lex_iff hne _).2
    ⟨fun i => (downClosed_iff_isCell _ _).1 (f.1 i).2, f.2⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Positional chain rule for causal splits -/

omit [∀ i, Fintype (β i)] in
/-- in the focus block, positions relate as in the block -/
theorem rel_lex_same [∀ i, DecidableEq (β i)] (hp : ∀ i, lp i i = false) (i : α) (x y : β i) :
    rel (lexR lp lq) ⟨i, x⟩ ⟨i, y⟩ = rel (lq i) x y := by
  simp [rel, lexR_same, hp]

omit [∀ i, Fintype (β i)] in
/-- off the focus block, a whole block relates as its index does in `p` (clowns below, jokers
above, concurrent if incomparable): `Diss3(p∘q) = Diss3 p [Q(d), Q(p), Q(c)] · Diss3 q` -/
theorem rel_lex_diff [∀ i, DecidableEq (β i)] {i j : α} (h : j ≠ i) (x : β i) (y : β j) :
    rel (lexR lp lq) ⟨i, x⟩ ⟨j, y⟩ = rel lp i j := by
  have hne : (⟨j, y⟩ : Σ i, β i) ≠ ⟨i, x⟩ := fun e => h (congrArg Sigma.fst e)
  simp [rel, hne, h, lexR_diff h, lexR_diff (Ne.symm h)]

end Hopfkin.Dissect
