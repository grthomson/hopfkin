-- P17, Δ8 item 4(a)–(b): status classifiers. Σ₂ = {d, p} with allowed pairs {dd, dp, pp}, and
-- Σ = {d, a, p} with allowed pairs {dd, da, dp, ap, pp}. A homomorphism from (P, <) sends every
-- `x < y` to an allowed pair.
--   * (a) `configHom`, `cellHom`: Config P ≃ Hom(P, Σ₂) and Cell P ≃ Hom(P, Σ). These are the same
--     labellings read as maps; the defining conditions coincide (`downClosed_iff_hom`,
--     `isCell_iff_hom`). With payloads (`LCell`, `LConfig`: a status and a `D`, `A` or `P`
--     payload at each position) the isomorphisms are natural in `D`, `A`, `P` (`lcell_natural`).
--   * (b) the cell laws, re-derived on homomorphisms:
--     - `hom_par`: disjoint union gives the product (for any allowed-pairs relation);
--     - `hom_seq`, `glue_iff`: ordinal sum glues two maps iff (latest status of the first,
--       earliest status of the second) is allowed (statuses ordered d < a < p);
--     - `hom_lex`: lexicographic sum gives the composition law with nonempty blocks; the block
--       classes `cls` form a homomorphism (`isCell_lex_iff`).
import Hopfkin.Dissect.Comp

namespace Hopfkin.Dissect

variable {α β : Type}

/-- Σ₂'s allowed pairs, `true` = done: dd, dp, pp -/
def ok2 (a b : Bool) : Bool := a || !b

/-- Σ's allowed pairs: dd, da, dp, ap, pp -/
def ok3 : Prog → Prog → Bool
  | .done, _ => true
  | _, .pending => true
  | _, _ => false

/-- a homomorphism from `(α, lt)` to statuses with allowed pairs `ok` -/
def IsHom {σ : Type} (lt : α → α → Bool) (ok : σ → σ → Bool) (f : α → σ) : Prop :=
  ∀ x y, lt x y = true → ok (f x) (f y) = true

theorem downClosed_iff_hom (lt : α → α → Bool) (D : α → Bool) : DownClosed lt D ↔ IsHom lt ok2 D := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ => ?_
  cases D x <;> cases D y <;> simp [ok2]

theorem isCell_iff_hom (lt : α → α → Bool) (c : α → Prog) : IsCell lt c ↔ IsHom lt ok3 c := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ => ?_
  cases c x <;> cases c y <;> simp [ok3]

/-- **(a)** Config P ≃ Hom(P, Σ₂) -/
def configHom (lt : α → α → Bool) : Config lt ≃ {D : α → Bool // IsHom lt ok2 D} :=
  Equiv.subtypeEquivRight fun D => downClosed_iff_hom lt D

/-- **(a)** Cell P ≃ Hom(P, Σ) -/
def cellHom (lt : α → α → Bool) : Cell lt ≃ {c : α → Prog // IsHom lt ok3 c} :=
  Equiv.subtypeEquivRight fun c => isCell_iff_hom lt c

/-! ### Payloads: naturality in the done / active / pending types -/

/-- the payload type of a status -/
def Pay (D A P : Type) : Prog → Type
  | .done => D
  | .active => A
  | .pending => P

/-- statuses with payloads: `D + A + P` -/
abbrev Sig (D A P : Type) : Type := Σ s : Prog, Pay D A P s

def Pay.map {D A P D' A' P' : Type} (fd : D → D') (fa : A → A') (fp : P → P') :
    ∀ s, Pay D A P s → Pay D' A' P' s
  | .done => fd
  | .active => fa
  | .pending => fp

/-- labelled homomorphisms: the status part is a homomorphism to Σ -/
def LCell (lt : α → α → Bool) (D A P : Type) : Type :=
  {f : α → Sig D A P // IsHom lt (fun u v => ok3 u.1 v.1) f}

/-- **(a), labelled**: a labelled homomorphism is a cell with a payload of the right kind at
each position -/
def lcellEquiv (lt : α → α → Bool) (D A P : Type) :
    LCell lt D A P ≃ Σ c : Cell lt, ∀ x, Pay D A P (c.1 x) where
  toFun f := ⟨⟨fun x => (f.1 x).1, (isCell_iff_hom _ _).2 f.2⟩, fun x => (f.1 x).2⟩
  invFun g := ⟨fun x => ⟨g.1.1 x, g.2 x⟩, (isCell_iff_hom _ _).1 g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- relabelling payloads -/
def LCell.map {lt : α → α → Bool} {D A P D' A' P' : Type} (fd : D → D') (fa : A → A') (fp : P → P')
    (f : LCell lt D A P) : LCell lt D' A' P' :=
  ⟨fun x => ⟨(f.1 x).1, Pay.map fd fa fp _ (f.1 x).2⟩, f.2⟩

/-- **naturality**: the isomorphism commutes with relabelling the payloads -/
theorem lcell_natural {lt : α → α → Bool} {D A P D' A' P' : Type} (fd : D → D') (fa : A → A')
    (fp : P → P') (f : LCell lt D A P) :
    lcellEquiv lt D' A' P' (f.map fd fa fp) =
      ⟨(lcellEquiv lt D A P f).1, fun x => Pay.map fd fa fp _ ((lcellEquiv lt D A P f).2 x)⟩ := rfl

/-- the two-status version -/
def Pay2 (D P : Type) : Bool → Type
  | true => D
  | false => P

def LConfig (lt : α → α → Bool) (D P : Type) : Type :=
  {f : α → Σ b : Bool, Pay2 D P b // IsHom lt (fun u v => ok2 u.1 v.1) f}

def lconfigEquiv (lt : α → α → Bool) (D P : Type) :
    LConfig lt D P ≃ Σ E : Config lt, ∀ x, Pay2 D P (E.1 x) where
  toFun f := ⟨⟨fun x => (f.1 x).1, (downClosed_iff_hom _ _).2 f.2⟩, fun x => (f.1 x).2⟩
  invFun g := ⟨fun x => ⟨g.1.1 x, g.2 x⟩, (downClosed_iff_hom _ _).1 g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### (b) The cell laws from the classifier -/

/-- **disjoint union gives the product**, for any allowed-pairs relation -/
def hom_par {σ : Type} (lp : α → α → Bool) (lq : β → β → Bool) (ok : σ → σ → Bool) :
    {f : α ⊕ β → σ // IsHom (parR lp lq) ok f} ≃ {g : α → σ // IsHom lp ok g} × {h : β → σ // IsHom lq ok h} where
  toFun f := (⟨f.1 ∘ Sum.inl, fun x y h => f.2 (.inl x) (.inl y) h⟩, ⟨f.1 ∘ Sum.inr, fun x y h => f.2 (.inr x) (.inr y) h⟩)
  invFun p := ⟨Sum.elim p.1.1 p.2.1, by
    intro u v h
    rcases u with x | x <;> rcases v with y | y
    · exact p.1.2 x y h
    · simp [parR] at h
    · simp [parR] at h
    · exact p.2.2 x y h⟩
  left_inv f := Subtype.ext (funext fun u => by rcases u with u | u <;> rfl)
  right_inv _ := rfl

/-- statuses in the order d < a < p -/
def code : Prog → Nat
  | .done => 0
  | .active => 1
  | .pending => 2

/-- the allowed pairs, on codes: `s < t`, or `s = t` not active -/
def okN (s t : Nat) : Prop := s < t ∨ (s = t ∧ s ≠ 1)

instance (s t : Nat) : Decidable (okN s t) := by unfold okN; infer_instance

theorem ok3_iff (u v : Prog) : ok3 u v = true ↔ okN (code u) (code v) := by
  cases u <;> cases v <;> simp [ok3, okN, code]

theorem okN_mono {s t s' t' : Nat} (h : okN s t) (hs : s' ≤ s) (ht : t ≤ t') : okN s' t' := by
  unfold okN at *; omega

theorem code_lt (u : Prog) : code u < 3 := by cases u <;> simp [code]

section Ends
variable [Fintype α] [Nonempty α]

/-- earliest status (in the order d < a < p) -/
def lo (f : α → Prog) : Nat := Finset.univ.inf' Finset.univ_nonempty fun a => code (f a)
/-- latest status -/
def hi (f : α → Prog) : Nat := Finset.univ.sup' Finset.univ_nonempty fun a => code (f a)

theorem lo_le (f : α → Prog) (a : α) : lo f ≤ code (f a) := Finset.inf'_le _ (Finset.mem_univ a)
theorem le_hi (f : α → Prog) (a : α) : code (f a) ≤ hi f := Finset.le_sup' (fun a => code (f a)) (Finset.mem_univ a)
theorem exists_lo (f : α → Prog) : ∃ a, lo f = code (f a) := by
  obtain ⟨a, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun a => code (f a)
  exact ⟨a, h⟩
theorem exists_hi (f : α → Prog) : ∃ a, hi f = code (f a) := by
  obtain ⟨a, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun a => code (f a)
  exact ⟨a, h⟩
theorem hi_lt (f : α → Prog) : hi f < 3 := by obtain ⟨a, h⟩ := exists_hi f; rw [h]; exact code_lt _
theorem lo_lt (f : α → Prog) : lo f < 3 := by obtain ⟨a, h⟩ := exists_lo f; rw [h]; exact code_lt _

end Ends

/-- **every cross pair is allowed iff (latest of the first, earliest of the second) is** -/
theorem glue_iff [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α → Prog) (h : β → Prog) :
    (∀ a b, ok3 (g a) (h b) = true) ↔ okN (hi g) (lo h) := by
  refine ⟨fun H => ?_, fun H a b => (ok3_iff _ _).2 (okN_mono H (le_hi g a) (lo_le h b))⟩
  obtain ⟨a, ha⟩ := exists_hi g; obtain ⟨b, hb⟩ := exists_lo h
  rw [ha, hb]; exact (ok3_iff _ _).1 (H a b)

/-- **ordinal sum**: a map on `p ; q` is a homomorphism iff both parts are and the latest status
of the first and the earliest of the second form an allowed pair -/
theorem hom_seq [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (lp : α → α → Bool)
    (lq : β → β → Bool) (f : α ⊕ β → Prog) :
    IsHom (seqR lp lq) ok3 f ↔
      IsHom lp ok3 (f ∘ Sum.inl) ∧ IsHom lq ok3 (f ∘ Sum.inr) ∧ okN (hi (f ∘ Sum.inl)) (lo (f ∘ Sum.inr)) := by
  rw [← glue_iff]
  refine ⟨fun H => ⟨fun x y h => H (.inl x) (.inl y) h, fun x y h => H (.inr x) (.inr y) h,
    fun a b => H (.inl a) (.inr b) rfl⟩, fun ⟨H₁, H₂, H₃⟩ => ?_⟩
  intro u v h
  rcases u with x | x <;> rcases v with y | y
  · exact H₁ x y h
  · exact H₃ x y
  · simp [seqR] at h
  · exact H₂ x y h

/-- **lexicographic sum** (nonempty blocks): the composition law, on homomorphisms -/
theorem hom_lex {β : α → Type} [DecidableEq α] [∀ i, Fintype (β i)] {lp : α → α → Bool}
    {lq : ∀ i, β i → β i → Bool} (hne : ∀ i, Nonempty (β i)) (c : (Σ i, β i) → Prog) :
    IsHom (lexR lp lq) ok3 c ↔ (∀ i, IsHom (lq i) ok3 (blk c i)) ∧ IsHom lp ok3 fun i => cls (blk c i) := by
  simp only [← isCell_iff_hom]; exact isCell_lex_iff hne c

end Hopfkin.Dissect
