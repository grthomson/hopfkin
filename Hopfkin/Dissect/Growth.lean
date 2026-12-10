-- P17, Δ8 item 3 (A6d): the growth law (Yeats–Zalel's growth step). `growR lt S` adds one new
-- element (`none`) above the down-closure `D(S)` of `S`, incomparable to everything else.
-- Results:
--   * (a) `configGrow`: Config(grow S P) ≃ Config P ⊕ {D ∈ Config P | D(S) ⊆ D}. The new element is
--     pending on the left and done on the right. The isomorphism is natural: labels are carried
--     (`configGrow_symm_inl/inr`);
--   * (c, the split law's key fact) `downC_compl`: on the pending side of a configuration, the new
--     element sits above the down-closure of `S ∩ pending` in the pending order. So both parts of a
--     split of a growth term are again growth terms, and (a) is the split law of growth terms;
--   * (d) `grow_swap`: two growth steps whose new elements are incomparable commute, up to
--     swapping the two new elements;
--   * (f) `grow_empty`, `grow_all`: `S = ∅` is `par` with a point, and `S = everything` is `seq`
--     with a point, i.e. `rule` (the cocycle law, `configGrow_all`). `seq_grow`, `par_grow`
--     translate `seq`/`par` with a growth step on the right into one growth step of the composite.
import Hopfkin.Dissect.Subst
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Option

namespace Hopfkin.Dissect

variable {α : Type} [Fintype α] (lt : α → α → Bool) (S : α → Bool)

/-- the down-closure of `S` -/
def downC (x : α) : Bool := S x || decide (∃ y, S y = true ∧ lt x y = true)

/-- one growth step: a new element `none` above `D(S)`, incomparable to everything else -/
def growR : Option α → Option α → Bool
  | some x, some y => lt x y
  | some x, none => downC lt S x
  | none, _ => false

variable {lt S}

theorem downC_below (hs : IsStrict lt) {x y : α} (h : lt x y = true) (hy : downC lt S y = true) :
    downC lt S x = true := by
  simp only [downC, Bool.or_eq_true, decide_eq_true_eq] at *
  rcases hy with hy | ⟨z, hz, hyz⟩
  exacts [.inr ⟨y, hy, h⟩, .inr ⟨z, hz, hs.2 _ _ _ h hyz⟩]

theorem self_le_downC {x : α} (h : S x = true) : downC lt S x = true := by simp [downC, h]

theorem growR_strict (hs : IsStrict lt) : IsStrict (growR lt S) := by
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_⟩
  · rcases x with _ | x
    · rfl
    · exact hs.1 x
  · rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
      simp only [growR, Bool.false_eq_true] at hxy hyz ⊢
    · exact downC_below hs hxy hyz
    · exact hs.2 _ _ _ hxy hyz

/-! ### (a) The growth law on configurations -/

/-- **(a)**: a configuration of `grow S P` is one of `P` with the new element pending, or one
containing `D(S)` with it done -/
def configGrow : Config (growR lt S) ≃ Config lt ⊕ {D : Config lt // ∀ x, downC lt S x = true → D.1 x = true} where
  toFun D := if h : D.1 none = true then
      .inr ⟨⟨fun x => D.1 (some x), fun x y hxy hy => D.2 (some x) (some y) hxy hy⟩,
        fun x hx => D.2 (some x) none hx h⟩
    else .inl ⟨fun x => D.1 (some x), fun x y hxy hy => D.2 (some x) (some y) hxy hy⟩
  invFun
    | .inl E => ⟨fun o => o.elim false E.1, by
        rintro (_ | x) (_ | y) h hy <;> simp only [growR, Option.elim, Bool.false_eq_true] at h hy ⊢
        exact E.2 x y h hy⟩
    | .inr E => ⟨fun o => o.elim true E.1.1, by
        rintro (_ | x) (_ | y) h hy <;> simp only [growR, Option.elim, Bool.false_eq_true] at h hy ⊢
        · exact E.2 x h
        · exact E.1.2 x y h hy⟩
  left_inv D := by
    by_cases h : D.1 none = true
    · simp only [h, dite_true]; apply Subtype.ext; funext o; rcases o with _ | x
      exacts [h.symm, rfl]
    · simp only [h]; apply Subtype.ext; funext o; rcases o with _ | x
      exacts [(Bool.eq_false_iff.2 h).symm, rfl]
  right_inv
    | .inl E => by simp [Option.elim]
    | .inr E => by simp [Option.elim]

/-- naturality: the labels on the left summand (new element pending) -/
theorem configGrow_symm_inl (E : Config lt) (o : Option α) :
    ((configGrow (S := S)).symm (.inl E)).1 o = o.elim false E.1 := rfl

/-- naturality: the labels on the right summand (new element done) -/
theorem configGrow_symm_inr (E : {D : Config lt // ∀ x, downC lt S x = true → D.1 x = true}) (o : Option α) :
    (configGrow.symm (.inr E)).1 o = o.elim true E.1.1 := rfl

/-! ### (c) Both parts of a split are growth terms -/

/-- the pending order -/
def pendR (l : α → α → Bool) (D : α → Bool) (a b : {x // D x = false}) : Bool := l a.1 b.1

/-- **on the pending side, the new element sits above the down-closure of `S ∩ pending`** (`D`
down-closed): so the pending part of `grow S P` at `D` is `grow (S|Dᶜ) (P|Dᶜ)` -/
theorem downC_compl {D : α → Bool} (hD : DownClosed lt D) (a : {x // D x = false}) :
    downC lt S a.1 = downC (pendR lt D) (fun b => S b.1) a := by
  apply Bool.eq_iff_iff.2
  simp only [downC, pendR, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun h => h.imp id fun ⟨y, hy, hay⟩ => ⟨⟨y, ?_⟩, hy, hay⟩,
    fun h => h.imp id fun ⟨b, hb, hab⟩ => ⟨b.1, hb, hab⟩⟩
  exact Bool.eq_false_iff.2 fun hyD => by
    have := hD _ _ hay hyD; rw [a.2] at this; cases this

/-! ### (d) Incomparable growth steps commute -/

/-- swap the two new elements -/
def swapO : Option (Option α) ≃ Option (Option α) where
  toFun | none => some none | some none => none | some (some x) => some (some x)
  invFun | none => some none | some none => none | some (some x) => some (some x)
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

omit [Fintype α] in
theorem downC_lift [Fintype α] {T : α → Bool} (x : α) :
    downC (growR lt S) (fun o => o.elim false T) (some x) = downC lt T x := by
  simp only [downC, Option.elim, Option.exists, growR, Bool.false_eq_true, false_and, false_or]

theorem downC_lift_none {T : α → Bool} :
    downC (growR lt S) (fun o => o.elim false T) none = false := by
  simp [downC, Option.elim, growR]

/-- **(d)**: adding `S₁` then `S₂` (the second new element not above the first) is adding `S₂`
then `S₁`, with the two new elements swapped. The commutation law an interpretation needs:
`growM S₂ (growM S₁ m) = growM S₁ (growM S₂ m)` up to that reindexing. -/
theorem grow_swap (S₁ S₂ : α → Bool) (u v : Option (Option α)) :
    growR (growR lt S₁) (fun o => o.elim false S₂) (swapO u) (swapO v) =
      growR (growR lt S₂) (fun o => o.elim false S₁) u v := by
  rcases u with _ | _ | x <;> rcases v with _ | _ | y <;>
    simp only [swapO, Equiv.coe_fn_mk, growR, downC_lift, downC_lift_none]

/-! ### (f) The SP laws as growth steps -/

/-- `S = ∅`: `par` with a point -/
theorem grow_empty (x y : Option α) :
    growR lt (fun _ => false) x y =
      parR lt (fun _ _ : Unit => false) (Equiv.optionEquivSumPUnit α x) (Equiv.optionEquivSumPUnit α y) := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp [growR, downC, parR]

/-- `S = everything`: `seq` with a point, i.e. the order of `rule` -/
theorem grow_all (x y : Option α) :
    growR lt (fun _ => true) x y =
      seqR lt (fun _ _ : Unit => false) (Equiv.optionEquivSumPUnit α x) (Equiv.optionEquivSumPUnit α y) := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp [growR, downC, seqR]

/-- the cocycle law as the growth law at `S = everything`: the root pending over any
configuration, or all done -/
def configGrow_all : Config (growR lt fun _ => true) ≃ Config lt ⊕ Unit :=
  configGrow.trans (Equiv.sumCongr (Equiv.refl _)
    ⟨fun _ => (), fun _ => ⟨⟨fun _ => true, fun _ _ _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun E => Subtype.ext (Subtype.ext (funext fun x => (E.2 x (self_le_downC rfl)).symm)),
      fun _ => rfl⟩)

variable {β : Type} [Fintype β] (lp : β → β → Bool)

/-- the new element of the right factor is the new element of the composite -/
def optSum : β ⊕ Option α → Option (β ⊕ α)
  | .inl b => some (.inl b)
  | .inr none => none
  | .inr (some x) => some (.inr x)

/-- `p ; grow S q` is one growth step of `p ; q`, with everything of `p` in the new `S` -/
theorem seq_grow (u v : β ⊕ Option α) :
    seqR lp (growR lt S) u v =
      growR (seqR lp lt) (Sum.elim (fun _ => true) S) (optSum u)
        (optSum v) := by
  rcases u with a | _ | x <;> rcases v with b | _ | y <;>
    simp [seqR, growR, downC, optSum, Sum.exists]

/-- `p ∥ grow S q` is one growth step of `p ∥ q`, with nothing of `p` in the new `S` -/
theorem par_grow (u v : β ⊕ Option α) :
    parR lp (growR lt S) u v =
      growR (parR lp lt) (Sum.elim (fun _ => false) S) (optSum u)
        (optSum v) := by
  rcases u with a | _ | x <;> rcases v with b | _ | y <;>
    simp [parR, growR, downC, optSum, Sum.exists]

end Hopfkin.Dissect
