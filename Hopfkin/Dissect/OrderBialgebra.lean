import Hopfkin.Dissect.Three
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Card
import Mathlib.Algebra.Field.Rat

/-!
# The bialgebra of finite orders

Isomorphism classes of finite strict orders with labels in `L`. The product is parallel composition and
the coproduct sums over the cuts of an order into a down-set and its complement. For `L = Unit` the orders
are unlabelled.
-/

namespace Hopfkin.Orders
open Hopfkin.Dissect TensorProduct

/-- A finite labelled strict order. -/
structure FinOrd (L : Type) where
  α : Type
  fin : Finite α
  lt : α → α → Bool
  strict : IsStrict lt
  lab : α → L

variable {L : Type}
attribute [instance] FinOrd.fin

/-- Isomorphism of labelled orders. -/
structure Iso (X Y : FinOrd L) where
  e : X.α ≃ Y.α
  lt : ∀ a b, Y.lt (e a) (e b) = X.lt a b
  lab : ∀ a, Y.lab (e a) = X.lab a

namespace Iso
variable {X Y Z X' Y' : FinOrd L}
def refl (X : FinOrd L) : Iso X X := ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩
def symm (i : Iso X Y) : Iso Y X :=
  ⟨i.e.symm, fun a b => by rw [← i.lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun a => by rw [← i.lab, Equiv.apply_symm_apply]⟩
def trans (i : Iso X Y) (j : Iso Y Z) : Iso X Z :=
  ⟨i.e.trans j.e, fun a b => (j.lt _ _).trans (i.lt a b), fun a => (j.lab _).trans (i.lab a)⟩
end Iso

namespace FinOrd

def empty (L : Type) : FinOrd L :=
  ⟨Empty, inferInstance, fun x => x.elim, ⟨fun x => x.elim, fun x => x.elim⟩, fun x => x.elim⟩

/-- Parallel composition. -/
def par (X Y : FinOrd L) : FinOrd L :=
  ⟨X.α ⊕ Y.α, inferInstance, parR X.lt Y.lt, parR_strict X.strict Y.strict, Sum.elim X.lab Y.lab⟩

/-- The order on some of the events. -/
def res (X : FinOrd L) (D : X.α → Bool) : FinOrd L :=
  ⟨{a // D a = true}, inferInstance, fun a b => X.lt a.1 b.1,
    ⟨fun a => X.strict.1 a.1, fun _ _ _ h k => X.strict.2 _ _ _ h k⟩, fun a => X.lab a.1⟩

end FinOrd
open FinOrd

variable {X Y Z X' Y' : FinOrd L}

def isoEmpty (h : X.α → False) (k : Y.α → False) : Iso X Y :=
  ⟨⟨fun a => (h a).elim, fun a => (k a).elim, fun a => (h a).elim, fun a => (k a).elim⟩,
    fun a => (h a).elim, fun a => (h a).elim⟩

def isoPar (i : Iso X X') (j : Iso Y Y') : Iso (X.par Y) (X'.par Y') :=
  ⟨Equiv.sumCongr i.e j.e, by rintro (a | a) (b | b); exacts [i.lt a b, rfl, rfl, j.lt a b],
    by rintro (a | a); exacts [i.lab a, j.lab a]⟩

def parComm (X Y : FinOrd L) : Iso (X.par Y) (Y.par X) :=
  ⟨Equiv.sumComm _ _, by rintro (a | a) (b | b) <;> rfl, by rintro (a | a) <;> rfl⟩

def parAssoc (X Y Z : FinOrd L) : Iso ((X.par Y).par Z) (X.par (Y.par Z)) :=
  ⟨Equiv.sumAssoc _ _ _, by rintro ((a | a) | a) ((b | b) | b) <;> rfl,
    by rintro ((a | a) | a) <;> rfl⟩

def emptyPar (X : FinOrd L) : Iso ((empty L).par X) X :=
  ⟨Equiv.emptySum Empty X.α, by
    rintro (a | a) (b | b); exacts [a.elim, a.elim, b.elim, rfl],
    by rintro (a | a); exacts [a.elim, rfl]⟩

def resIso (i : Iso X Y) (D : Y.α → Bool) : Iso (X.res (D ∘ i.e)) (Y.res D) :=
  ⟨i.e.subtypeEquiv fun _ => Iff.rfl, fun a b => i.lt a.1 b.1, fun a => i.lab a.1⟩

def resPar (X Y : FinOrd L) (D : (X.par Y).α → Bool) :
    Iso ((X.par Y).res D) ((X.res (D ∘ Sum.inl)).par (Y.res (D ∘ Sum.inr))) :=
  ⟨Equiv.subtypeSum, by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> rfl, by rintro ⟨a | a, ha⟩ <;> rfl⟩

/-- Restricting twice. -/
def resRes (X : FinOrd L) (D : X.α → Bool) (E : {a // D a = true} → Bool) (G : X.α → Bool)
    (h : ∀ a (ha : D a = true), E ⟨a, ha⟩ = G a) (k : ∀ a, G a = true → D a = true) :
    Iso ((X.res D).res E) (X.res G) :=
  ⟨⟨fun a => ⟨a.1.1, (h a.1.1 a.1.2).symm.trans a.2⟩,
    fun a => ⟨⟨a.1, k a.1 a.2⟩, (h a.1 (k a.1 a.2)).trans a.2⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

def resAll (X : FinOrd L) (D : X.α → Bool) (h : ∀ a, D a = true) : Iso (X.res D) X :=
  ⟨Equiv.subtypeUnivEquiv h, fun _ _ => rfl, fun _ => rfl⟩

/-! ### Isomorphism classes -/

/-- An order on `Fin n`. -/
structure Raw (L : Type) where
  n : ℕ
  lt : Fin n → Fin n → Bool
  strict : IsStrict lt
  lab : Fin n → L

def Raw.ord (r : Raw L) : FinOrd L := ⟨Fin r.n, inferInstance, r.lt, r.strict, r.lab⟩

noncomputable def raw (X : FinOrd L) : Raw L :=
  let e := Finite.equivFin X.α
  ⟨Nat.card X.α, fun i j => X.lt (e.symm i) (e.symm j),
    ⟨fun _ => X.strict.1 _, fun _ _ _ => X.strict.2 _ _ _⟩, fun i => X.lab (e.symm i)⟩

noncomputable def rawIso (X : FinOrd L) : Iso (raw X).ord X :=
  ⟨(Finite.equivFin X.α).symm, fun _ _ => rfl, fun _ => rfl⟩

instance rawSetoid (L : Type) : Setoid (Raw L) :=
  ⟨fun r s => Nonempty (Iso r.ord s.ord),
    ⟨fun _ => ⟨.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩⟩

/-- Finite orders up to isomorphism. -/
def Cls (L : Type) : Type := Quotient (rawSetoid L)

noncomputable def cls (X : FinOrd L) : Cls L := Quotient.mk _ (raw X)

theorem sound (i : Iso X Y) : cls X = cls Y :=
  Quotient.sound ⟨((rawIso X).trans i).trans (rawIso Y).symm⟩

theorem cls_raw (r : Raw L) : cls r.ord = Quotient.mk _ r := Quotient.sound ⟨rawIso r.ord⟩

theorem ind {P : Cls L → Prop} (h : ∀ X, P (cls X)) (c : Cls L) : P c := by
  induction c using Quotient.inductionOn with
  | _ r => rw [← cls_raw]; exact h _

theorem indRaw {P : Cls L → Prop} (h : ∀ r : Raw L, P (cls r.ord)) (c : Cls L) : P c := by
  induction c using Quotient.inductionOn with
  | _ r => rw [← cls_raw]; exact h _

def lift {T : Type*} (f : FinOrd L → T) (hf : ∀ X Y, Iso X Y → f X = f Y) : Cls L → T :=
  Quotient.lift (fun r => f r.ord) fun _ _ ⟨i⟩ => hf _ _ i

theorem lift_cls {T : Type*} (f : FinOrd L → T) (hf) (X : FinOrd L) : lift f hf (cls X) = f X :=
  hf _ _ (rawIso X)

/-- Parallel composition of classes. -/
noncomputable def parCls : Cls L → Cls L → Cls L :=
  lift (fun X => lift (fun Y => cls (X.par Y)) fun _ _ i => sound (isoPar (.refl _) i))
    fun X X' i => funext fun c => by
      induction c using ind with
      | _ Y =>
        change lift (fun Y => cls (X.par Y)) _ (cls Y) = lift (fun Y => cls (X'.par Y)) _ (cls Y)
        rw [lift_cls, lift_cls]
        exact sound (isoPar i (.refl _))

theorem parCls_cls (X Y : FinOrd L) : parCls (cls X) (cls Y) = cls (X.par Y) :=
  (congrFun (lift_cls _ _ X) (cls Y)).trans (lift_cls _ _ Y)

noncomputable instance : Zero (Cls L) := ⟨cls (empty L)⟩
noncomputable instance : Add (Cls L) := ⟨parCls⟩

/-- Parallel composition is written additively. -/
noncomputable instance : AddCommMonoid (Cls L) where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_assoc a b c := by
    induction a using ind with | _ X => induction b using ind with | _ Y => induction c using ind with | _ Z =>
    change parCls (parCls (cls X) (cls Y)) (cls Z) = parCls (cls X) (parCls (cls Y) (cls Z))
    simp only [parCls_cls]
    exact sound (parAssoc X Y Z)
  zero_add a := by
    induction a using ind with | _ X => exact (parCls_cls _ _).trans (sound (emptyPar X))
  add_zero a := by
    induction a using ind with | _ X =>
      exact (parCls_cls _ _).trans (sound ((parComm _ _).trans (emptyPar X)))
  add_comm a b := by
    induction a using ind with | _ X => induction b using ind with | _ Y =>
    exact (parCls_cls _ _).trans ((sound (parComm X Y)).trans (parCls_cls _ _).symm)

theorem cls_par (X Y : FinOrd L) : cls (X.par Y) = cls X + cls Y := (parCls_cls X Y).symm

theorem cls_empty (h : X.α → False) : cls X = 0 := sound (isoEmpty h Empty.elim)

/-- The number of events of a class. -/
noncomputable def card : Cls L → ℕ := lift (fun X => Nat.card X.α) fun _ _ i => Nat.card_congr i.e

theorem card_cls (X : FinOrd L) : card (cls X) = Nat.card X.α := lift_cls _ _ X

/-- The number of events, which adds up under parallel composition. -/
noncomputable def size : Cls L →+ ℕ where
  toFun := card
  map_zero' := by
    haveI : IsEmpty (empty L).α := inferInstanceAs (IsEmpty Empty)
    exact (card_cls (empty L)).trans Nat.card_of_isEmpty
  map_add' a b := by
    induction a using ind with | _ X => induction b using ind with | _ Y =>
    rw [← cls_par, card_cls, card_cls, card_cls]
    exact Nat.card_sum

theorem size_cls (X : FinOrd L) : size (cls X) = Nat.card X.α := card_cls X

theorem size_eq_zero (c : Cls L) (h : size c = 0) : c = 0 := by
  induction c using ind with | _ X =>
  rw [size_cls, Finite.card_eq_zero_iff] at h
  exact cls_empty h.elim

/-! ### Sums over cuts -/

section Cuts
variable {M : Type*} [AddCommMonoid M]

noncomputable instance (X : FinOrd L) : Fintype (Config X.lt) :=
  haveI : Finite (Config X.lt) := inferInstanceAs (Finite {D : X.α → Bool // DownClosed X.lt D})
  Fintype.ofFinite _

/-- The past and the future of a cut. -/
noncomputable def past (X : FinOrd L) (D : X.α → Bool) : Cls L := cls (X.res D)
noncomputable def future (X : FinOrd L) (D : X.α → Bool) : Cls L := cls (X.res fun a => !D a)

/-- Sum over the cuts of an order. -/
noncomputable def cutSum (X : FinOrd L) (f : Cls L → Cls L → M) : M :=
  ∑ D : Config X.lt, f (past X D.1) (future X D.1)

theorem cutSum_iso (i : Iso X Y) (f : Cls L → Cls L → M) : cutSum X f = cutSum Y f := by
  let e : Config Y.lt ≃ Config X.lt :=
    { toFun := fun D => ⟨D.1 ∘ i.e, fun a b h hb => D.2 _ _ ((i.lt a b).trans h) hb⟩
      invFun := fun D => ⟨D.1 ∘ i.symm.e, fun a b h hb => D.2 _ _ ((i.symm.lt a b).trans h) hb⟩
      left_inv := fun D => Subtype.ext (funext fun x => congrArg D.1 (i.e.apply_symm_apply x))
      right_inv := fun D => Subtype.ext (funext fun x => congrArg D.1 (i.e.symm_apply_apply x)) }
  refine (Fintype.sum_equiv e _ _ fun D => ?_).symm
  exact congrArg₂ f (sound (resIso i D.1)).symm (sound (resIso i fun a => !D.1 a)).symm

theorem cutSum_par (X Y : FinOrd L) (f : Cls L → Cls L → M) :
    cutSum (X.par Y) f = cutSum X fun a b => cutSum Y fun c d => f (a + c) (b + d) := by
  let e : Config (X.par Y).lt ≃ Config X.lt × Config Y.lt :=
    { toFun := fun D => (⟨D.1 ∘ Sum.inl, fun a b h => D.2 (.inl a) (.inl b) h⟩,
        ⟨D.1 ∘ Sum.inr, fun a b h => D.2 (.inr a) (.inr b) h⟩)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, by
        rintro (a | a) (b | b) h
        exacts [p.1.2 a b h, (nomatch h), (nomatch h), p.2.2 a b h]⟩
      left_inv := fun D => Subtype.ext (funext fun x => by cases x <;> rfl)
      right_inv := fun _ => rfl }
  unfold cutSum
  rw [← Fintype.sum_prod_type' (f := fun (D : Config X.lt) (E : Config Y.lt) =>
    f (past X D.1 + past Y E.1) (future X D.1 + future Y E.1))]
  refine Fintype.sum_equiv e _ _ fun D => ?_
  refine congrArg₂ f ?_ ?_
  · exact (sound (resPar X Y D.1)).trans (cls_par _ _)
  · exact (sound (resPar X Y fun a => !D.1 a)).trans (cls_par _ _)

theorem cutSum_empty (f : Cls L → Cls L → M) : cutSum (empty L) f = f 0 0 := by
  haveI : Unique (Config (empty L).lt) :=
    ⟨⟨⟨fun x => Empty.elim x, fun x => Empty.elim x⟩⟩, fun D =>
      Subtype.ext (funext fun x => Empty.elim x)⟩
  unfold cutSum
  rw [Fintype.sum_subsingleton _ default]
  exact congrArg₂ f (cls_empty fun x => Empty.elim x.1) (cls_empty fun x => Empty.elim x.1)

/-- One cut inside another. -/
def Le (A B : Config X.lt) : Prop := ∀ x, A.1 x = true → B.1 x = true

/-- The part between two cuts. -/
noncomputable def between (X : FinOrd L) (A B : X.α → Bool) : Cls L := cls (X.res fun a => B a && !A a)

/-- Cuts of the past of `B` are the cuts inside `B`. -/
def under (B : Config X.lt) : Config (X.res B.1).lt ≃ {A : Config X.lt // Le A B} where
  toFun E := ⟨⟨fun x => if h : B.1 x = true then E.1 ⟨x, h⟩ else false, by
      intro x y l hy
      by_cases h : B.1 y = true
      · have hx := B.2 x y l h
        simp only [h, hx, dif_pos] at hy ⊢
        exact E.2 ⟨x, hx⟩ ⟨y, h⟩ l hy
      · simp [h] at hy⟩, fun x hx => by
      by_contra h
      simp [h] at hx⟩
  invFun A := ⟨fun x => A.1.1 x.1, fun x y l hy => A.1.2 x.1 y.1 l hy⟩
  left_inv E := Subtype.ext (funext fun x => dif_pos x.2)
  right_inv A := Subtype.ext (Subtype.ext (funext fun x => by
    by_cases h : B.1 x = true
    · exact dif_pos h
    · refine (dif_neg h).trans ?_
      cases hA : A.1.1 x
      · rfl
      · exact (h (A.2 x hA)).elim))

/-- Cuts of the future of `A` are the cuts containing `A`. -/
def over (A : Config X.lt) : Config (X.res fun a => !A.1 a).lt ≃ {B : Config X.lt // Le A B} where
  toFun E := ⟨⟨fun x => if h : (!A.1 x) = true then E.1 ⟨x, h⟩ else true, by
      intro x y l hy
      by_cases hx : (!A.1 x) = true
      · have h : (!A.1 y) = true := by
          cases e : A.1 y
          · rfl
          · rw [A.2 x y l e] at hx; exact absurd hx (by simp)
        exact (dif_pos hx).trans (E.2 ⟨x, hx⟩ ⟨y, h⟩ l ((dif_pos h).symm.trans hy))
      · exact dif_neg hx⟩, fun x hx => dif_neg (by simp [hx])⟩
  invFun B := ⟨fun x => B.1.1 x.1, fun x y l hy => B.1.2 x.1 y.1 l hy⟩
  left_inv E := Subtype.ext (funext fun x => dif_pos x.2)
  right_inv B := Subtype.ext (Subtype.ext (funext fun x => by
    by_cases h : (!A.1 x) = true
    · exact dif_pos h
    · refine (dif_neg h).trans ?_
      have : A.1 x = true := by simpa using h
      exact (B.2 x this).symm))

/-- Cutting the past again and cutting the future again both list the nested pairs of cuts. -/
theorem cutSum_assoc (X : FinOrd L) (f : Cls L → Cls L → Cls L → M) :
    (∑ B : Config X.lt, cutSum (X.res B.1) fun a b => f a b (future X B.1)) =
    ∑ A : Config X.lt, cutSum (X.res fun a => !A.1 a) fun b c => f (past X A.1) b c := by
  classical
  have l : ∀ B : Config X.lt, (cutSum (X.res B.1) fun a b => f a b (future X B.1)) =
      ∑ A : Config X.lt, if Le A B then f (past X A.1) (between X A.1 B.1) (future X B.1) else 0 := by
    intro B
    rw [← Finset.sum_filter, Finset.sum_subtype (p := fun A => Le A B) _ (by simp)]
    refine Fintype.sum_equiv (under B) _ _ fun E => ?_
    have h : ∀ a (ha : B.1 a = true), E.1 ⟨a, ha⟩ = (under B E).1.1 a := by
      intro a ha; change _ = dite _ _ _; rw [dif_pos ha]
    refine congrArg₂ (fun a b => f a b (future X B.1)) ?_ ?_
    · exact sound (resRes X _ _ _ h (under B E).2)
    · refine sound (resRes X _ _ _ (fun a ha => ?_) fun a ha => ((Bool.and_eq_true _ _).mp ha).1)
      simp only [h, ha, Bool.true_and]
  have r : ∀ A : Config X.lt, (cutSum (X.res fun a => !A.1 a) fun b c => f (past X A.1) b c) =
      ∑ B : Config X.lt, if Le A B then f (past X A.1) (between X A.1 B.1) (future X B.1) else 0 := by
    intro A
    rw [← Finset.sum_filter, Finset.sum_subtype (p := fun B => Le A B) _ (by simp)]
    refine Fintype.sum_equiv (over A) _ _ fun E => ?_
    have h : ∀ a (ha : (!A.1 a) = true), E.1 ⟨a, ha⟩ = (over A E).1.1 a := by
      intro a ha; change _ = dite _ _ _; rw [dif_pos ha]
    refine congrArg₂ (fun b c => f (past X A.1) b c) ?_ ?_
    · refine sound (resRes X _ _ _ (fun a ha => ?_) fun a ha => ((Bool.and_eq_true _ _).mp ha).2)
      simp only [h, ha, Bool.and_true]
    · refine sound (resRes X _ _ _ (fun a ha => ?_) fun a ha => ?_)
      · simp only [h]
      · have := (over A E).2 a
        cases e : A.1 a
        · rfl
        · rw [this e] at ha; exact absurd ha (by simp)
  simp only [l, r]
  exact Finset.sum_comm

/-- Only the empty cut has an empty past. -/
theorem cutSum_left (X : FinOrd L) (f : Cls L → Cls L → M) (h : ∀ a b, size a ≠ 0 → f a b = 0) :
    cutSum X f = f 0 (cls X) := by
  let D₀ : Config X.lt := ⟨fun _ => false, fun _ _ _ h => h⟩
  unfold cutSum
  rw [Finset.sum_eq_single D₀]
  · exact congrArg₂ f (cls_empty fun a => Bool.false_ne_true a.2) (sound (resAll X _ fun _ => rfl))
  · intro D _ ne
    refine h _ _ fun z => ne (Subtype.ext (funext fun x => ?_))
    rw [past, size_cls, Finite.card_eq_zero_iff] at z
    cases e : D.1 x
    · rfl
    · exact (z.false ⟨x, e⟩).elim
  · intro n; exact absurd (Finset.mem_univ _) n

/-- Only the full cut has an empty future. -/
theorem cutSum_right (X : FinOrd L) (f : Cls L → Cls L → M) (h : ∀ a b, size b ≠ 0 → f a b = 0) :
    cutSum X f = f (cls X) 0 := by
  let D₀ : Config X.lt := ⟨fun _ => true, fun _ _ _ h => h⟩
  unfold cutSum
  rw [Finset.sum_eq_single D₀]
  · exact congrArg₂ f (sound (resAll X _ fun _ => rfl)) (cls_empty fun a => Bool.false_ne_true a.2)
  · intro D _ ne
    refine h _ _ fun z => ne (Subtype.ext (funext fun x => ?_))
    rw [future, size_cls, Finite.card_eq_zero_iff] at z
    cases e : D.1 x
    · exact (z.false ⟨x, by simp [e]⟩).elim
    · rfl
  · intro n; exact absurd (Finset.mem_univ _) n

theorem map_cutSum {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module ℚ M] [Module ℚ N]
    (g : M →ₗ[ℚ] N) (X : FinOrd L) (f : Cls L → Cls L → M) :
    g (cutSum X f) = cutSum X fun a b => g (f a b) := map_sum g _ _

theorem size_cut (X : FinOrd L) (D : X.α → Bool) :
    size (past X D) + size (future X D) = size (cls X) := by
  classical
  haveI := Fintype.ofFinite X.α
  rw [past, future, size_cls, size_cls, size_cls]
  have : X.α ≃ {a // D a = true} ⊕ {a // (!D a) = true} :=
    (Equiv.sumCompl fun a => D a = true).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun a => by cases D a <;> simp))
  exact (Nat.card_congr this |>.trans Nat.card_sum).symm

/-- Sums over the cuts of a class. -/
noncomputable def cut (c : Cls L) (f : Cls L → Cls L → M) : M :=
  lift (fun X => cutSum X f) (fun _ _ i => cutSum_iso i f) c

theorem cut_cls (X : FinOrd L) (f : Cls L → Cls L → M) : cut (cls X) f = cutSum X f := lift_cls _ _ X

end Cuts

/-! ### The bialgebra -/

set_option backward.isDefEq.respectTransparency false

/-- Formal combinations of finite orders. -/
def H (L : Type) : Type := AddMonoidAlgebra ℚ (Cls L)
noncomputable instance : CommRing (H L) := inferInstanceAs (CommRing (AddMonoidAlgebra ℚ (Cls L)))
noncomputable instance : Algebra ℚ (H L) := inferInstanceAs (Algebra ℚ (AddMonoidAlgebra ℚ (Cls L)))

/-- An order as an element of `H`. -/
noncomputable def of (c : Cls L) : H L := AddMonoidAlgebra.single c 1

theorem of_add (a b : Cls L) : of (a + b) = of a * of b := by
  have := AddMonoidAlgebra.single_mul_single (R := ℚ) a b 1 1
  rw [one_mul] at this
  exact this.symm

theorem of_zero : of (0 : Cls L) = 1 := rfl

/-- An algebra map out of `H` is given by its values on orders. -/
noncomputable def ofHom {A : Type} [CommRing A] [Algebra ℚ A] (g : Cls L → A) (h0 : g 0 = 1)
    (h : ∀ a b, g (a + b) = g a * g b) : H L →ₐ[ℚ] A :=
  AddMonoidAlgebra.lift ℚ A (Cls L) ⟨⟨fun c => g c.toAdd, h0⟩, fun a b => h a.toAdd b.toAdd⟩

theorem ofHom_of {A : Type} [CommRing A] [Algebra ℚ A] (g : Cls L → A) (h0 h) (c : Cls L) :
    ofHom g h0 h (of c) = g c :=
  (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)

theorem hom_ext {A : Type} [Semiring A] [Algebra ℚ A] {f g : H L →ₐ[ℚ] A}
    (h : ∀ X : FinOrd L, f (of (cls X)) = g (of (cls X))) : f = g :=
  AddMonoidAlgebra.algHom_ext fun c => by
    induction c using ind with | _ X => exact h X

/-- `Δ` sums over cuts, the past on the left. -/
noncomputable def comulHom : H L →ₐ[ℚ] H L ⊗[ℚ] H L :=
  ofHom (fun c => cut c fun a b => of a ⊗ₜ[ℚ] of b)
    ((cut_cls _ _).trans (cutSum_empty _))
    fun a b => by
      induction a using ind with | _ X => induction b using ind with | _ Y =>
      beta_reduce
      rw [← cls_par, cut_cls, cut_cls, cut_cls, cutSum_par]
      simp only [cutSum, of_add, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul]

open Classical in
/-- The counit is `1` on the empty order and `0` on others. -/
noncomputable def counitHom : H L →ₐ[ℚ] ℚ :=
  ofHom (fun c => if size c = 0 then 1 else 0) (by simp) fun a b => by
    beta_reduce
    rw [map_add]
    by_cases h : size a = 0 <;> by_cases k : size b = 0 <;> simp [h, k]

theorem comulHom_of (X : FinOrd L) :
    comulHom (of (cls X)) = cutSum X fun a b => of a ⊗ₜ[ℚ] of b :=
  (ofHom_of _ _ _ _).trans (cut_cls _ _)

theorem counitHom_ne {c : Cls L} (h : size c ≠ 0) : counitHom (of c) = 0 :=
  (ofHom_of _ _ _ _).trans (if_neg h)

theorem counitHom_zero : counitHom (of (0 : Cls L)) = 1 := (congrArg _ of_zero).trans (map_one _)

theorem comul_coassoc (X : FinOrd L) :
    TensorProduct.assoc ℚ (H L) (H L) (H L)
      (Algebra.TensorProduct.map (comulHom (L := L)) (.id ℚ (H L)) (comulHom (of (cls X)))) =
    Algebra.TensorProduct.map (.id ℚ (H L)) (comulHom (L := L)) (comulHom (of (cls X))) := by
  have l (c : H L) (Y : FinOrd L) :
      TensorProduct.assoc ℚ (H L) (H L) (H L) (comulHom (of (cls Y)) ⊗ₜ[ℚ] c) =
      cutSum Y fun a b => of a ⊗ₜ[ℚ] (of b ⊗ₜ[ℚ] c) := by
    rw [comulHom_of]
    exact map_cutSum ((TensorProduct.assoc ℚ (H L) (H L) (H L)).toLinearMap ∘ₗ
      (TensorProduct.mk ℚ (H L ⊗[ℚ] H L) (H L)).flip c) Y _
  have r (c : H L) (Y : FinOrd L) : c ⊗ₜ[ℚ] comulHom (of (cls Y)) =
      cutSum Y fun a b => c ⊗ₜ[ℚ] (of a ⊗ₜ[ℚ] of b) := by
    rw [comulHom_of]
    exact map_cutSum (TensorProduct.mk ℚ (H L) (H L ⊗[ℚ] H L) c) Y _
  rw [comulHom_of]
  refine (map_cutSum ((TensorProduct.assoc ℚ (H L) (H L) (H L)).toLinearMap ∘ₗ
    (Algebra.TensorProduct.map (comulHom (L := L)) (.id ℚ (H L))).toLinearMap) X _).trans
    (Eq.trans ?_ (map_cutSum (Algebra.TensorProduct.map (.id ℚ (H L)) (comulHom (L := L))).toLinearMap X _).symm)
  refine Eq.trans ?_ ((cutSum_assoc X fun a b c => of a ⊗ₜ[ℚ] (of b ⊗ₜ[ℚ] of c)).trans ?_)
  · exact Finset.sum_congr rfl fun B _ => l _ _
  · exact Finset.sum_congr rfl fun A _ => (r _ _).symm

theorem counit_left (X : FinOrd L) :
    Algebra.TensorProduct.map (counitHom (L := L)) (.id ℚ (H L)) (comulHom (of (cls X))) =
      (1 : ℚ) ⊗ₜ[ℚ] of (cls X) := by
  rw [comulHom_of]
  refine (map_cutSum (Algebra.TensorProduct.map (counitHom (L := L)) (.id ℚ (H L))).toLinearMap X _).trans
    ((cutSum_left X (fun a b => counitHom (of a) ⊗ₜ[ℚ] of b) fun a b h => ?_).trans ?_)
  · change counitHom (of a) ⊗ₜ[ℚ] of b = 0
    rw [counitHom_ne h, TensorProduct.zero_tmul]
  · rw [counitHom_zero]

theorem counit_right (X : FinOrd L) :
    Algebra.TensorProduct.map (.id ℚ (H L)) (counitHom (L := L)) (comulHom (of (cls X))) =
      of (cls X) ⊗ₜ[ℚ] (1 : ℚ) := by
  rw [comulHom_of]
  refine (map_cutSum (Algebra.TensorProduct.map (.id ℚ (H L)) (counitHom (L := L))).toLinearMap X _).trans
    ((cutSum_right X (fun a b => of a ⊗ₜ[ℚ] counitHom (of b)) fun a b h => ?_).trans ?_)
  · change of a ⊗ₜ[ℚ] counitHom (of b) = 0
    rw [counitHom_ne h, TensorProduct.tmul_zero]
  · rw [counitHom_zero]

/-- The bialgebra of finite orders. -/
noncomputable instance : Bialgebra ℚ (H L) :=
  Bialgebra.ofAlgHom comulHom counitHom (hom_ext comul_coassoc) (hom_ext counit_left)
    (hom_ext counit_right)

/-- `Δ X = ∑ X|D ⊗ X|Dᶜ` over the down-sets `D`. -/
theorem comul_of (X : FinOrd L) : Coalgebra.comul (R := ℚ) (of (cls X)) =
    ∑ D : Config X.lt, of (cls (X.res D.1)) ⊗ₜ[ℚ] of (cls (X.res fun a => !D.1 a)) := comulHom_of X

/-- Orders with `n` events. -/
noncomputable def grade (L : Type) : ℕ → Submodule ℚ (H L) := AddMonoidAlgebra.gradeBy ℚ (size (L := L))

noncomputable instance : GradedAlgebra (grade L) :=
  inferInstanceAs (GradedAlgebra (AddMonoidAlgebra.gradeBy ℚ (size (L := L))))

end Hopfkin.Orders
#print axioms Hopfkin.Orders.comul_of
