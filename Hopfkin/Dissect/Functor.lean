-- P17 step 0c: naturality. A labelled family (index set, positions of each index, a label per
-- position) has a polynomial functor `Ext A V = Σ x, Π i : pos x, V (lab x i)`, polymorphic in
-- one type `V ℓ` per label. A label-preserving isomorphism of families (`LIso`: indices, and
-- positions over them, preserving labels) gives a natural isomorphism of the functors.
import Hopfkin.Dissect.Status

namespace Hopfkin.Dissect

variable {L : Type}

/-- a labelled family -/
structure Fam (L : Type) where
  X : Type
  pos : X → Type
  lab : ∀ x, pos x → L

namespace Fam

/-- the polynomial functor of a family -/
abbrev Ext (A : Fam L) (V : L → Type) : Type := Σ x : A.X, ∀ i : A.pos x, V (A.lab x i)

def map (A : Fam L) {V W : L → Type} (f : ∀ l, V l → W l) (u : A.Ext V) : A.Ext W :=
  ⟨u.1, fun i => f _ (u.2 i)⟩

abbrev sum (A B : Fam L) : Fam L where
  X := A.X ⊕ B.X
  pos := Sum.elim A.pos B.pos
  lab | .inl x, i => A.lab x i | .inr y, j => B.lab y j

abbrev prod (A B : Fam L) : Fam L where
  X := A.X × B.X
  pos z := A.pos z.1 ⊕ B.pos z.2
  lab z := Sum.elim (A.lab z.1) (B.lab z.2)

/-- every position carries the label `l` (e.g. a shape factor `q(j)`: all pending) -/
abbrev const (X : Type) (pos : X → Type) (l : L) : Fam L := ⟨X, pos, fun _ _ => l⟩

variable {A B : Fam L} {V W : L → Type}

def extSum : (A.sum B).Ext V ≃ A.Ext V ⊕ B.Ext V where
  toFun | ⟨.inl x, v⟩ => .inl ⟨x, v⟩ | ⟨.inr y, v⟩ => .inr ⟨y, v⟩
  invFun | .inl ⟨x, v⟩ => ⟨.inl x, v⟩ | .inr ⟨y, v⟩ => ⟨.inr y, v⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl

def extProd : (A.prod B).Ext V ≃ A.Ext V × B.Ext V where
  toFun u := (⟨u.1.1, fun i => u.2 (.inl i)⟩, ⟨u.1.2, fun j => u.2 (.inr j)⟩)
  invFun w := ⟨(w.1.1, w.2.1), fun | .inl i => w.1.2 i | .inr j => w.2.2 j⟩
  left_inv _ := Sigma.ext rfl (heq_of_eq (funext fun | .inl _ => rfl | .inr _ => rfl))
  right_inv _ := rfl

theorem extSum_natural (f : ∀ l, V l → W l) (u : (A.sum B).Ext V) :
    extSum ((A.sum B).map f u) = (extSum u).map (A.map f) (B.map f) := by
  obtain ⟨x | y, v⟩ := u <;> rfl

theorem extProd_natural (f : ∀ l, V l → W l) (u : (A.prod B).Ext V) :
    extProd ((A.prod B).map f u) = (A.map f (extProd u).1, B.map f (extProd u).2) := rfl

end Fam

open Fam

/-- a natural isomorphism of the functors of two families -/
structure NatIso (A B : Fam L) where
  iso : ∀ V, A.Ext V ≃ B.Ext V
  nat : ∀ {V W : L → Type} (f : ∀ l, V l → W l) (u : A.Ext V),
    iso W (A.map f u) = B.map f (iso V u)

namespace NatIso
variable {A B C D : Fam L}

def refl (A : Fam L) : NatIso A A := ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩

def symm (φ : NatIso A B) : NatIso B A where
  iso V := (φ.iso V).symm
  nat f u := by
    apply (φ.iso _).injective
    rw [Equiv.apply_symm_apply, φ.nat, Equiv.apply_symm_apply]

def trans (φ : NatIso A B) (ψ : NatIso B C) : NatIso A C where
  iso V := (φ.iso V).trans (ψ.iso V)
  nat f u := by simp only [Equiv.trans_apply, φ.nat, ψ.nat]

def sumCongr (φ : NatIso A B) (ψ : NatIso C D) : NatIso (A.sum C) (B.sum D) where
  iso V := extSum.trans (((φ.iso V).sumCongr (ψ.iso V)).trans extSum.symm)
  nat f u := by obtain ⟨x | y, v⟩ := u <;> simp only [Equiv.trans_apply] <;>
    first | exact congrArg (fun w => extSum.symm (Sum.inl w)) (φ.nat f ⟨x, v⟩)
          | exact congrArg (fun w => extSum.symm (Sum.inr w)) (ψ.nat f ⟨y, v⟩)

def prodCongr (φ : NatIso A B) (ψ : NatIso C D) : NatIso (A.prod C) (B.prod D) where
  iso V := extProd.trans (((φ.iso V).prodCongr (ψ.iso V)).trans extProd.symm)
  nat f u := by
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, extProd_natural]
    rw [φ.nat, ψ.nat]
    exact Sigma.ext rfl (heq_of_eq (funext fun | .inl _ => rfl | .inr _ => rfl))

def sumAssoc (A B C : Fam L) : NatIso ((A.sum B).sum C) (A.sum (B.sum C)) where
  iso _ := { toFun | ⟨.inl (.inl x), v⟩ => ⟨.inl x, v⟩ | ⟨.inl (.inr y), v⟩ => ⟨.inr (.inl y), v⟩
                   | ⟨.inr z, v⟩ => ⟨.inr (.inr z), v⟩
             invFun | ⟨.inl x, v⟩ => ⟨.inl (.inl x), v⟩ | ⟨.inr (.inl y), v⟩ => ⟨.inl (.inr y), v⟩
                    | ⟨.inr (.inr z), v⟩ => ⟨.inr z, v⟩
             left_inv | ⟨.inl (.inl _), _⟩ | ⟨.inl (.inr _), _⟩ | ⟨.inr _, _⟩ => rfl
             right_inv | ⟨.inl _, _⟩ | ⟨.inr (.inl _), _⟩ | ⟨.inr (.inr _), _⟩ => rfl }
  nat _ | ⟨.inl (.inl _), _⟩ | ⟨.inl (.inr _), _⟩ | ⟨.inr _, _⟩ => rfl

end NatIso

/-- a label-preserving isomorphism of families: indices, and positions over them -/
structure LIso (A B : Fam L) where
  e : A.X ≃ B.X
  π : ∀ x, A.pos x ≃ B.pos (e x)
  lab_eq : ∀ x i, B.lab (e x) (π x i) = A.lab x i

theorem cast_natural {V W : L → Type} (f : ∀ l, V l → W l) {l l' : L} (h : l = l') (a : V l) :
    Equiv.cast (congrArg W h) (f l a) = f l' (Equiv.cast (congrArg V h) a) := by subst h; rfl

namespace LIso
variable {A B : Fam L}

/-- **A label-preserving isomorphism is a natural isomorphism** of the polynomial functors. -/
def toNat (φ : LIso A B) : NatIso A B where
  iso V := Equiv.sigmaCongr φ.e fun x =>
    Equiv.piCongr (φ.π x) fun i => Equiv.cast (congrArg V (φ.lab_eq x i).symm)
  nat {V W} f u := by
    obtain ⟨x, v⟩ := u
    refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
    obtain ⟨i, rfl⟩ := (φ.π x).surjective j
    show (φ.π x).piCongr (Z := fun b => W (B.lab (φ.e x) b))
        (fun i => Equiv.cast (congrArg W (φ.lab_eq x i).symm)) (fun i => f _ (v i)) (φ.π x i) =
      f _ ((φ.π x).piCongr (Z := fun b => V (B.lab (φ.e x) b))
        (fun i => Equiv.cast (congrArg V (φ.lab_eq x i).symm)) v (φ.π x i))
    rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]
    exact cast_natural f (φ.lab_eq x i).symm (v i)

/-- the weight of corresponding indices agrees -/
theorem wt_eq [DecidableEq L] (φ : LIso A B) (x : A.X) {_ : Fintype (A.pos x)}
    {_ : Fintype (B.pos (φ.e x))} : wt (B.lab (φ.e x)) = wt (A.lab x) :=
  wt_equiv (φ.π x) (φ.lab_eq x)

end LIso

end Hopfkin.Dissect

namespace Hopfkin.Dissect.LIso
variable {L : Type}

/-- `A·B + A·C ≅ A·(B + C)` -/
def distrib (A B C : Fam L) : LIso ((A.prod B).sum (A.prod C)) (A.prod (B.sum C)) where
  e := { toFun | .inl (a, b) => (a, .inl b) | .inr (a, c) => (a, .inr c)
         invFun | (a, .inl b) => .inl (a, b) | (a, .inr c) => .inr (a, c)
         left_inv | .inl _ => rfl | .inr _ => rfl
         right_inv | (_, .inl _) => rfl | (_, .inr _) => rfl }
  π | .inl (_, _) => Equiv.refl _ | .inr (_, _) => Equiv.refl _
  lab_eq | .inl (_, _), .inl _ => rfl | .inl (_, _), .inr _ => rfl
         | .inr (_, _), .inl _ => rfl | .inr (_, _), .inr _ => rfl

end Hopfkin.Dissect.LIso

namespace Hopfkin.Dissect
variable {L L' : Type}

/-- relabel a family along `g` -/
abbrev Fam.relabel (g : L → L') (A : Fam L) : Fam L' := ⟨A.X, A.pos, fun x i => g (A.lab x i)⟩

def LIso.trans {A B C : Fam L} (φ : LIso A B) (ψ : LIso B C) : LIso A C where
  e := φ.e.trans ψ.e
  π x := (φ.π x).trans (ψ.π (φ.e x))
  lab_eq x i := (ψ.lab_eq _ _).trans (φ.lab_eq x i)

/-! ### One-variable specialisation: a point at the label `a`, `X` everywhere else -/

/-- `Vx a X ℓ = (ℓ ≠ a → X)`: canonically `X` for `ℓ ≠ a`, a single point at `ℓ = a` -/
abbrev Vx (a : L) (X : Type) (l : L) : Type := l ≠ a → X

def Vmap (a : L) {X Y : Type} (f : X → Y) : ∀ l, Vx a X l → Vx a Y l := fun _ v h => f (v h)

/-- If exactly one position of each index carries the label `a`, then filling `X` everywhere
else is a map from the other positions: `A(X, a ↦ pt) ≃ Σ x, (pos x ∖ {foc x} → X)`. -/
def focusIso (A : Fam L) (a : L) (foc : ∀ x, A.pos x) (h : ∀ x i, A.lab x i = a ↔ i = foc x)
    (X : Type) : A.Ext (Vx a X) ≃ Σ x : A.X, ({i // i ≠ foc x} → X) where
  toFun u := ⟨u.1, fun i => u.2 i.1 fun e => i.2 ((h _ _).1 e)⟩
  invFun w := ⟨w.1, fun i hl => w.2 ⟨i, fun e => hl ((h _ _).2 e)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem focusIso_natural (A : Fam L) (a : L) (foc : ∀ x, A.pos x)
    (h : ∀ x i, A.lab x i = a ↔ i = foc x) {X Y : Type} (f : X → Y) (u : A.Ext (Vx a X)) :
    focusIso A a foc h Y (A.map (Vmap a f) u) =
      ⟨(focusIso A a foc h X u).1, f ∘ (focusIso A a foc h X u).2⟩ := rfl

end Hopfkin.Dissect
