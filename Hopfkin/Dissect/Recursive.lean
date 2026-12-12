-- P17, Δ15 items 1–2: recursion in the standard framing.
-- * An ordered bifunctor `F(A, R) = Σ s, (El s → A) × (Rec s → R)` has element positions and
--   recursive positions; the recursive positions of each shape carry a dependency order (`lt`).
--   `bimap` is its action on maps.
-- * `Mu F A` is the least fixpoint μ(F(A, –)): a W-type, with `inn : F(A, μ) → μ`. `cata φ` is the
--   unique algebra morphism from `inn` to `φ : F(A, B) → B` (`cata_inn`, `cata_unique`).
-- * A catamorphism run on `v` has one event per node: the algebra application there (`Ev v`). Its
--   dependency order `dep v` is B₊ of the composition of the shape order with the children's
--   orders: children combined as the shape says, then the application above them. Its cells
--   decompose by the composition theorem (`isCell_dep_mk`, from `isCell_lex_iff`; the paper's
--   `thm:comp`). No block is empty, since every subtree contains its root's event, so no
--   empty-block lemma is needed.
-- `lt` carries no order laws here; results that need a strict order assume `IsStrict`.
import Hopfkin.Dissect.Comp

namespace Hopfkin.Dissect

/-- an ordered bifunctor: shapes, element positions, and ordered recursive positions -/
structure OBif where
  Sh : Type
  El : Sh → Type
  Rec : Sh → Type
  lt : ∀ s, Rec s → Rec s → Bool
  [fin : ∀ s, Fintype (Rec s)]
  [dec : ∀ s, DecidableEq (Rec s)]

attribute [instance] OBif.fin OBif.dec

namespace OBif

variable (F : OBif) {A A' A'' B R R' R'' : Type}

/-- the object part `F(A, R)` -/
def Obj (A R : Type) : Type := Σ s : F.Sh, (F.El s → A) × (F.Rec s → R)

variable {F}

/-- the action on maps -/
def bimap (f : A → A') (g : R → R') : F.Obj A R → F.Obj A' R'
  | ⟨s, e, c⟩ => ⟨s, f ∘ e, g ∘ c⟩

theorem bimap_id (x : F.Obj A R) : F.bimap id id x = x := by obtain ⟨s, e, c⟩ := x; rfl

theorem bimap_comp (f : A → A') (f' : A' → A'') (g : R → R') (g' : R' → R'') (x : F.Obj A R) :
    F.bimap f' g' (F.bimap f g x) = F.bimap (f' ∘ f) (g' ∘ g) x := by obtain ⟨s, e, c⟩ := x; rfl

variable (F) in
/-- the least fixpoint `μ(F(A, –))` -/
inductive Mu (A : Type) : Type
  | mk (s : F.Sh) (e : F.El s → A) (c : F.Rec s → Mu A)

/-- the initial algebra -/
def Mu.inn : F.Obj A (F.Mu A) → F.Mu A
  | ⟨s, e, c⟩ => .mk s e c

def Mu.out : F.Mu A → F.Obj A (F.Mu A)
  | .mk s e c => ⟨s, e, c⟩

theorem Mu.inn_out (v : F.Mu A) : Mu.inn v.out = v := by cases v; rfl
theorem Mu.out_inn (x : F.Obj A (F.Mu A)) : (Mu.inn x).out = x := by obtain ⟨s, e, c⟩ := x; rfl

/-- the catamorphism of an algebra `φ : F(A, B) → B` -/
def cata (φ : F.Obj A B → B) : F.Mu A → B
  | .mk s e c => φ ⟨s, e, fun i => cata φ (c i)⟩

/-- `cata φ` is an algebra morphism -/
theorem cata_inn (φ : F.Obj A B → B) (x : F.Obj A (F.Mu A)) :
    cata φ (Mu.inn x) = φ (F.bimap id (cata φ) x) := by
  obtain ⟨s, e, c⟩ := x; rfl

/-- **initiality**: `cata φ` is the only algebra morphism from `inn` to `φ` -/
theorem cata_unique (φ : F.Obj A B → B) (h : F.Mu A → B)
    (hh : ∀ x, h (Mu.inn x) = φ (F.bimap id h x)) : h = cata φ := by
  funext v
  induction v with
  | mk s e c ih =>
    have := hh ⟨s, e, c⟩
    simp only [Mu.inn, bimap] at this
    rw [this, cata]
    exact congrArg φ (by simp only [Function.comp_def, id_eq, ih])

/-- `fmap` in the element argument, as a catamorphism -/
def Mu.map (f : A → A') : F.Mu A → F.Mu A' := cata fun x => Mu.inn (F.bimap f id x)

/-! ### Item 2: the dependency order of a catamorphism run -/

/-- the events of a run on `v`: those of the children, and the application at the root -/
def Ev : F.Mu A → Type
  | .mk _ _ c => (Σ i, Ev (c i)) ⊕ Unit

instance instFintypeEv : (v : F.Mu A) → Fintype (Ev v)
  | .mk _ _ c => by
    haveI := fun i => instFintypeEv (c i)
    show Fintype ((Σ i, Ev (c i)) ⊕ Unit); infer_instance

instance instDecEqEv : (v : F.Mu A) → DecidableEq (Ev v)
  | .mk _ _ c => by
    haveI := fun i => instDecEqEv (c i)
    show DecidableEq ((Σ i, Ev (c i)) ⊕ Unit); infer_instance

/-- the root event -/
def Ev.root : (v : F.Mu A) → Ev v
  | .mk _ _ _ => .inr ()

instance (v : F.Mu A) : Nonempty (Ev v) := ⟨Ev.root v⟩

/-- the dependency order: B₊ of the composition of the shape order with the children's orders -/
def dep : (v : F.Mu A) → Ev v → Ev v → Bool
  | .mk s _ c => seqR (lexR (F.lt s) fun i => dep (c i)) fun _ _ => false

/-- cells of `P ; [o]`: a cell of `P` on the left, and a started root forces all of `P` done -/
theorem isCell_seqR_unit {α : Type} (lp : α → α → Bool) (l : α ⊕ Unit → Prog) :
    IsCell (seqR lp fun _ _ => false) l ↔
      IsCell lp (l ∘ .inl) ∧ (l (.inr ()) ≠ .pending → ∀ x, l (.inl x) = .done) := by
  constructor
  · intro h
    exact ⟨fun x y hxy hy => h (.inl x) (.inl y) hxy hy, fun hr x => h (.inl x) (.inr ()) rfl hr⟩
  · rintro ⟨h, hr⟩ (x | x) (y | y) hxy hy
    · exact h x y hxy hy
    · exact hr hy x
    · cases hxy
    · cases hxy

/-- **Item 2: the states of a run decompose by the composition law (Thm 5.15).** A labelling of
the events of `mk s e c` is a cell iff the children's labellings are cells, their block classes
form a cell of the shape order, and a started root has every child event done. -/
theorem isCell_dep_mk (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A)
    (l : Ev (Mu.mk s e c) → Prog) :
    IsCell (dep (.mk s e c)) l ↔
      (∀ i, IsCell (dep (c i)) fun x => l (.inl ⟨i, x⟩)) ∧
      IsCell (F.lt s) (fun i => cls fun x => l (.inl ⟨i, x⟩)) ∧
      (l (.inr ()) ≠ .pending → ∀ u, l (.inl u) = .done) := by
  show IsCell (seqR (lexR (F.lt s) fun i => dep (c i)) fun _ _ => false) l ↔ _
  rw [isCell_seqR_unit, isCell_lex_iff (fun i => ⟨Ev.root (c i)⟩)]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩

end OBif

end Hopfkin.Dissect
