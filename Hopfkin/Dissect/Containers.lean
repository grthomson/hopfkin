-- P17, Δ8 item 5: ordered finitary containers.
-- (a) An ordered finitary container has shapes and, for each shape, a finite set of positions
--     with an order. SP descriptions denote them (`ofSP_*`, all `rfl`): `+` is the sum; `;` and
--     `∥` are the product of shapes with the ordinal sum / disjoint union of positions; a rule node
--     puts a root above its premises (so iterated rule nodes give trees with the tree order).
--     Composition `∘` (`comp`) takes the lexicographic order; at the level of SP terms it is
--     substitution, `Replace.sub`, whose positions are the lexicographic sum by `posSub_ord`. The
--     Lean SP syntax has no recursion operator, so recursive descriptions are not denoted here.
-- (b) `configSub`, `cellSub`: Config and Cell are the sub-containers of F(D+P) and F(D+A+P) whose
--     status part is a homomorphism to Σ₂ / Σ (item 4(a)); the shape of the sub-container is a
--     shape plus a configuration / cell.
-- (c) `configMap`: Config is functorial for container morphisms whose position maps are weakly
--     order-preserving (`x < y ⇒ pos x ≤ pos y`). `cellMap`: Cell needs in addition that no two
--     comparable positions go to the same position; `cell_needs_strict` shows this is needed.
-- (d) Report only (no Lean): Abbott–Altenkirch–Ghani–McBride's derivative is the same
--     construction without the order condition; Traversable is the linear-order case (Bird et al.
--     2013); directed containers (Ahman–Chapman–Uustalu) have a rooted position preorder, so they
--     cannot express `∥`. Out of scope: infinite positions, indexed containers, groupoids.
import Hopfkin.Dissect.Classifier
import Hopfkin.Dissect.SP

namespace Hopfkin.Dissect

/-- an ordered finitary container -/
structure OCont where
  Sh : Type
  P : Sh → Type
  lt : ∀ s, P s → P s → Bool
  fin : ∀ s, Finite (P s)

namespace OCont

/-- the extension `F X = Σ s, (P s → X)` -/
def Ext (C : OCont) (X : Type) : Type := Σ s : C.Sh, (C.P s → X)

def zero : OCont := ⟨Unit, fun _ => Empty, fun _ _ _ => false, fun _ => inferInstance⟩
def point : OCont := ⟨Unit, fun _ => Unit, fun _ _ _ => false, fun _ => inferInstance⟩

def sum (C E : OCont) : OCont where
  Sh := C.Sh ⊕ E.Sh
  P := Sum.elim C.P E.P
  lt | .inl a => C.lt a | .inr b => E.lt b
  fin | .inl a => C.fin a | .inr b => E.fin b

def seq (C E : OCont) : OCont where
  Sh := C.Sh × E.Sh
  P s := C.P s.1 ⊕ E.P s.2
  lt s := seqR (C.lt s.1) (E.lt s.2)
  fin s := by haveI := @Fintype.ofFinite _ (C.fin s.1); haveI := @Fintype.ofFinite _ (E.fin s.2); infer_instance

def par (C E : OCont) : OCont where
  Sh := C.Sh × E.Sh
  P s := C.P s.1 ⊕ E.P s.2
  lt s := parR (C.lt s.1) (E.lt s.2)
  fin s := by haveI := @Fintype.ofFinite _ (C.fin s.1); haveI := @Fintype.ofFinite _ (E.fin s.2); infer_instance

/-- a rule node: a root above the premises -/
def rule (C : OCont) : OCont where
  Sh := C.Sh
  P s := C.P s ⊕ Unit
  lt s := seqR (C.lt s) fun _ _ => false
  fin s := by haveI := @Fintype.ofFinite _ (C.fin s); infer_instance

/-- composition: a shape of `C` with an `E`-shape at each position; the lexicographic order -/
noncomputable def comp (C E : OCont) : OCont where
  Sh := Σ s : C.Sh, (C.P s → E.Sh)
  P x := Σ i : C.P x.1, E.P (x.2 i)
  lt x := haveI := Classical.decEq (C.P x.1); lexR (C.lt x.1) fun i => E.lt (x.2 i)
  fin x := by
    haveI := @Fintype.ofFinite _ (C.fin x.1); haveI := fun i => @Fintype.ofFinite _ (E.fin (x.2 i)); infer_instance

/-! ### (a) SP descriptions denote ordered containers -/

def ofSP (t : SP) : OCont := ⟨Shape t, Pos t, ord t, fun _ => inferInstance⟩

theorem ofSP_K : ofSP .K = zero := rfl
theorem ofSP_I : ofSP .I = point := rfl
/-- `+`: the two pattern matches are not definitionally equal as functions of the shape, so the sum
case is stated shapewise -/
theorem ofSP_sum_sh (p q : SP) : (ofSP (.sum p q)).Sh = (sum (ofSP p) (ofSP q)).Sh := rfl
theorem ofSP_sum_inl (p q : SP) (a : Shape p) :
    (ofSP (.sum p q)).lt (.inl a) = (sum (ofSP p) (ofSP q)).lt (.inl a) := rfl
theorem ofSP_sum_inr (p q : SP) (b : Shape q) :
    (ofSP (.sum p q)).lt (.inr b) = (sum (ofSP p) (ofSP q)).lt (.inr b) := rfl
theorem ofSP_seq (p q : SP) : ofSP (.seq p q) = seq (ofSP p) (ofSP q) := rfl
theorem ofSP_par (p q : SP) : ofSP (.par p q) = par (ofSP p) (ofSP q) := rfl
theorem ofSP_rule (r : Nat) (p : SP) : ofSP (.rule r p) = rule (ofSP p) := rfl

/-! ### (b) Config and Cell as sub-containers -/

/-- **Config ⊆ F(D+P)**: an element of `F(D+P)` whose status part is a homomorphism to Σ₂ is a
shape with a configuration, and a `D` at each done position and a `P` at each pending one -/
def configSub (C : OCont) (D P : Type) :
    {e : C.Ext (Σ b : Bool, Pay2 D P b) // IsHom (C.lt e.1) (fun u v => ok2 u.1 v.1) e.2} ≃
      Σ x : (Σ s, Config (C.lt s)), ∀ i, Pay2 D P (x.2.1 i) where
  toFun e := ⟨⟨e.1.1, ⟨fun i => (e.1.2 i).1, (downClosed_iff_hom _ _).2 e.2⟩⟩, fun i => (e.1.2 i).2⟩
  invFun y := ⟨⟨y.1.1, fun i => ⟨y.1.2.1 i, y.2 i⟩⟩, (downClosed_iff_hom _ _).1 y.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Cell ⊆ F(D+A+P)** -/
def cellSub (C : OCont) (D A P : Type) :
    {e : C.Ext (Sig D A P) // IsHom (C.lt e.1) (fun u v => ok3 u.1 v.1) e.2} ≃
      Σ x : (Σ s, Cell (C.lt s)), ∀ i, Pay D A P (x.2.1 i) where
  toFun e := ⟨⟨e.1.1, ⟨fun i => (e.1.2 i).1, (isCell_iff_hom _ _).2 e.2⟩⟩, fun i => (e.1.2 i).2⟩
  invFun y := ⟨⟨y.1.1, fun i => ⟨y.1.2.1 i, y.2 i⟩⟩, (isCell_iff_hom _ _).1 y.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### (c) Functoriality -/

/-- a container morphism (shapes forward, positions back) whose position maps are weakly
order-preserving -/
structure Mor (C E : OCont) where
  sh : C.Sh → E.Sh
  pos : ∀ s, E.P (sh s) → C.P s
  mono : ∀ s x y, E.lt (sh s) x y = true → C.lt s (pos s x) (pos s y) = true ∨ pos s x = pos s y

def Mor.id (C : OCont) : Mor C C := ⟨fun s => s, fun _ i => i, fun _ _ _ h => .inl h⟩

def Mor.comp {C E F : OCont} (m : Mor C E) (n : Mor E F) : Mor C F where
  sh s := n.sh (m.sh s)
  pos s i := m.pos s (n.pos (m.sh s) i)
  mono s x y h := by
    rcases n.mono _ x y h with h' | h'
    · exact m.mono s _ _ h'
    · exact .inr (by rw [h'])

/-- the action on extensions -/
def Mor.ext {C E : OCont} (m : Mor C E) {X : Type} (e : C.Ext X) : E.Ext X :=
  ⟨m.sh e.1, fun i => e.2 (m.pos e.1 i)⟩

variable {C E F : OCont}

/-- **Config is functorial** -/
def configMap (m : Mor C E) (x : Σ s, Config (C.lt s)) : Σ s, Config (E.lt s) :=
  ⟨m.sh x.1, ⟨fun i => x.2.1 (m.pos x.1 i), fun i j hij hj => by
    rcases m.mono x.1 i j hij with h | h
    · exact x.2.2 _ _ h hj
    · show x.2.1 _ = true; rw [h]; exact hj⟩⟩

theorem configMap_id : configMap (Mor.id C) = fun x => x := rfl
theorem configMap_comp (m : Mor C E) (n : Mor E F) :
    configMap (m.comp n) = fun x => configMap n (configMap m x) := rfl
/-- the restriction of the action on `F(Bool)` -/
theorem configMap_ext (m : Mor C E) (x : Σ s, Config (C.lt s)) :
    (⟨(configMap m x).1, (configMap m x).2.1⟩ : E.Ext Bool) = m.ext ⟨x.1, x.2.1⟩ := rfl

/-- **Cell** is functorial for morphisms that send no two comparable positions to one position -/
def cellMap (m : Mor C E) (hm : ∀ s x y, E.lt (m.sh s) x y = true → m.pos s x ≠ m.pos s y)
    (x : Σ s, Cell (C.lt s)) : Σ s, Cell (E.lt s) :=
  ⟨m.sh x.1, ⟨fun i => x.2.1 (m.pos x.1 i), fun i j hij hj => by
    rcases m.mono x.1 i j hij with h | h
    · exact x.2.2 _ _ h hj
    · exact absurd h (hm _ _ _ hij)⟩⟩

/-- collapsing the two positions of `I;I` onto the one position of `I` -/
def collapse : Mor (ofSP .I) (ofSP (.seq .I .I)) := ⟨fun _ => ((), ()), fun _ _ => (), fun _ _ _ _ => .inr rfl⟩

/-- the side condition is needed: the active cell of `I` pulls back to `(a, a)` on `a < b` -/
theorem cell_needs_strict :
    ∃ c : Cell ((ofSP .I).lt ()),
      ¬ IsCell ((ofSP (.seq .I .I)).lt (collapse.sh ())) fun i => c.1 (collapse.pos () i) :=
  ⟨⟨fun _ => .active, fun _ _ h => by cases h⟩, fun h => by
    have := h (.inl ()) (.inr ()) rfl (by decide); cases this⟩

end OCont

end Hopfkin.Dissect
