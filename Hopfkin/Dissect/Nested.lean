-- P17, Δ4: heterogeneous composition and the nested-state theorem. `compCell` / `compConfig`
-- (`Comp.lean`) already take a block order `lq e` per outer position `e` (a lexicographic sum);
-- the homogeneous case is the constant family. Nested states: for `rule r (p ∥ q)` with blocks
-- `(p, q, point)` over the outer order `rule 0 (I ∥ I)`, a cell is an outer cell whose positions
-- hold the children's cells — the state type of `pcata`.
import Hopfkin.Dissect.Comp
import Hopfkin.Dissect.Tests

namespace Hopfkin.Dissect

open SP

/-- **homogeneous composition** (corollary): every outer position carries the same block `lq` -/
def compCellHom {α γ : Type} [DecidableEq α] [Fintype γ] [Nonempty γ] (lp : α → α → Bool)
    (lq : γ → γ → Bool) :
    Cell (lexR (β := fun _ => γ) lp fun _ => lq) ≃ {f : α → Cell lq // IsCell lp fun i => cls (f i).1} :=
  compCell fun _ => inferInstance

def compConfigHom {α γ : Type} [DecidableEq α] [Fintype γ] [Nonempty γ] (lp : α → α → Bool)
    (lq : γ → γ → Bool) :
    Config (lexR (β := fun _ => γ) lp fun _ => lq) ≃
      {f : α → Config lq // IsCell lp fun i => cls (statB (f i).1)} :=
  compConfig fun _ => inferInstance

/-- cells transport along order isomorphisms, label by label -/
def cellCongr {α α' : Type} {lt : α → α → Bool} {lt' : α' → α' → Bool} (e : α ≃ α')
    (he : ∀ a b, lt' (e a) (e b) = lt a b) : Cell lt ≃ Cell lt' where
  toFun c := ⟨c.1 ∘ e.symm, fun x y h hy => c.2 _ _ (by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]; exact h) hy⟩
  invFun c := ⟨c.1 ∘ e, fun x y h hy => c.2 _ _ (by rw [he]; exact h) hy⟩
  left_inv c := Subtype.ext (funext fun x => by simp)
  right_inv c := Subtype.ext (funext fun x => by simp)

theorem cellCongr_lab {α α' : Type} {lt : α → α → Bool} {lt' : α' → α' → Bool} (e : α ≃ α')
    (he : ∀ a b, lt' (e a) (e b) = lt a b) (c : Cell lt) (a : α) :
    (cellCongr e he c).1 (e a) = c.1 a := by simp [cellCongr]

/-! ### Nested states of `rule r (p ∥ q)` -/

/-- outer positions: two leaves below a root -/
abbrev Outer : Type := Pos (rule 0 (par I I)) ((), ())
abbrev outerOrd : Outer → Outer → Bool := ord (rule 0 (par I I)) ((), ())

variable (p q : SP) (a : Shape p) (b : Shape q)

/-- the blocks `(p, q, point)` -/
def blkT : Outer → Type
  | .inl (.inl _) => Pos p a
  | .inl (.inr _) => Pos q b
  | .inr _ => Unit

def blkOrd : ∀ o, blkT p q a b o → blkT p q a b o → Bool
  | .inl (.inl _) => ord p a
  | .inl (.inr _) => ord q b
  | .inr _ => fun _ _ => false

instance blkT_fintype : ∀ o, Fintype (blkT p q a b o)
  | .inl (.inl _) => instFintypePos p a
  | .inl (.inr _) => instFintypePos q b
  | .inr _ => inferInstanceAs (Fintype Unit)

/-- positions of the composite are the positions of `rule r (p ∥ q)` -/
def blkEquiv (r : Nat) : (Σ o, blkT p q a b o) ≃ Pos (rule r (par p q)) (a, b) where
  toFun
    | ⟨.inl (.inl _), x⟩ => .inl (.inl x)
    | ⟨.inl (.inr _), y⟩ => .inl (.inr y)
    | ⟨.inr _, _⟩ => .inr ()
  invFun
    | .inl (.inl x) => ⟨.inl (.inl ()), x⟩
    | .inl (.inr y) => ⟨.inl (.inr ()), y⟩
    | .inr _ => ⟨.inr (), ()⟩
  left_inv
    | ⟨.inl (.inl ()), _⟩ => rfl
    | ⟨.inl (.inr ()), _⟩ => rfl
    | ⟨.inr (), ()⟩ => rfl
  right_inv
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr () => rfl

theorem blkEquiv_ord (r : Nat) (u v : Σ o, blkT p q a b o) :
    ord (rule r (par p q)) (a, b) (blkEquiv p q a b r u) (blkEquiv p q a b r v) =
      lexR outerOrd (blkOrd p q a b) u v := by
  rcases u with ⟨(⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩, x⟩ <;> rcases v with ⟨(⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩, y⟩ <;>
    simp [lexR, ord, seqR, parR, blkEquiv, blkOrd] <;> intro h <;> cases h

/-- **Nested-state theorem.** A cell of `rule r (p ∥ q)` (shape `(a, b)`) is an outer cell of
`rule 0 (I ∥ I)` whose positions hold a cell of `p`, a cell of `q` and a point, the outer labels
being the children's classes (blocks nonempty). Labels are carried position by position. -/
def nested (r : Nat) (hne : ∀ o, Nonempty (blkT p q a b o)) :
    Cell (ord (rule r (par p q)) (a, b)) ≃
      {f : ∀ o, Cell (blkOrd p q a b o) // IsCell outerOrd fun o => cls (f o).1} :=
  (cellCongr (blkEquiv p q a b r) (blkEquiv_ord p q a b r)).symm.trans (compCell hne)

theorem nested_lab (r : Nat) (hne : ∀ o, Nonempty (blkT p q a b o))
    (c : Cell (ord (rule r (par p q)) (a, b))) (o : Outer) (x : blkT p q a b o) :
    ((nested p q a b r hne c).1 o).1 x = c.1 (blkEquiv p q a b r ⟨o, x⟩) := rfl

/-! ### The trees `T_{d+1} = r(T_d ∥ T_d)`: the state type of `pcata` -/

theorem posT_nonempty : ∀ (d : Nat) (s : Shape (T d)), Nonempty (Pos (T d) s)
  | 0, _ => ⟨()⟩
  | _ + 1, _ => ⟨.inr ()⟩

/-- `Cell(T_{d+1})`: a pair of child shapes, and an outer cell of `r(I ∥ I)` holding the two
children's cells and the root's label -/
def nestedT (d : Nat) :
    CellT (T (d + 1)) ≃ Σ s : Shape (T d) × Shape (T d),
      {f : ∀ o, Cell (blkOrd (T d) (T d) s.1 s.2 o) // IsCell outerOrd fun o => cls (f o).1} :=
  Equiv.sigmaCongrRight fun s => nested (T d) (T d) s.1 s.2 0 fun
    | .inl (.inl _) => posT_nonempty d s.1
    | .inl (.inr _) => posT_nonempty d s.2
    | .inr _ => ⟨()⟩

/-- `A(T₁) = A(T₀)² + 2 = 11`: root pending over any two leaf cells, or root started over two
done leaves -/
theorem cells_T1 : Fintype.card (CellT (T 1)) = 11 := by decide

end Hopfkin.Dissect
