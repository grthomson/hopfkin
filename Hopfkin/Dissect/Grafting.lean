import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.Functor

/-! Adjoining a greatest position. Both decompositions preserve the colour of
every surviving position, so they are natural for arbitrary payload maps. -/
namespace Hopfkin.Dissect.Graft

variable {α : Type} (p : α → α → Bool)

abbrev root := seqR p (fun _ _ : Unit => false)

abbrev states : Fam Prog := ⟨Cell p, fun _ => α, fun c => c.1⟩

/-- Choose an active position and remove just its payload. -/
abbrev Focus := {q : Cell p × α // q.1.1 q.2 = .active}

abbrev frames : Fam Prog :=
  ⟨Focus p, fun q => {j : α // j ≠ q.1.2}, fun q j => q.1.1.1 j.1⟩

abbrev input := Fam.const Unit (fun _ => Unit) Prog.pending
abbrev results (α : Type) := Fam.const Unit (fun _ => α) Prog.done
abbrev started : Fam Prog :=
  ⟨Bool, fun _ => Unit, fun b _ => if b then .done else .active⟩

abbrev branches := (input.prod (states p)).sum ((results α).prod started)
abbrev locations := (input.prod (frames p)).sum (results α)

variable {p}

private def below (c : Cell (root p)) : Cell p :=
  ⟨fun i => c.1 (.inl i), fun i j => c.2 (.inl i) (.inl j)⟩

private def waitAt (c : Cell p) : Cell (root p) :=
  ⟨Sum.elim c.1 (fun _ => .pending), by
    rintro (i | i) (j | j) h s
    · exact c.2 i j h s
    · exact (s rfl).elim
    · cases h
    · cases h⟩

private def atRoot (p : α → α → Bool) (u : Prog) : Cell (root p) :=
  ⟨Sum.elim (fun _ => .done) (fun _ => u), by
    rintro (i | i) (j | j) h _ <;> first | rfl | cases h⟩

private theorem pending {c : Cell (root p)} (h : c.1 (.inr ()) = .pending) :
    waitAt (below c) = c := by
  apply Subtype.ext
  funext i
  cases i with
  | inl => rfl
  | inr => exact h.symm

private theorem begun {c : Cell (root p)} {u : Prog} (h : c.1 (.inr ()) = u)
    (hu : u ≠ .pending) : atRoot p u = c := by
  apply Subtype.ext
  funext i
  cases i with
  | inl j => exact (c.2 (.inl j) (.inr ()) rfl (h ▸ hu : c.1 (.inr ()) ≠ .pending)).symm
  | inr => exact h.symm

variable (p)

private def split : (branches p).X ≃ Cell (root p) where
  toFun
    | .inl (_, c) => waitAt c
    | .inr (_, b) => atRoot p (if b then .done else .active)
  invFun c := match c.1 (.inr ()) with
    | .pending => .inl ((), below c)
    | .active => .inr ((), false)
    | .done => .inr ((), true)
  left_inv
    | .inl (_, _) => rfl
    | .inr (_, false) => rfl
    | .inr (_, true) => rfl
  right_inv c := by
    dsimp only
    cases h : c.1 (.inr ()) with
    | pending => exact pending h
    | active => exact begun h (by decide)
    | done => exact begun h (by decide)

private def stateIso : LIso (branches p) (states (root p)) where
  e := split p
  π
    | .inl _ => Equiv.sumComm Unit α
    | .inr _ => Equiv.refl _
  lab_eq
    | .inl _, .inl _ => rfl
    | .inl _, .inr _ => rfl
    | .inr _, .inl _ => rfl
    | .inr _, .inr _ => rfl

/-- A × F_P + B^P × (Z + B), by the status of the new root. -/
def graftStates : NatIso (states (root p)) (branches p) := (stateIso p).toNat.symm

private def locate : (locations p).X ≃ Focus (root p) where
  toFun
    | .inl (_, q) => ⟨(waitAt q.1.1, .inl q.1.2), q.2⟩
    | .inr _ => ⟨(atRoot p .active, .inr ()), rfl⟩
  invFun
    | ⟨(c, .inl i), h⟩ => .inl ((), ⟨(below c, i), h⟩)
    | ⟨(_, .inr _), _⟩ => .inr ()
  left_inv
    | .inl (_, _) => rfl
    | .inr _ => rfl
  right_inv
    | ⟨(c, .inl i), hi⟩ => by
      have h : c.1 (.inr ()) = .pending := by
        by_contra hn
        have hd := c.2 (.inl i) (.inr ()) rfl hn
        exact absurd (hd.symm.trans hi) (by decide)
      exact Subtype.ext (Prod.ext (pending h) rfl)
    | ⟨(c, .inr ()), h⟩ => Subtype.ext (Prod.ext (begun (c := c) (u := .active) h (by decide)) rfl)

private def offChild (i : α) :
    Unit ⊕ {j : α // j ≠ i} ≃ {j : α ⊕ Unit // j ≠ .inl i} where
  toFun
    | .inl _ => ⟨.inr (), by simp⟩
    | .inr j => ⟨.inl j.1, fun h => j.2 (Sum.inl.inj h)⟩
  invFun
    | ⟨.inl j, h⟩ => .inr ⟨j, fun e => h (congrArg Sum.inl e)⟩
    | ⟨.inr _, _⟩ => .inl ()
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl

private def offRoot (α : Type) : α ≃ {j : α ⊕ Unit // j ≠ .inr ()} where
  toFun j := ⟨.inl j, by simp⟩
  invFun | ⟨.inl j, _⟩ => j | ⟨.inr (), h⟩ => (h rfl).elim
  left_inv _ := rfl
  right_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr (), h⟩ => (h rfl).elim

private def frameIso : LIso (locations p) (frames (root p)) where
  e := locate p
  π
    | .inl (_, q) => offChild q.1.2
    | .inr _ => offRoot α
  lab_eq
    | .inl _, .inl _ => rfl
    | .inl _, .inr _ => rfl
    | .inr _, _ => rfl

/-- A × ∂_Z F_P + B^P. Siblings of the focus may still be active. -/
def graftFrames : NatIso (frames (root p)) (locations p) := (frameIso p).toNat.symm

end Hopfkin.Dissect.Graft
