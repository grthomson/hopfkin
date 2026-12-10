-- P17, A2e: the laws of cells. Sum: additive. `par`: multiplicative (the HDA tensor).
-- `seq`: `(A_p − P(d))·Q(p) + P(d)·A_q`. Each is an equivalence preserving labels, hence a natural
-- isomorphism over SP (`LIso`), and commutes with the face maps (`face_transport`).
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.Natural

namespace Hopfkin.Dissect

variable {α β : Type} (lp : α → α → Bool) (lq : β → β → Bool)

/-! ### Generic laws on positions `α ⊕ β` -/

/-- **par:** `A(p ∥ q) = A_p · A_q` -/
def cellPar : Cell (parR lp lq) ≃ Cell lp × Cell lq where
  toFun c := (⟨c.1 ∘ .inl, fun x y h hy => c.2 (.inl x) (.inl y) h hy⟩,
    ⟨c.1 ∘ .inr, fun x y h hy => c.2 (.inr x) (.inr y) h hy⟩)
  invFun a := ⟨Sum.elim a.1.1 a.2.1, fun
    | .inl x, .inl y, h, hy => a.1.2 x y h hy
    | .inr x, .inr y, h, hy => a.2.2 x y h hy
    | .inl _, .inr _, h, _ => by simp [parR] at h
    | .inr _, .inl _, h, _ => by simp [parR] at h⟩
  left_inv c := Subtype.ext (Sum.elim_comp_inl_inr c.1)
  right_inv _ := rfl

/-- left part not all done -/
def CellND : Type := {c : Cell lp // ∃ x, c.1 x ≠ .done}

/-- **seq:** `A(p ; q) = (A_p − P(d)) · Q(p) + P(d) · A_q`: either the left is not all done (so the
right is all pending), or the left is all done and the right is any cell -/
def cellSeq [Fintype α] : Cell (seqR lp lq) ≃ CellND lp ⊕ Cell lq where
  toFun c := if h : ∃ x, c.1 (.inl x) ≠ .done then
      .inl ⟨⟨c.1 ∘ .inl, fun x y hxy hy => c.2 (.inl x) (.inl y) hxy hy⟩, h⟩
    else .inr ⟨c.1 ∘ .inr, fun x y hxy hy => c.2 (.inr x) (.inr y) hxy hy⟩
  invFun
    | .inl a => ⟨Sum.elim a.1.1 fun _ => .pending, fun
        | .inl x, .inl y, h, hy => a.1.2 x y h hy
        | .inr _, .inr _, _, hy => absurd rfl hy
        | .inl _, .inr _, _, hy => absurd rfl hy
        | .inr _, .inl _, h, _ => by simp [seqR] at h⟩
    | .inr b => ⟨Sum.elim (fun _ => .done) b.1, fun
        | .inl _, _, _, _ => rfl
        | .inr x, .inr y, h, hy => b.2 x y h hy
        | .inr _, .inl _, h, _ => by simp [seqR] at h⟩
  left_inv c := by
    by_cases h : ∃ x, c.1 (.inl x) ≠ .done
    · simp only [h, dif_pos]
      obtain ⟨x, hx⟩ := h
      refine Subtype.ext (funext fun | .inl _ => rfl | .inr y => ?_)
      show Prog.pending = c.1 (.inr y)
      by_contra hy
      exact hx (c.2 (.inl x) (.inr y) rfl (Ne.symm hy))
    · simp only [h, dif_neg, not_false_eq_true]
      push_neg at h
      exact Subtype.ext (funext fun | .inl x => (h x).symm | .inr _ => rfl)
  right_inv
    | .inl a => by
      have : ∃ x, Sum.elim a.1.1 (fun _ : β => Prog.pending) (.inl x) ≠ .done := a.2
      simp only [this, dif_pos]; rfl
    | .inr b => by
      have : ¬ ∃ x : α, Sum.elim (fun _ => Prog.done) b.1 (.inl x) ≠ .done := by simp
      simp only [this, dif_neg, not_false_eq_true]; rfl

/-! ### Labels of the right-hand sides, and compatibility with faces -/

def labPar (a : Cell lp × Cell lq) : α ⊕ β → Prog := Sum.elim a.1.1 a.2.1

def labSeq : CellND lp ⊕ Cell lq → α ⊕ β → Prog
  | .inl a => Sum.elim a.1.1 fun _ => .pending
  | .inr b => Sum.elim (fun _ => .done) b.1

theorem cellPar_lab (c : Cell (parR lp lq)) : labPar lp lq (cellPar lp lq c) = c.1 :=
  Sum.elim_comp_inl_inr c.1

theorem cellSeq_lab [Fintype α] (c : Cell (seqR lp lq)) : labSeq lp lq (cellSeq lp lq c) = c.1 := by
  conv_rhs => rw [← (cellSeq lp lq).symm_apply_apply c]
  cases cellSeq lp lq c <;> rfl

/-- **par commutes with faces:** a face at position `i` of the composite is the face at `i` of
the labels of the two components -/
theorem cellPar_face [DecidableEq α] [DecidableEq β] {c c' : Cell (parR lp lq)} {i : α ⊕ β}
    {l : Prog} (h : c'.1 = Function.update c.1 i l) :
    labPar lp lq (cellPar lp lq c') = Function.update (labPar lp lq (cellPar lp lq c)) i l :=
  face_transport _ _ _ (cellPar_lab lp lq) h

theorem cellSeq_face [Fintype α] [DecidableEq α] [DecidableEq β] {c c' : Cell (seqR lp lq)}
    {i : α ⊕ β} {l : Prog} (h : c'.1 = Function.update c.1 i l) :
    labSeq lp lq (cellSeq lp lq c') = Function.update (labSeq lp lq (cellSeq lp lq c)) i l :=
  face_transport _ _ _ (cellSeq_lab lp lq) h

/-- the labels determine the right-hand side, so the face is transported uniquely -/
theorem labPar_injective : Function.Injective (labPar lp lq) := fun _ _ h =>
  Prod.ext (Subtype.ext (funext fun x => congrFun h (.inl x)))
    (Subtype.ext (funext fun y => congrFun h (.inr y)))

theorem labSeq_injective [Fintype α] : Function.Injective (labSeq lp lq) := fun a b h => by
  have : (cellSeq lp lq).symm a = (cellSeq lp lq).symm b := Subtype.ext (by
    rcases a with a | a <;> rcases b with b | b <;> exact h)
  exact (cellSeq lp lq).symm.injective this

/-! ### Over SP: the laws as natural isomorphisms -/

/-- cells of a type -/
abbrev CellT (t : SP) : Type := Σ s : Shape t, Cell (ord t s)
abbrev CellNDT (t : SP) : Type := Σ s : Shape t, CellND (ord t s)

abbrev cellF (t : SP) : Fam Prog := ⟨CellT t, fun x => Pos t x.1, fun x => x.2.1⟩
abbrev cellNDF (t : SP) : Fam Prog := ⟨CellNDT t, fun x => Pos t x.1, fun x => x.2.1.1⟩

variable (p q : SP)

def cellParT : CellT (.par p q) ≃ CellT p × CellT q :=
  (Equiv.sigmaCongrRight fun s : Shape p × Shape q => cellPar (ord p s.1) (ord q s.2)).trans
    (sigmaProd (fun a : Shape p => Cell (ord p a)) fun b : Shape q => Cell (ord q b))

def cellSeqT : CellT (.seq p q) ≃ CellNDT p × Shape q ⊕ Shape p × CellT q :=
  (Equiv.sigmaCongrRight fun s : Shape p × Shape q => cellSeq (ord p s.1) (ord q s.2)).trans <|
    (Equiv.sigmaSumDistrib _ _).trans ((sigmaFst (B := Shape q) fun a : Shape p => CellND (ord p a)).sumCongr
      (sigmaSnd (A := Shape p) fun b : Shape q => Cell (ord q b)))

/-- **Sum, as a natural isomorphism** -/
def cellSumL : LIso ((cellF p).sum (cellF q)) (cellF (.sum p q)) where
  e := (sigmaSumBase fun s : Shape (.sum p q) => Cell (ord (.sum p q) s)).symm
  π | .inl ⟨_, _⟩ => Equiv.refl _ | .inr ⟨_, _⟩ => Equiv.refl _
  lab_eq | .inl ⟨_, _⟩, _ => rfl | .inr ⟨_, _⟩, _ => rfl

/-- **par, as a natural isomorphism** (multiplicative: the HDA tensor) -/
def cellParL : LIso ((cellF p).prod (cellF q)) (cellF (.par p q)) where
  e := (cellParT p q).symm
  π | (⟨_, _⟩, ⟨_, _⟩) => Equiv.refl _
  lab_eq | (⟨_, _⟩, ⟨_, _⟩), .inl _ => rfl | (⟨_, _⟩, ⟨_, _⟩), .inr _ => rfl

/-- **seq, as a natural isomorphism:** `(A_p − P(d))·Q(p) + P(d)·A_q` -/
def cellSeqL : LIso (((cellNDF p).prod (allF q .pending)).sum ((allF p .done).prod (cellF q)))
    (cellF (.seq p q)) where
  e := (cellSeqT p q).symm
  π | .inl (⟨_, _⟩, _) => Equiv.refl _ | .inr (_, ⟨_, _⟩) => Equiv.refl _
  lab_eq
    | .inl (⟨_, _⟩, _), .inl _ => rfl | .inl (⟨_, _⟩, _), .inr _ => rfl
    | .inr (_, ⟨_, _⟩), .inl _ => rfl | .inr (_, ⟨_, _⟩), .inr _ => rfl

end Hopfkin.Dissect
