-- P17, generic layer: progress states (`Config`) and dissections (`Diss`) of a finite set of
-- positions under a strict order, and the sequential / parallel composition rules as explicit
-- bijections. Positions of a composite are `α ⊕ β`.
import Hopfkin.Dissect.Status

namespace Hopfkin.Dissect

variable {α β : Type*}

/-- done sets are closed downward -/
def DownClosed (lt : α → α → Bool) (D : α → Bool) : Prop :=
  ∀ x y, lt x y = true → D y = true → D x = true

/-- `f` is an enabled pending position: not done, everything below it done -/
def Enabled (lt : α → α → Bool) (D : α → Bool) (f : α) : Prop :=
  D f = false ∧ ∀ x, lt x f = true → D x = true

/-- progress states σ: a down-closed done set, no focus -/
def Config (lt : α → α → Bool) : Type _ := {D : α → Bool // DownClosed lt D}

/-- dissections ∂: a progress state plus an enabled pending focus -/
def Diss (lt : α → α → Bool) : Type _ :=
  {p : (α → Bool) × α // DownClosed lt p.1 ∧ Enabled lt p.1 p.2}

/-- sequential: every left position before every right one -/
def seqR (lp : α → α → Bool) (lq : β → β → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl x, .inl y => lp x y
  | .inr x, .inr y => lq x y
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false

/-- parallel: no cross order -/
def parR (lp : α → α → Bool) (lq : β → β → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl x, .inl y => lp x y
  | .inr x, .inr y => lq x y
  | _, _ => false

/-- the progress of each position under a done set: `done` or `pending` -/
def statB (D : α → Bool) (x : α) : Prog := bif D x then .done else .pending

/-- progress of a configuration -/
def statC {lt : α → α → Bool} (c : Config lt) : α → Prog := statB c.1

/-- progress of a dissection: the focus is `active` -/
def statD [DecidableEq α] {lt : α → α → Bool} (d : Diss lt) (x : α) : Prog :=
  if x = d.1.2 then .active else statB d.1.1 x

theorem statB_sum (D : α ⊕ β → Bool) : statB D = Sum.elim (statB (D ∘ .inl)) (statB (D ∘ .inr)) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

/-- a dissection of `α ⊕ β` focused on the left: left as a dissection, right by its done set -/
theorem statD_inl [DecidableEq α] [DecidableEq β] (D : α ⊕ β → Bool) (f : α) (x : α ⊕ β) :
    (if x = .inl f then Prog.active else statB D x) =
      Sum.elim (fun i => if i = f then .active else statB (D ∘ .inl) i) (statB (D ∘ .inr)) x := by
  rcases x with i | j
  · by_cases h : i = f <;> simp [h, statB]
  · simp [statB]

theorem statD_inr [DecidableEq α] [DecidableEq β] (D : α ⊕ β → Bool) (f : β) (x : α ⊕ β) :
    (if x = .inr f then Prog.active else statB D x) =
      Sum.elim (statB (D ∘ .inl)) (fun j => if j = f then .active else statB (D ∘ .inr) j) x := by
  rcases x with i | j
  · simp [statB]
  · by_cases h : j = f <;> simp [h, statB]

variable (lp : α → α → Bool) (lq : β → β → Bool)

/-! ### Parallel -/

/-- **σ(p ∥ q) = σp · σq** -/
def configPar : Config (parR lp lq) ≃ Config lp × Config lq where
  toFun D := (⟨D.1 ∘ .inl, fun x y h hy => D.2 (.inl x) (.inl y) h hy⟩,
    ⟨D.1 ∘ .inr, fun x y h hy => D.2 (.inr x) (.inr y) h hy⟩)
  invFun A := ⟨Sum.elim A.1.1 A.2.1, fun
    | .inl x, .inl y, h, hy => A.1.2 x y h hy
    | .inr x, .inr y, h, hy => A.2.2 x y h hy
    | .inl _, .inr _, h, _ => by simp [parR] at h
    | .inr _, .inl _, h, _ => by simp [parR] at h⟩
  left_inv D := Subtype.ext (Sum.elim_comp_inl_inr D.1)
  right_inv _ := rfl

/-- **∂(p ∥ q) = ∂p · σq + σp · ∂q** -/
def dissPar : Diss (parR lp lq) ≃ Diss lp × Config lq ⊕ Config lp × Diss lq where
  toFun
    | ⟨(D, .inl a), h⟩ => .inl (⟨(D ∘ .inl, a), fun x y hxy hy => h.1 (.inl x) (.inl y) hxy hy,
        h.2.1, fun x hx => h.2.2 (.inl x) hx⟩,
        ⟨D ∘ .inr, fun x y hxy hy => h.1 (.inr x) (.inr y) hxy hy⟩)
    | ⟨(D, .inr b), h⟩ => .inr (⟨D ∘ .inl, fun x y hxy hy => h.1 (.inl x) (.inl y) hxy hy⟩,
        ⟨(D ∘ .inr, b), fun x y hxy hy => h.1 (.inr x) (.inr y) hxy hy,
        h.2.1, fun x hx => h.2.2 (.inr x) hx⟩)
  invFun
    | .inl (d, B) => ⟨(Sum.elim d.1.1 B.1, .inl d.1.2), (configPar lp lq).symm (⟨_, d.2.1⟩, B) |>.2,
        d.2.2.1, fun | .inl x, hx => d.2.2.2 x hx | .inr _, hx => by simp [parR] at hx⟩
    | .inr (A, d) => ⟨(Sum.elim A.1 d.1.1, .inr d.1.2), (configPar lp lq).symm (A, ⟨_, d.2.1⟩) |>.2,
        d.2.2.1, fun | .inr x, hx => d.2.2.2 x hx | .inl _, hx => by simp [parR] at hx⟩
  left_inv
    | ⟨(D, .inl _), _⟩ => Subtype.ext (Prod.ext (Sum.elim_comp_inl_inr D) rfl)
    | ⟨(D, .inr _), _⟩ => Subtype.ext (Prod.ext (Sum.elim_comp_inl_inr D) rfl)
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-! ### Sequential -/

/-- **∂(p ; q) = ∂p · q(j) + p(c) · ∂q** (McBride): a left focus leaves the right all pending, a
right focus needs the left all done. -/
def dissSeq : Diss (seqR lp lq) ≃ Diss lp ⊕ Diss lq where
  toFun
    | ⟨(D, .inl a), h⟩ => .inl ⟨(D ∘ .inl, a), fun x y hxy hy => h.1 (.inl x) (.inl y) hxy hy,
        h.2.1, fun x hx => h.2.2 (.inl x) hx⟩
    | ⟨(D, .inr b), h⟩ => .inr ⟨(D ∘ .inr, b), fun x y hxy hy => h.1 (.inr x) (.inr y) hxy hy,
        h.2.1, fun x hx => h.2.2 (.inr x) hx⟩
  invFun
    | .inl d => ⟨(Sum.elim d.1.1 (fun _ => false), .inl d.1.2), fun
        | .inl x, .inl y, h, hy => d.2.1 x y h hy
        | .inr _, .inr _, _, hy => by simp at hy
        | .inl _, .inr _, _, hy => by simp at hy
        | .inr _, .inl _, h, _ => by simp [seqR] at h,
        d.2.2.1, fun | .inl x, hx => d.2.2.2 x hx | .inr _, hx => by simp [seqR] at hx⟩
    | .inr d => ⟨(Sum.elim (fun _ => true) d.1.1, .inr d.1.2), fun
        | .inl _, _, _, _ => rfl
        | .inr x, .inr y, h, hy => d.2.1 x y h hy
        | .inr _, .inl _, h, _ => by simp [seqR] at h,
        d.2.2.1, fun | .inl _, _ => rfl | .inr x, hx => d.2.2.2 x hx⟩
  left_inv
    | ⟨(D, .inl a), h⟩ => Subtype.ext (Prod.ext (funext fun
        | .inl _ => rfl
        | .inr y => by
          show false = D (.inr y)
          cases hy : D (.inr y)
          · rfl
          · have := h.1 (.inl a) (.inr y) rfl hy; rw [h.2.1] at this; cases this) rfl)
    | ⟨(D, .inr _), h⟩ => Subtype.ext (Prod.ext (funext fun
        | .inl x => (h.2.2 (.inl x) rfl).symm
        | .inr _ => rfl) rfl)
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- right parts with something done -/
def ConfigNE : Type _ := {B : Config lq // ∃ y, B.1 y = true}

/-- **σ(p ; q) = σp · q(j) + p(c) · (σq − q(j))** (Loday–Ronco, subtraction form): either
nothing on the right is done, or the left is all done and something on the right is. -/
noncomputable def configSeq [Fintype β] : Config (seqR lp lq) ≃ Config lp ⊕ ConfigNE lq where
  toFun D := if h : ∃ y, D.1 (.inr y) = true then
      .inr ⟨⟨D.1 ∘ .inr, fun x y hxy hy => D.2 (.inr x) (.inr y) hxy hy⟩, h⟩
    else .inl ⟨D.1 ∘ .inl, fun x y hxy hy => D.2 (.inl x) (.inl y) hxy hy⟩
  invFun
    | .inl A => ⟨Sum.elim A.1 (fun _ => false), fun
        | .inl x, .inl y, h, hy => A.2 x y h hy
        | .inr _, .inr _, _, hy => by simp at hy
        | .inl _, .inr _, _, hy => by simp at hy
        | .inr _, .inl _, h, _ => by simp [seqR] at h⟩
    | .inr B => ⟨Sum.elim (fun _ => true) B.1.1, fun
        | .inl _, _, _, _ => rfl
        | .inr x, .inr y, h, hy => B.1.2 x y h hy
        | .inr _, .inl _, h, _ => by simp [seqR] at h⟩
  left_inv D := by
    by_cases h : ∃ y, D.1 (.inr y) = true
    · simp only [h, dif_pos]
      obtain ⟨y, hy⟩ := h
      exact Subtype.ext (funext fun
        | .inl x => (D.2 (.inl x) (.inr y) rfl hy).symm
        | .inr _ => rfl)
    · simp only [h, dif_neg, not_false_eq_true]
      push_neg at h
      exact Subtype.ext (funext fun
        | .inl _ => rfl
        | .inr y => by simpa using (h y).symm)
  right_inv
    | .inl A => by simp
    | .inr B => by
      have : ∃ y, Sum.elim (fun _ : α => true) B.1.1 (.inr y) = true := B.2
      simp only [this, dif_pos]; rfl

/-- the right part with nothing done: the remaining summand of `σq` -/
def configEmpty [Fintype β] : {B : Config lq // ¬ ∃ y, B.1 y = true} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨fun _ => false, fun _ _ _ h => by simp at h⟩, by simp⟩
  left_inv B := Subtype.ext (Subtype.ext (funext fun y => by
    have := B.2; push_neg at this; simpa using (this y).symm))
  right_inv _ := rfl

/-- **Loday–Ronco, additive form:** `σ(p ; q) + p(c)·q(j) = σp · q(j) + p(c) · σq`; the extra
`Unit` is the state "left all done, right all pending", counted on both sides. -/
noncomputable def configSeqLR [Fintype β] : Config (seqR lp lq) ⊕ Unit ≃ Config lp ⊕ Config lq :=
  ((configSeq lp lq).sumCongr (Equiv.refl Unit)).trans <| (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.refl _).sumCongr <| ((Equiv.refl _).sumCongr (configEmpty lq).symm).trans
      (Equiv.sumCompl fun B : Config lq => ∃ y, B.1 y = true)

end Hopfkin.Dissect
