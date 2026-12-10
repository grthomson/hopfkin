-- P17 step 0 (Δ1): the diagonal laws as natural isomorphisms with the derivative functor
-- `∂F(X) = Σ s, Σ e : Pos s, (Pos s ∖ {e} → X)`, and the parallel-free `Diss ≅ CausalSplit` as a
-- corollary of the natural substitution theorem. The count versions are corollaries.
import Hopfkin.Dissect.Three

namespace Hopfkin.Dissect

/-! ### The derivative functor -/

def derivT (t : SP) (X : Type) : Type := Σ s : Shape t, Σ e : Pos t s, ({i // i ≠ e} → X)

def derivT.map {t : SP} {X Y : Type} (f : X → Y) (u : derivT t X) : derivT t Y :=
  ⟨u.1, u.2.1, f ∘ u.2.2⟩

/-! ### Causal splits: `CausalSplit(past = future = concurrent = X) ≅ ∂F(X)`, every SP type -/

theorem rel_eq_active {α : Type} [DecidableEq α] (lt : α → α → Bool) (f x : α) :
    rel lt f x = .active ↔ x = f := by
  unfold rel
  by_cases h : x = f
  · simp [h]
  · simp only [h, if_false, iff_false]; cases lt x f <;> cases lt f x <;> simp

/-- **Diagonal of causal splits, as a natural isomorphism** (all SP types) -/
def causalDeriv (t : SP) (X : Type) : (causalF t).Ext (Vx .active X) ≃ derivT t X :=
  (focusIso (causalF t) .active (fun d => d.2) (fun _ _ => rel_eq_active _ _ _) X).trans
    (Equiv.sigmaAssoc fun (s : Shape t) (e : Pos t s) => {i // i ≠ e} → X)

theorem causalDeriv_natural (t : SP) {X Y : Type} (f : X → Y) (u : (causalF t).Ext (Vx .active X)) :
    causalDeriv t Y ((causalF t).map (Vmap Rel.active f) u) = (causalDeriv t X u).map f := rfl

/-- **Diagonal (d = p = c):** the causal splits with `n` positions number `n` times the
shapes with `n` positions. -/
theorem causal_diag (t : SP) (n : Nat) :
    Fintype.card {d : CausalSplitT t // sz d.1 = n} = n * Fintype.card {s : Shape t // sz s = n} := by
  let e : {d : CausalSplitT t // sz d.1 = n} ≃ Σ s : {s : Shape t // sz s = n}, Pos t s.1 :=
    { toFun := fun d => ⟨⟨d.1.1, d.2⟩, d.1.2⟩
      invFun := fun d => ⟨⟨d.1.1, d.2⟩, d.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [Finset.sum_const_nat (m := n) fun s _ => s.2, Finset.card_univ, mul_comm]


/-! ### Parallel-free: `Diss ≅ CausalSplit` from the natural substitution theorem -/

/-- past is done, future pending (concurrent does not occur in the parallel-free case) -/
def Rel.toProg : Rel → Prog
  | .past => .done | .active => .active | .future => .pending | .concurrent => .pending

/-- parallel-free: the concurrent region is empty, so its configurations are `Unit` -/
def concUnit (t : SP) (h : parFree t = true) (d : CausalSplitT t) :
    Config (concR (ord t d.1) d.2) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ => false, fun _ _ _ h => by simp at h⟩
  left_inv E := Subtype.ext (funext fun x => by
    rcases ord_total t h d.1 x.1 d.2 x.2.1 with h' | h'
    · simp [x.2.2.1] at h'
    · simp [x.2.2.2] at h')
  right_inv _ := rfl


/-- a causal split, relabelled, is a substitution instance with empty concurrent region -/
def causalSubstL (t : SP) (h : parFree t = true) :
    LIso ((causalF t).relabel Rel.toProg) (substTF t) where
  e := ((Equiv.sigmaCongrRight (concUnit t h)).trans (Equiv.sigmaUnique _ _)).symm
  π _ := Equiv.refl _
  lab_eq d i := by
    show substLab (lt := ord t d.1) d.2 ((concUnit t h d).symm ()) i = Rel.toProg (rel (ord t d.1) d.2 i)
    have nc : ¬ Conc (ord t d.1) d.2 i := fun hc => by
      rcases ord_total t h d.1 i d.2 hc.1 with h' | h'
      · simp [hc.2.1] at h'
      · simp [hc.2.2] at h'
    unfold substLab rel
    simp only [nc, dif_neg, not_false_eq_true]
    by_cases hx : i = d.2
    · simp [hx, Rel.toProg]
    · cases ord t d.1 i d.2 <;> cases ord t d.1 d.2 i <;> simp [hx, Rel.toProg]

/-- **Parallel-free `Diss ≅ CausalSplit`** (past ↦ done, future ↦ pending), as a natural isomorphism:
the composite of the above with the natural substitution theorem. -/
def parFreeL (t : SP) (h : parFree t = true) : LIso ((causalF t).relabel Rel.toProg) (dissF t) :=
  (causalSubstL t h).trans (substTL t)

theorem toProg_rel_active {α : Type} [DecidableEq α] (lt : α → α → Bool) (f x : α) :
    Rel.toProg (rel lt f x) = .active ↔ x = f := by
  rw [← rel_eq_active lt f x]; cases rel lt f x <;> simp [Rel.toProg]

/-- **Diagonal of dissections, as a natural isomorphism** (parallel-free; McBride §5) -/
def dissDeriv (t : SP) (h : parFree t = true) (X : Type) :
    (dissF t).Ext (Vx .active X) ≃ derivT t X :=
  ((parFreeL t h).toNat.symm.iso (Vx .active X)).trans <|
    (focusIso ((causalF t).relabel Rel.toProg) .active (fun d => d.2)
      (fun _ _ => toProg_rel_active _ _ _) X).trans
    (Equiv.sigmaAssoc fun (s : Shape t) (e : Pos t s) => {i // i ≠ e} → X)

theorem dissDeriv_natural (t : SP) (h : parFree t = true) {X Y : Type} (f : X → Y)
    (u : (dissF t).Ext (Vx .active X)) :
    dissDeriv t h Y ((dissF t).map (Vmap Prog.active f) u) = (dissDeriv t h X u).map f := by
  simp only [dissDeriv, Equiv.trans_apply]
  rw [(parFreeL t h).toNat.symm.nat]; rfl

/-- **A3, count version** (a corollary of the index part of `parFreeL`) -/
theorem parFree_diag (t : SP) (h : parFree t = true) (n : Nat) :
    Fintype.card {d : DissT t // sz d.1 = n} = n * Fintype.card {s : Shape t // sz s = n} := by
  rw [← causal_diag]
  exact (Fintype.card_congr ((parFreeL t h).e.subtypeEquiv fun _ => Iff.rfl)).symm

end Hopfkin.Dissect
