import Hopfkin.Dissect.Pomset

/-! Deleting one maximal position, evaluated against an arbitrary additive
test on the resulting isomorphism classes. Equal summands retain multiplicity. -/
namespace Hopfkin.Dissect.Graft

abbrev Peaks (X : Pom) := {x : X.α // ∀ y, X.lt x y = false}

noncomputable instance peaksFinite (X : Pom) : Fintype (Peaks X) := by
  haveI := X.fin
  exact Fintype.ofFinite _

def deletePos (X : Pom) (i : X.α) : Pom where
  α := {j : X.α // j ≠ i}
  fin := @Subtype.finite _ X.fin _
  lt a b := X.lt a.1 b.1
  lab a := X.lab a.1
  strict := ⟨fun a => X.strict.1 a.1, fun _ _ _ h k => X.strict.2 _ _ _ h k⟩

variable {M : Type*} [AddCommMonoid M]

noncomputable def removeMax (X : Pom) (f : PomQ → M) : M :=
  ∑ i : Peaks X, f (PomQ.mk (deletePos X i.1))

private def both (X Y : Pom) : Peaks X ⊕ Peaks Y ≃ Peaks (X.par Y) where
  toFun
    | .inl i => ⟨.inl i.1, fun | .inl j => i.2 j | .inr _ => rfl⟩
    | .inr i => ⟨.inr i.1, fun | .inl _ => rfl | .inr j => i.2 j⟩
  invFun
    | ⟨.inl i, h⟩ => .inl ⟨i, fun j => h (.inl j)⟩
    | ⟨.inr i, h⟩ => .inr ⟨i, fun j => h (.inr j)⟩
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl

private def left (X Y : Pom) (i : X.α) :
    PomIso ((deletePos X i).par Y) (deletePos (X.par Y) (.inl i)) where
  e := {
    toFun
      | .inl j => ⟨.inl j.1, fun h => j.2 (Sum.inl.inj h)⟩
      | .inr j => ⟨.inr j, by simp⟩
    invFun
      | ⟨.inl j, h⟩ => .inl ⟨j, fun e => h (congrArg Sum.inl e)⟩
      | ⟨.inr j, _⟩ => .inr j
    left_inv | .inl _ => rfl | .inr _ => rfl
    right_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl }
  lt_eq := by rintro (_ | _) (_ | _) <;> rfl
  lab_eq := by rintro (_ | _) <;> rfl

private def right (X Y : Pom) (i : Y.α) :
    PomIso (X.par (deletePos Y i)) (deletePos (X.par Y) (.inr i)) where
  e := {
    toFun
      | .inl j => ⟨.inl j, by simp⟩
      | .inr j => ⟨.inr j.1, fun h => j.2 (Sum.inr.inj h)⟩
    invFun
      | ⟨.inl j, _⟩ => .inl j
      | ⟨.inr j, h⟩ => .inr ⟨j, fun e => h (congrArg Sum.inr e)⟩
    left_inv | .inl _ => rfl | .inr _ => rfl
    right_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl }
  lt_eq := by rintro (_ | _) (_ | _) <;> rfl
  lab_eq := by rintro (_ | _) <;> rfl

/-- The dual of the single-move derivation law. -/
theorem removeMax_par (X Y : Pom) (f : PomQ → M) :
    removeMax (X.par Y) f =
      removeMax X (fun x => f (PomQ.par x (PomQ.mk Y))) +
      removeMax Y (fun y => f (PomQ.par (PomQ.mk X) y)) := by
  unfold removeMax
  rw [← Equiv.sum_comp (both X Y), Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg f (PomQ.sound (left X Y i.1)).symm
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg f (PomQ.sound (right X Y i.1)).symm

private def onlyPeak (X : Pom) (l : Option Nat) :
    Unit ≃ Peaks (X.seq (Pom.atom l)) where
  toFun _ := ⟨.inr (), fun | .inl _ => rfl | .inr _ => rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv
    | ⟨.inl _, h⟩ => (Bool.false_ne_true (h (.inr ())).symm).elim
    | ⟨.inr (), _⟩ => rfl

private def beneath (X : Pom) (l : Option Nat) :
    PomIso X (deletePos (X.seq (Pom.atom l)) (.inr ())) where
  e := {
    toFun i := ⟨.inl i, by simp⟩
    invFun | ⟨.inl i, _⟩ => i | ⟨.inr (), h⟩ => (h rfl).elim
    left_inv _ := rfl
    right_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr (), h⟩ => (h rfl).elim }
  lt_eq _ _ := rfl
  lab_eq _ := rfl

/-- The newly adjoined greatest position is the only choice, even for empty X. -/
theorem removeMax_root (X : Pom) (l : Option Nat) (f : PomQ → M) :
    removeMax (X.seq (Pom.atom l)) f = f (PomQ.mk X) := by
  unfold removeMax
  rw [← Equiv.sum_comp (onlyPeak X l), Fintype.sum_unique]
  exact congrArg f (PomQ.sound (beneath X l)).symm

end Hopfkin.Dissect.Graft
