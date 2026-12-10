-- P17, Δ6, A6b″(a): pomsets as a target. A `Pom` is a finite labelled strict order (labels
-- `Option ℕ`: `none` for a leaf event, `some r` for a rule root); `PomQ` is its quotient by
-- label-preserving isomorphism. Operations: disjoint union (`par`), series composition (`seq`),
-- `root r x = x ; (r-event)`; split = (restriction to a down-closed set, restriction to the rest).
-- This file: the structures, the isomorphisms, the quotient operations and `split_mk`.
import Hopfkin.Dissect.Fold
import Hopfkin.Dissect.Three
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.EquivFin

namespace Hopfkin.Dissect

/-- a finite labelled strict order -/
structure Pom where
  α : Type
  fin : Finite α
  lt : α → α → Bool
  lab : α → Option Nat
  strict : IsStrict lt

namespace Pom

def unit : Pom := ⟨Empty, inferInstance, fun _ _ => false, fun x => Empty.elim x,
  ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩⟩

/-- a single event with label `l` -/
def atom (l : Option Nat) : Pom := ⟨Unit, inferInstance, fun _ _ => false, fun _ => l,
  ⟨fun _ => rfl, fun _ _ _ h _ => by cases h⟩⟩

def par (X Y : Pom) : Pom :=
  ⟨X.α ⊕ Y.α, (by haveI := X.fin; haveI := Y.fin; infer_instance), parR X.lt Y.lt, Sum.elim X.lab Y.lab,
    parR_strict X.strict Y.strict⟩

def seq (X Y : Pom) : Pom :=
  ⟨X.α ⊕ Y.α, (by haveI := X.fin; haveI := Y.fin; infer_instance), seqR X.lt Y.lt, Sum.elim X.lab Y.lab,
    seqR_strict X.strict Y.strict⟩

/-- restriction to the events in `D` -/
def res (X : Pom) (D : X.α → Bool) : Pom :=
  ⟨{a // D a = true}, @Subtype.finite _ X.fin _, fun a b => X.lt a.1 b.1, fun a => X.lab a.1,
    ⟨fun a => X.strict.1 a.1, fun _ _ _ h₁ h₂ => X.strict.2 _ _ _ h₁ h₂⟩⟩

end Pom

/-- label-preserving isomorphism -/
structure PomIso (X Y : Pom) where
  e : X.α ≃ Y.α
  lt_eq : ∀ a b, Y.lt (e a) (e b) = X.lt a b
  lab_eq : ∀ a, Y.lab (e a) = X.lab a

namespace PomIso
variable {X Y Z X' Y' : Pom}

def refl (X : Pom) : PomIso X X := ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩

def symm (i : PomIso X Y) : PomIso Y X :=
  ⟨i.e.symm, fun a b => by rw [← i.lt_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun a => by rw [← i.lab_eq, Equiv.apply_symm_apply]⟩

def trans (i : PomIso X Y) (j : PomIso Y Z) : PomIso X Z :=
  ⟨i.e.trans j.e, fun a b => (j.lt_eq _ _).trans (i.lt_eq a b), fun a => (j.lab_eq _).trans (i.lab_eq a)⟩

def ofEmpty (hX : X.α → False) (hY : Y.α → False) : PomIso X Y :=
  ⟨⟨fun a => (hX a).elim, fun b => (hY b).elim, fun a => (hX a).elim, fun b => (hY b).elim⟩,
    fun a => (hX a).elim, fun a => (hX a).elim⟩

def parC (i : PomIso X X') (j : PomIso Y Y') : PomIso (X.par Y) (X'.par Y') :=
  ⟨Equiv.sumCongr i.e j.e, by rintro (a | a) (b | b); exacts [i.lt_eq a b, rfl, rfl, j.lt_eq a b],
    by rintro (a | a); exacts [i.lab_eq a, j.lab_eq a]⟩

def seqC (i : PomIso X X') (j : PomIso Y Y') : PomIso (X.seq Y) (X'.seq Y') :=
  ⟨Equiv.sumCongr i.e j.e, by rintro (a | a) (b | b); exacts [i.lt_eq a b, rfl, rfl, j.lt_eq a b],
    by rintro (a | a); exacts [i.lab_eq a, j.lab_eq a]⟩

/-! #### Units -/

def seqUnitL (Y : Pom) : PomIso (Pom.unit.seq Y) Y :=
  ⟨Equiv.emptySum Empty Y.α, by
    rintro (a | a) (b | b); exacts [Empty.elim a, Empty.elim a, Empty.elim b, rfl],
    by rintro (a | a); exacts [Empty.elim a, rfl]⟩

def seqUnitR (X : Pom) : PomIso (X.seq Pom.unit) X :=
  ⟨Equiv.sumEmpty X.α Empty, by
    rintro (a | a) (b | b); exacts [rfl, Empty.elim b, Empty.elim a, Empty.elim a],
    by rintro (a | a); exacts [rfl, Empty.elim a]⟩

def parUnit : PomIso (Pom.unit.par Pom.unit) Pom.unit :=
  ofEmpty (by rintro (a | a) <;> exact Empty.elim a) Empty.elim

/-! #### Restrictions -/

def resPar (X Y : Pom) (D : (X.par Y).α → Bool) :
    PomIso ((X.par Y).res D) ((X.res (D ∘ Sum.inl)).par (Y.res (D ∘ Sum.inr))) :=
  ⟨Equiv.subtypeSum, by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> rfl, by rintro ⟨a | a, ha⟩ <;> rfl⟩

def resSeq (X Y : Pom) (D : (X.seq Y).α → Bool) :
    PomIso ((X.seq Y).res D) ((X.res (D ∘ Sum.inl)).seq (Y.res (D ∘ Sum.inr))) :=
  ⟨Equiv.subtypeSum, by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> rfl, by rintro ⟨a | a, ha⟩ <;> rfl⟩

def resFull (X : Pom) : PomIso (X.res fun _ => true) X :=
  ⟨Equiv.subtypeUnivEquiv fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

def resEmpty (X : Pom) : PomIso (X.res fun _ => false) Pom.unit :=
  ofEmpty (fun a => Bool.false_ne_true a.2) Empty.elim

def resAll (X : Pom) (D : X.α → Bool) (h : ∀ a, D a = true) : PomIso (X.res D) X :=
  ⟨Equiv.subtypeUnivEquiv h, fun _ _ => rfl, fun _ => rfl⟩

def resNone (X : Pom) (D : X.α → Bool) (h : ∀ a, D a = false) : PomIso (X.res D) Pom.unit :=
  ofEmpty (fun a => Bool.false_ne_true ((h a.1).symm.trans a.2)) Empty.elim

/-- restrictions transport along isomorphisms -/
def resTransport (i : PomIso X Y) (D : Y.α → Bool) : PomIso (X.res (D ∘ i.e)) (Y.res D) :=
  ⟨i.e.subtypeEquiv fun _ => Iff.rfl, fun a b => i.lt_eq a.1 b.1, fun a => i.lab_eq a.1⟩

end PomIso

instance pomSetoid : Setoid Pom :=
  ⟨fun X Y => Nonempty (PomIso X Y),
    ⟨fun X => ⟨.refl X⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩⟩

/-- pomsets: finite labelled strict orders up to isomorphism -/
def PomQ : Type 1 := Quotient pomSetoid

namespace PomQ

def mk (X : Pom) : PomQ := Quotient.mk pomSetoid X

theorem sound {X Y : Pom} (i : PomIso X Y) : mk X = mk Y := Quotient.sound ⟨i⟩

theorem ind {P : PomQ → Prop} (h : ∀ X, P (mk X)) : ∀ x, P x := Quotient.ind h

def par : PomQ → PomQ → PomQ :=
  Quotient.map₂ Pom.par fun _ _ ⟨i⟩ _ _ ⟨j⟩ => ⟨i.parC j⟩

def seq : PomQ → PomQ → PomQ :=
  Quotient.map₂ Pom.seq fun _ _ ⟨i⟩ _ _ ⟨j⟩ => ⟨i.seqC j⟩

def root (r : Nat) (x : PomQ) : PomQ := seq x (mk (Pom.atom (some r)))

/-- `(d, p)` splits `m`: restrictions of a representative to a configuration and its rest -/
def split (m d p : PomQ) : Prop :=
  ∃ X : Pom, mk X = m ∧ ∃ D : Config X.lt, d = mk (X.res D.1) ∧ p = mk (X.res fun a => !D.1 a)

theorem par_mk (X Y : Pom) : par (mk X) (mk Y) = mk (X.par Y) := rfl
theorem seq_mk (X Y : Pom) : seq (mk X) (mk Y) = mk (X.seq Y) := rfl

/-- splits can be read on any representative -/
theorem split_mk (X : Pom) (d p : PomQ) :
    split (mk X) d p ↔ ∃ D : Config X.lt, d = mk (X.res D.1) ∧ p = mk (X.res fun a => !D.1 a) := by
  constructor
  · rintro ⟨Y, hY, D, rfl, rfl⟩
    obtain ⟨i⟩ := Quotient.exact hY
    refine ⟨⟨D.1 ∘ i.symm.e, fun a b hab hb => D.2 _ _ ((i.symm.lt_eq a b).trans hab) hb⟩, ?_, ?_⟩
    · exact sound (PomIso.resTransport i.symm D.1).symm
    · exact sound (PomIso.resTransport i.symm fun a => !D.1 a).symm
  · rintro ⟨D, rfl, rfl⟩; exact ⟨X, rfl, D, rfl, rfl⟩

end PomQ

end Hopfkin.Dissect
