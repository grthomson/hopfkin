import Hopfkin.Dissect.Pomset
import Hopfkin.Dissect.Grafting

/-!
# Typing rules from the laws of the coproduct

An assignment gives a type to each finite order. The convolution of two assignments pairs a value for
the past of a cut with a value for its future. Cuts of a parallel product split, so convolution
preserves multiplicative assignments. Cuts of an order with a new greatest event are the full cut and
the cuts of the order without it. `Grafting.lean` has the resulting law for the type of paused states.
-/

namespace Hopfkin.Dissect

/-- A type for each order and a bijection for each isomorphism. -/
structure Assignment where
  obj : Pom → Type
  map : ∀ {X Y : Pom}, PomIso X Y → (obj X ≃ obj Y)

/-- Independent parts are paired. -/
structure Multiplicative (a : Assignment) where
  one : a.obj .unit ≃ Unit
  par : ∀ X Y : Pom, a.obj (X.par Y) ≃ a.obj X × a.obj Y

namespace Typing

def past (X : Pom) (D : Config X.lt) : Pom := X.res D.1
def future (X : Pom) (D : Config X.lt) : Pom := X.res fun x => !D.1 x

/-- Isomorphic orders have the same cuts. -/
def cutIso {X Y : Pom} (i : PomIso X Y) : Config X.lt ≃ Config Y.lt where
  toFun D := ⟨D.1 ∘ i.symm.e, fun a b h hb => D.2 _ _ ((i.symm.lt_eq a b).trans h) hb⟩
  invFun D := ⟨D.1 ∘ i.e, fun a b h hb => D.2 _ _ ((i.lt_eq a b).trans h) hb⟩
  left_inv D := Subtype.ext (funext fun x => congrArg D.1 (i.e.symm_apply_apply x))
  right_inv D := Subtype.ext (funext fun x => congrArg D.1 (i.e.apply_symm_apply x))

/-- The convolution of two assignments. -/
def conv (a b : Assignment) : Assignment where
  obj X := Σ D : Config X.lt, a.obj (past X D) × b.obj (future X D)
  map i := (cutIso i).sigmaCongr fun D => Equiv.prodCongr
    (a.map (PomIso.resTransport i.symm D.1).symm)
    (b.map (PomIso.resTransport i.symm fun x => !D.1 x).symm)

/-- Cuts of a parallel product. -/
def cutPar (X Y : Pom) : Config (X.par Y).lt ≃ Config X.lt × Config Y.lt where
  toFun D := (⟨D.1 ∘ Sum.inl, fun a b h => D.2 (.inl a) (.inl b) h⟩,
    ⟨D.1 ∘ Sum.inr, fun a b h => D.2 (.inr a) (.inr b) h⟩)
  invFun p := ⟨Sum.elim p.1.1 p.2.1, by
    rintro (a | a) (b | b) h
    exacts [p.1.2 a b h, (nomatch h), (nomatch h), p.2.2 a b h]⟩
  left_inv D := Subtype.ext (funext fun x => by cases x <;> rfl)
  right_inv _ := rfl

def resUnit (D : Pom.unit.α → Bool) : PomIso (Pom.unit.res D) .unit :=
  .ofEmpty (fun x => Empty.elim x.1) Empty.elim

/-- Pairs over a product of index types. -/
def sigmaPair {I J : Type} (F : I → Type) (G : J → Type) :
    (Σ p : I × J, F p.1 × G p.2) ≃ (Σ i, F i) × (Σ j, G j) where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), (x.1.2, x.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- (i) A convolution of multiplicative assignments is multiplicative. -/
def convMultiplicative {a b : Assignment} (ha : Multiplicative a) (hb : Multiplicative b) :
    Multiplicative (conv a b) where
  one := by
    haveI : Unique (Config Pom.unit.lt) :=
      ⟨⟨⟨fun x => Empty.elim x, fun x => Empty.elim x⟩⟩, fun D =>
        Subtype.ext (funext fun x => Empty.elim x)⟩
    exact (Equiv.uniqueSigma _).trans ((Equiv.prodCongr
      ((a.map (resUnit _)).trans ha.one)
      ((b.map (resUnit _)).trans hb.one)).trans
        (Equiv.prodUnique _ _))
  par X Y := (Equiv.sigmaCongr
    (β₂ := fun p => (a.obj (past X p.1) × b.obj (future X p.1)) ×
      (a.obj (past Y p.2) × b.obj (future Y p.2))) (cutPar X Y) fun D => (Equiv.prodCongr
      ((a.map (PomIso.resPar X Y D.1)).trans (ha.par _ _))
      ((b.map (PomIso.resPar X Y fun x => !D.1 x)).trans (hb.par _ _))).trans
        (Equiv.prodProdProdComm
          (a.obj (past X (cutPar X Y D).1)) (a.obj (past Y (cutPar X Y D).2))
          (b.obj (future X (cutPar X Y D).1)) (b.obj (future Y (cutPar X Y D).2)))).trans
    (sigmaPair (fun D => a.obj (past X D) × b.obj (future X D))
      fun D => a.obj (past Y D) × b.obj (future Y D))

/-- Add a greatest event. -/
def graft (l : Option Nat) (X : Pom) : Pom := X.seq (.atom l)

/-- Cuts of an order with a greatest event: everything, or a cut without that event. -/
def cutGraft (l : Option Nat) (X : Pom) : Config (graft l X).lt ≃ Unit ⊕ Config X.lt where
  toFun D := if D.1 (.inr ()) = true then .inl () else
    .inr ⟨D.1 ∘ Sum.inl, fun a b h => D.2 (.inl a) (.inl b) h⟩
  invFun
    | .inl _ => ⟨fun _ => true, fun _ _ _ _ => rfl⟩
    | .inr D => ⟨Sum.elim D.1 fun _ => false, by
        rintro (a | a) (b | b) h hb
        exacts [D.2 a b h hb, (nomatch hb), (nomatch h), (nomatch hb)]⟩
  left_inv D := by
    by_cases h : D.1 (.inr ()) = true
    · simp only [h, if_true]
      refine Subtype.ext (funext fun x => ?_)
      cases x with
      | inl a => exact (D.2 (.inl a) (.inr ()) rfl h).symm
      | inr _ => exact h.symm
    · simp only [h]
      refine Subtype.ext (funext fun x => ?_)
      cases x with
      | inl a => rfl
      | inr _ => exact ((Bool.not_eq_true _).mp h).symm
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

def pastGraft (l : Option Nat) (X : Pom) (D : Config X.lt) :
    PomIso (past (graft l X) ((cutGraft l X).symm (.inr D))) (past X D) :=
  (PomIso.resSeq X (.atom l) _).trans
    ((PomIso.seqC (.refl (past X D)) (PomIso.resNone (.atom l) (fun _ => false) fun _ => rfl)).trans
      (PomIso.seqUnitR _))

def futureGraft (l : Option Nat) (X : Pom) (D : Config X.lt) :
    PomIso (future (graft l X) ((cutGraft l X).symm (.inr D))) (graft l (future X D)) :=
  (PomIso.resSeq X (.atom l) _).trans
    (PomIso.seqC (.refl (future X D)) (PomIso.resAll (.atom l) (fun _ => true) fun _ => rfl))

/-- (ii) The law for the coproduct of a grafted order, for any two assignments. -/
def convGraft (a b : Assignment) (l : Option Nat) (X : Pom) :
    (conv a b).obj (graft l X) ≃ a.obj (graft l X) × b.obj .unit ⊕
      Σ D : Config X.lt, a.obj (past X D) × b.obj (graft l (future X D)) :=
  ((cutGraft l X).symm.sigmaCongrLeft
    (β := fun D => a.obj (past (graft l X) D) × b.obj (future (graft l X) D))).symm.trans
  ((Equiv.sumSigmaDistrib _).trans (Equiv.sumCongr
    ((Equiv.uniqueSigma _).trans (Equiv.prodCongr
      (a.map (PomIso.resAll (graft l X) (fun _ => true) fun _ => rfl))
      (b.map (PomIso.resNone (graft l X) (fun _ => false) fun _ => rfl))))
    (Equiv.sigmaCongrRight fun D => Equiv.prodCongr
      (a.map (pastGraft l X D)) (b.map (futureGraft l X D)))))

end Typing

/-- (ii) for the type of paused states, natural in the three types of values. -/
example {α : Type} (p : α → α → Bool) :
    NatIso (Graft.states (Graft.root p)) (Graft.branches p) := Graft.graftStates p

end Hopfkin.Dissect

#print axioms Hopfkin.Dissect.Typing.convMultiplicative
#print axioms Hopfkin.Dissect.Typing.convGraft
