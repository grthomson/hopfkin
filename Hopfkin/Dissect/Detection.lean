/- Degree projections of the observed rows, tested by rational functionals.
No basis of the quotient is chosen. A test in degree two is recorded by
its values on (A₂,C₂), in that order. -/
import Hopfkin.Dissect.LocalTests
import Hopfkin.Dissect.ParallelObservation

namespace Hopfkin.Dissect.CheckpointMaps
open ParallelObservation

structure Tests where
  one : Rat → Prop
  two : Rat → Rat → Prop
  /-- Pull back the tensor of two degree-one tests along Δ₁₁. -/
  cut : ∀ {u v}, one u → one v → two (2*u*v) (u*v)

def SingletonVisible (Q : Tests) := ∃ u, Q.one u ∧ u ≠ 0
def OmegaVisible (Q : Tests) := ∃ a c, Q.two a c ∧ a ≠ 2*c

/-- Reduced coproduct paired with arbitrary singleton tests. -/
theorem primitive (u v : Rat) : 2*u*v - 2*(u*v) = 0 := by grind

theorem independent {Q : Tests} (h : SingletonVisible Q) (k : OmegaVisible Q)
    (x y : Rat) (ker : ∀ a c, Q.two a c → x*a + y*c = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨u,hu,nu⟩ := h
  obtain ⟨a,c,hac,d⟩ := k
  have tensor : u*u ≠ 0 := fun e => (Rat.mul_eq_zero.mp e).elim nu nu
  have r : (2*x + y)*(u*u) = 0 := by
    have := ker _ _ (Q.cut hu hu)
    grind
  have r' := (Rat.mul_eq_zero.mp r).resolve_right tensor
  have w : x*(a-2*c) = 0 := by
    have := ker a c hac
    grind
  have ex := (Rat.mul_eq_zero.mp w).resolve_right (by grind)
  exact ⟨ex,by grind⟩

variable {X Y : Type} {M : System X} {N : System Y} {f : X → Y} {Q : Tests}

noncomputable def defect [DecidableEq Y] (M : System X) (N : System Y) (f : X → Y)
    (r : X → X → Prop) (q : Y → Y → Prop) (s : X) (y : Y) : Rat :=
  (((row M r s).map f).count y : Rat) - ((row N q (f s)).count y : Rat)

theorem zero_iff [DecidableEq Y] {r : X → X → Prop} {q : Y → Y → Prop}
    (hr : ∀ {s t}, r s t → t ∈ M.future s) (hq : ∀ {s t}, q s t → t ∈ N.future s) :
    (∀ s y, defect M N f r q s y = 0) ↔ Bij r q f := by
  rw [← row_iff (f := f) hr hq]
  simp only [defect,List.perm_iff_count]
  constructor
  · intro h s y
    apply Rat.natCast_inj.mp
    have := h s y
    grind
  · intro h s y
    rw [h s y, Rat.sub_self]

/-- Degree one and degree two of a comparison after grouping by
destination. The chain coefficient is arbitrary, so no relation between
its multiplicity and the observed square multiplicity is assumed. -/
def DegreeOne [DecidableEq Y] (Q : Tests) (M : System X) (N : System Y) (f : X → Y) :=
  ∀ s y u, Q.one u → defect M N f (Edge M) (Edge N) s y * u = 0

def DegreeTwo [DecidableEq Y] (Q : Tests) (M : System X) (N : System Y) (f : X → Y) :=
  ∀ s y, ∃ b : Rat, ∀ a c, Q.two a c → defect M N f (Top M) (Top N) s y * a + b*c = 0

theorem edge_test [DecidableEq Y] (h : SingletonVisible Q) (eq : DegreeOne Q M N f) :
    Bij (Edge M) (Edge N) f := by
  obtain ⟨u,hu,nu⟩ := h
  apply (zero_iff (M := M) (N := N) (fun e => e.1) (fun e => e.1)).mp
  exact fun s y => (Rat.mul_eq_zero.mp (eq s y u hu)).resolve_right nu

theorem detect [DecidableEq Y] (d : Distributed N)
    (h : SingletonVisible Q) (k : OmegaVisible Q)
    (h₁ : DegreeOne Q M N f) (h₂ : DegreeTwo Q M N f) : Lifts M N f := by
  refine (local_iff d).mpr ⟨edge_test h h₁, ?_⟩
  have up {Z : Type} {S : System Z} {x z} (p : Top S x z) : z ∈ S.future x := by
    obtain ⟨_,_,ha,_,_,az,_⟩ := p
    exact S.trans ha.1 az.1
  apply (zero_iff (M := M) (N := N) up up).mp
  intro s y
  obtain ⟨b,hb⟩ := h₂ s y
  exact (independent h k _ b hb).1

theorem detectDirected [DecidableEq Y] (dm : Distributed M) (dn : Distributed N)
    (cm : Directed M) (cn : Directed N) (h : SingletonVisible Q)
    (h₁ : DegreeOne Q M N f) : Lifts M N f :=
  (directed_iff dm dn cm cn).mpr (edge_test h h₁)

/- Full rows of the two obstructions. Every occurrence is kept until coeff. -/
namespace Examples
inductive Work | idle | one | chain | pair
open Work

def collapse : Bool → Unit := fun _ => ()
def twoStates (q : Work → Rat) : Bool → List (Bool × Rat)
  | false => [(false,q idle),(true,q one)]
  | true => [(true,q idle)]

theorem collapse_iff (q : Work → Rat) :
    (∀ x y, coeff collapse y (twoStates q x) = coeff id y [((),q idle)]) ↔ q one = 0 := by
  constructor
  · intro h
    have := h false ()
    simp [twoStates,coeff,collapse] at this
    grind
  · intro e x y
    cases x <;> simp [twoStates,coeff,collapse,e] <;> grind

inductive Path | base | left | right | endL | endR deriving DecidableEq
inductive Square | base | left | right | tip deriving DecidableEq

def forget : Path → Square
  | .base => .base
  | .left => .left
  | .right => .right
  | .endL | .endR => .tip

def paths (q : Work → Rat) : Path → List (Path × Rat)
  | .base => [(.base,q idle),(.left,q one),(.right,q one),(.endL,q chain),(.endR,q chain)]
  | .left => [(.left,q idle),(.endL,q one)]
  | .right => [(.right,q idle),(.endR,q one)]
  | .endL => [(.endL,q idle)]
  | .endR => [(.endR,q idle)]

def square (q : Work → Rat) : Square → List (Square × Rat)
  | .base => [(.base,q idle),(.left,q one),(.right,q one),(.tip,q pair)]
  | .left => [(.left,q idle),(.tip,q one)]
  | .right => [(.right,q idle),(.tip,q one)]
  | .tip => [(.tip,q idle)]

theorem all_defects (q : Work → Rat) (x : Path) (y : Square) :
    coeff id y (square q (forget x)) - coeff forget y (paths q x) =
      if x = .base ∧ y = .tip then q pair - 2*q chain else 0 := by
  cases x <;> cases y <;> simp [coeff,paths,square,forget] <;> grind

theorem forget_iff (q : Work → Rat) :
    (∀ x y, coeff forget y (paths q x) = coeff id y (square q (forget x))) ↔
      q pair = 2*q chain := by
  constructor
  · intro e
    have := all_defects q .base .tip
    rw [e, if_pos ⟨rfl,rfl⟩] at this
    grind
  · intro e x y
    have := all_defects q x y
    grind

end Examples
end Hopfkin.Dissect.CheckpointMaps
