/-
P17. Bicomodule operators and the cut Leibniz rule.

On the free module on X a tensor is tested against arbitrary functions
X → X → R. Thus cut x F means evaluating Δx against F, not just taking
the cardinality of the cuts of x. The laws below are the usual bialgebra
identities in these coordinates. The interchange law exchanges two
independent finite tensor evaluations.
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.GroupWithZero.Basic

namespace Hopfkin.Dissect.Middle

abbrev Kernel (X R : Type) := X → (X → X → R) → R

structure Cuts (X R : Type) [Mul X] [CommSemiring R] where
  cut : Kernel X R
  eps : X → R
  counitL : ∀ x (f : X → R), cut x (fun a b => eps a * f b) = f x
  counitR : ∀ x (f : X → R), cut x (fun a b => eps b * f a) = f x
  assoc : ∀ x (f : X → X → X → R),
    cut x (fun u c => cut u (fun a b => f a b c)) =
    cut x (fun a v => cut v (fun b c => f a b c))
  scale : ∀ x (r : R) (f : X → X → R), cut x (fun a b => r * f a b) = r * cut x f
  add : ∀ x (f g : X → X → R), cut x (fun a b => f a b + g a b) = cut x f + cut x g
  exchange : ∀ x y (f : X → X → X → X → R),
    cut x (fun a b => cut y (fun c d => f a b c d)) =
    cut y (fun c d => cut x (fun a b => f a b c d))
  product : ∀ x y f, cut (x*y) f =
    cut x (fun a b => cut y (fun c d => f (a*c) (b*d)))
  eps_mul : ∀ a b, eps (a*b) = eps a * eps b

variable {X R : Type} [Mul X] [CommSemiring R] (C : Cuts X R)

/-- A cut on either outside leg can be taken before marking. -/
structure Stable (D : Kernel X R) : Prop where
  scale : ∀ x (r : R) (f : X → X → R), D x (fun a b => r * f a b) = r * D x f
  left : ∀ x (f : X → X → X → R),
    D x (fun u c => C.cut u (fun a b => f a b c)) =
    C.cut x (fun a v => D v (fun b c => f a b c))
  right : ∀ x (f : X → X → X → R),
    D x (fun a v => C.cut v (fun b c => f a b c)) =
    C.cut x (fun u c => D u (fun a b => f a b c))

def mark (d : X → R) : Kernel X R :=
  fun x f => C.cut x (fun a v => C.cut v (fun b c => d b * f a c))

def core (D : Kernel X R) (x : X) : R := D x (fun a b => C.eps a * C.eps b)

theorem core_mark (d : X → R) : core C (mark C d) = d := by
  funext x
  unfold core mark
  have inner (a v : X) :
      C.cut v (fun b c => d b * (C.eps a * C.eps c)) = C.eps a * d v := by
    simp_rw [mul_left_comm (d _) (C.eps a), mul_comm (d _) (C.eps _)]
    rw [C.scale, C.counitR]
  simp_rw [inner]
  exact C.counitL x d

theorem reconstruct {D : Kernel X R} (h : Stable C D) : mark C (core C D) = D := by
  funext x f
  have mid (a v : X) :
      C.cut v (fun b c => core C D b * f a c) = D v (fun u c => C.eps u * f a c) := by
    have eq (b c : X) : core C D b * f a c =
        D b (fun u w => C.eps w * (C.eps u * f a c)) := by
      unfold core
      rw [mul_comm, ← h.scale]
      congr 1
      funext u w
      rw [mul_comm (C.eps u) (C.eps w), mul_left_comm, mul_comm (f a c)]
    simp_rw [eq]
    rw [← h.right v (fun u w c => C.eps w * (C.eps u * f a c))]
    apply congrArg (D v)
    funext u w
    exact C.counitL w (fun c => C.eps u * f a c)
  unfold mark
  simp_rw [mid]
  rw [← h.left x (fun a u c => C.eps u * f a c)]
  apply congrArg (D x)
  funext u c
  exact C.counitR u (fun a => f a c)

theorem mark_stable (d : X → R) : Stable C (mark C d) := by
  constructor
  · intro x r f
    unfold mark
    simp_rw [mul_left_comm (d _) r, C.scale]
  · intro x f
    unfold mark
    rw [← C.assoc x (fun a b v => C.cut v (fun i c => d i * f a b c))]
    simp_rw [← C.scale]
    apply congrArg (C.cut x)
    funext u v
    exact C.exchange v u (fun i c a b => d i * f a b c)
  · intro x f
    unfold mark
    rw [C.assoc x (fun a v c => C.cut v (fun i b => d i * f a b c))]
    simp_rw [← C.scale]
    apply congrArg (C.cut x)
    funext a v
    exact (C.assoc v (fun i b c => d i * f a b c)).symm

/-- Marking by the counit leaves an unmarked cut. -/
theorem mark_eps : mark C C.eps = C.cut := by
  funext x f
  apply congrArg (C.cut x)
  funext a v
  exact C.counitL v (f a)

/-- The external product of the two marked outputs, in past/future order. -/
def tensorMul (D E : Kernel X R) (x y : X) (f : X → X → R) : R :=
  D x (fun a c => E y (fun u w => f (a*u) (c*w)))

private def both (m : X → X → R) (x y : X) (f : X → X → R) : R :=
  C.cut x (fun a v => C.cut v (fun b c =>
    C.cut y (fun u z => C.cut z (fun r w => m b r * f (a*u) (c*w)))))

private theorem expand (d : X → R) (x y : X) (f : X → X → R) :
    mark C d (x*y) f = both C (fun b r => d (b*r)) x y f := by
  unfold mark both
  rw [C.product]
  apply congrArg (C.cut x)
  funext a v
  simp_rw [C.product]
  exact C.exchange y v (fun u z b c => C.cut z (fun r w => d (b*r) * f (a*u) (c*w)))

private theorem factor (d e : X → R) (x y : X) (f : X → X → R) :
    both C (fun b r => d b * e r) x y f = tensorMul (mark C d) (mark C e) x y f := by
  unfold both tensorMul mark
  apply congrArg (C.cut x)
  funext a v
  apply congrArg (C.cut v)
  funext b c
  simp_rw [mul_assoc (d b), ← C.scale (r := d b)]

private theorem both_add (m m' : X → X → R) (x y : X) (f : X → X → R) :
    both C (fun b r => m b r + m' b r) x y f = both C m x y f + both C m' x y f := by
  unfold both
  simp_rw [add_mul, C.add]

private theorem close {D E : Kernel X R} (h : Stable C D) (k : Stable C E) (x y : X) :
    tensorMul D E x y (fun a b => C.eps a * C.eps b) = core C D x * core C E y := by
  have eq (a c : X) :
      E y (fun u w => C.eps (a*u) * C.eps (c*w)) = (C.eps a * C.eps c) * core C E y := by
    unfold core
    rw [← k.scale]
    apply congrArg (E y)
    funext u w
    rw [C.eps_mul, C.eps_mul, mul_mul_mul_comm]
  unfold tensorMul
  simp_rw [eq]
  rw [mul_comm (core C D x)]
  unfold core
  rw [← h.scale]
  apply congrArg (D x)
  funext a b
  exact mul_comm _ _

/-- A stable operator can be moved through parallel composition
multiplicatively precisely when its local weight is multiplicative. -/
theorem multiplicative_iff {D : Kernel X R} (h : Stable C D) :
    (∀ x y f, D (x*y) f = tensorMul D D x y f) ↔
    ∀ x y, core C D (x*y) = core C D x * core C D y := by
  constructor
  · intro law x y
    exact (law x y _).trans (close C h h x y)
  · intro law x y f
    have e := expand C (core C D) x y f
    simp_rw [law, factor, reconstruct C h] at e
    exact e

def Leibniz (D : Kernel X R) : Prop :=
  ∀ x y f, D (x*y) f = tensorMul D C.cut x y f + tensorMul C.cut D x y f

def Infinitesimal (d : X → R) : Prop :=
  ∀ x y, d (x*y) = d x * C.eps y + C.eps x * d y

/-- The cut-relative derivations commuting with both coactions are
exactly the lifts of infinitesimal characters. -/
theorem leibniz_iff {D : Kernel X R} (h : Stable C D) :
    Leibniz C D ↔ Infinitesimal C (core C D) := by
  constructor
  · intro law x y
    have hc : Stable C C.cut := by rw [← mark_eps C]; exact mark_stable C C.eps
    have he : core C C.cut = C.eps := by rw [← mark_eps C, core_mark]
    have e := law x y (fun a b => C.eps a * C.eps b)
    rw [close C h hc, close C hc h, he] at e
    exact e
  · intro law x y f
    unfold Infinitesimal at law
    have e := expand C (core C D) x y f
    simp_rw [law, both_add, factor, reconstruct C h, mark_eps] at e
    exact e

theorem lift_derivation {d : X → R} (h : Infinitesimal C d) :
    ∃! D, Stable C D ∧ Leibniz C D ∧ core C D = d := by
  refine ⟨mark C d, ⟨mark_stable C d, ?_, core_mark C d⟩, ?_⟩
  · rw [leibniz_iff C (mark_stable C d), core_mark]; exact h
  · rintro D ⟨s,_,e⟩
    rw [← e, reconstruct C s]

/-- Apply a second mark to the residual and require the two marked
layers to touch. The middle counit removes the intervening gap. -/
def stitch (D E : Kernel X R) : Kernel X R :=
  fun x f => D x (fun a v => E v (fun b c => C.eps b * f a c))

def star (d e : X → R) (x : X) := C.cut x (fun a b => d a * e b)

/-- Adjacent marks compose by convolution, in temporal order. -/
theorem stitch_mark (d e : X → R) :
    stitch C (mark C d) (mark C e) = mark C (star C d e) := by
  funext x f
  have edge (a y : X) :
      C.cut y (fun u v => C.cut v (fun j c => e j * (C.eps u * f a c))) =
      C.cut y (fun j c => e j * f a c) := by
    simp_rw [mul_left_comm (e _) (C.eps _), C.scale]
    exact C.counitL y (fun v => C.cut v (fun j c => e j * f a c))
  unfold stitch mark star
  apply congrArg (C.cut x)
  funext a z
  simp_rw [edge, ← C.scale]
  rw [← C.assoc z (fun i j c => d i * (e j * f a c))]
  apply congrArg (C.cut z)
  funext u c
  rw [mul_comm (C.cut u _), ← C.scale]
  apply congrArg (C.cut u)
  funext i j
  rw [mul_comm (f a c), mul_assoc]

/-- Convolution inversion, in particular inversion by a Hopf antipode,
becomes an inverse for adjacent marking, with the ordinary cut as unit. -/
theorem stitch_inverse {d e : X → R} (h : star C d e = C.eps) :
    stitch C (mark C d) (mark C e) = C.cut := by
  rw [stitch_mark, h, mark_eps]

/-- Tests pulled back from a counital coalgebra quotient have these
two closure properties. No choice of basis on the quotient is needed. -/
structure Observer where
  accepts : (X → R) → Prop
  empty : accepts C.eps
  compose : ∀ {f g}, accepts f → accepts g → accepts (star C f g)

/-- A tensor can be tested on either side using the observation alone. -/
def Descends (O : Observer C) (D : Kernel X R) : Prop :=
  ∀ f g, O.accepts f → O.accepts g → O.accepts (fun x => D x (fun a b => f a * g b))

theorem probe (d f g : X → R) :
    (fun x => mark C d x (fun a b => f a * g b)) = star C f (star C d g) := by
  funext x
  unfold mark star
  apply congrArg (C.cut x)
  funext a v
  simp_rw [mul_left_comm (d _) (f a), C.scale]

theorem descends_iff (O : Observer C) {D : Kernel X R} (h : Stable C D) :
    Descends C O D ↔ O.accepts (core C D) := by
  constructor
  · intro t
    exact t C.eps C.eps O.empty O.empty
  · intro t f g hf hg
    have e := probe C (core C D) f g
    rw [reconstruct C h] at e
    rw [e]
    exact O.compose hf (O.compose t hg)

variable {I : Type}

/-- The test for a sequence of chosen middle layers, in order. -/
def word (d : I → X → R) : List I → X → R
  | [] => C.eps
  | i :: w => star C (d i) (word d w)

/-- Supporting each layer is equivalent to retaining every word test.
Taking the indices to be the permitted step widths gives the descent
criterion in the paper. -/
theorem layers_iff_words (O : Observer C) (d : I → X → R) :
    (∀ i, Descends C O (mark C (d i))) ↔ ∀ w, O.accepts (word C d w) := by
  have single (i : I) : Descends C O (mark C (d i)) ↔ O.accepts (d i) := by
    rw [descends_iff C O (mark_stable C (d i)), core_mark]
  constructor
  · intro h w
    induction w with
    | nil => exact O.empty
    | cons i w ih => exact O.compose ((single i).mp (h i)) ih
  · intro h i
    apply (single i).mpr
    have e : word C d [i] = d i := by
      funext x
      change C.cut x (fun a b => d i a * C.eps b) = d i x
      simp_rw [mul_comm (d i _)]
      exact C.counitR x (d i)
    rw [← e]
    exact h [i]

end Hopfkin.Dissect.Middle
