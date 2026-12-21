/- The image of the profile tests, in the coefficient convention of MiddleLayer.
Vectors are finite formal linear combinations of basis elements. -/
import Hopfkin.Dissect.MiddleLayer
import Hopfkin.Dissect.CheckpointMaps

namespace Hopfkin.Dissect.Middle
variable {X R I : Type} [Mul X] [CommSemiring R] (C : Cuts X R) (p : I → X → R)

theorem star_assoc (f g h : X → R) :
    star C (star C f g) h = star C f (star C g h) := by
  funext x
  unfold star
  simp_rw [mul_comm (C.cut _ _ ) (h _), ← C.scale]
  rw [C.assoc]
  congr 1
  funext a v
  simp_rw [mul_left_comm (h _) (f _), mul_comm (h _) (g _)]

theorem deconcat (u v : List I) :
    word C p (u ++ v) = star C (word C p u) (word C p v) := by
  induction u with
  | nil => exact funext fun x => (C.counitL x (word C p v)).symm
  | cons i u ih => rw [List.cons_append, word, word, ih, star_assoc]

/-- Every admissible alphabet, including all positive widths. The empty
word evaluates at the counit. This observer lists generating tests. -/
def profiles : Observer C where
  accepts f := ∃ w, word C p w = f
  empty := ⟨[],rfl⟩
  compose := by
    rintro f g ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u ++ v,deconcat C p u v⟩

def evalVec (f : X → R) : List (R × X) → R
  | [] => 0
  | (r,x) :: xs => r * f x + evalVec f xs

def summary (v : List (R × X)) (w : List I) := evalVec (word C p w) v

def agrees (O : Observer C) (v w : List (R × X)) :=
  ∀ f, O.accepts f → evalVec f v = evalVec f w

theorem image_iff (v w : List (R × X)) :
    agrees C (profiles C p) v w ↔ summary C p v = summary C p w := by
  constructor
  · intro h; exact funext fun u => h _ ⟨u,rfl⟩
  · rintro h f ⟨u,rfl⟩; exact congrFun h u

theorem least (O : Observer C) (h : ∀ i, Descends C O (mark C (p i)))
    {v w : List (R × X)} (e : agrees C O v w) : summary C p v = summary C p w :=
  funext fun u => e _ ((layers_iff_words C O p).mp h u)

theorem exists_profile : ∀ i, Descends C (profiles C p) (mark C (p i)) :=
  (layers_iff_words C _ p).mpr fun w => ⟨w,rfl⟩

/-- A coalgebra quotient specified by its zero vectors. Closure is precisely
what applying the quotient coproduct to a kernel vector provides. -/
structure NullSpace where
  zero : List (R × X) → Prop
  counit : ∀ v, zero v → evalVec C.eps v = 0
  tensor : ∀ f g, (∀ v, zero v → evalVec f v = 0) →
    (∀ v, zero v → evalVec g v = 0) → ∀ v, zero v → evalVec (star C f g) v = 0

def annihilator (K : NullSpace C) : Observer C where
  accepts f := ∀ v, K.zero v → evalVec f v = 0
  empty := K.counit
  compose := K.tensor _ _

theorem descent (K : NullSpace C) (d : X → R) :
    Descends C (annihilator C K) (mark C d) ↔ ∀ v, K.zero v → evalVec d v = 0 := by
  rw [descends_iff C _ (mark_stable C d), core_mark]
  rfl

theorem kernel_inclusion (K : NullSpace C)
    (h : ∀ i, Descends C (annihilator C K) (mark C (p i))) {v} (hv : K.zero v) :
    ∀ w, summary C p v w = 0 :=
  fun w => (layers_iff_words C _ p).mp h w v hv

variable {S T : Type}

/-- Transposed action on predicates. Reading an i-round followed by a
j-round tests the i-successors first. -/
structure Action (S : Type) where
  act : (X → R) → (S → R) → S → R
  idle : ∀ k, act C.eps k = k
  cut : ∀ f g k, act (star C f g) k = act f (act g k)

theorem moves_iff (M : Action C S) (N : Action C T) (F : S → T) :
    (∀ w, CheckpointMaps.Intertwines F (M.act (word C p w)) (N.act (word C p w))) ↔
    ∀ i, CheckpointMaps.Intertwines F (M.act (p i)) (N.act (p i)) := by
  constructor
  · intro h i k
    have e := h [i] k
    simp only [word,M.cut,N.cut,M.idle,N.idle] at e
    exact e
  · intro h w
    induction w with
    | nil => intro k; rw [word,M.idle,N.idle]
    | cons i w ih =>
      intro k
      rw [word,M.cut,N.cut,ih k,h i]

end Hopfkin.Dissect.Middle
