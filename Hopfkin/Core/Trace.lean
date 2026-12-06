-- Event order: Mazurkiewicz traces of effect logs over an independence relation on labels.
-- A partial run is consistent with a rerun iff its events form a downset of the rerun's
-- trace: they can be fired first, the rest commuting past them.
import Mathlib.Logic.Relation
import Mathlib.Data.List.Perm.Basic

namespace Hopfkin

/-- one swap of adjacent independent events -/
inductive TraceStep (I : Nat → Nat → Bool) : List Nat → List Nat → Prop
  | swap (p s : List Nat) (a b : Nat) :
      I a b = true → TraceStep I (p ++ a :: b :: s) (p ++ b :: a :: s)

/-- Mazurkiewicz equivalence: logs equal up to commuting adjacent independent events -/
def TraceEq (I : Nat → Nat → Bool) : List Nat → List Nat → Prop :=
  Relation.ReflTransGen (TraceStep I)

/-- `p` is a downset (prefix) of the trace of `l`: `p`'s events can come first -/
def IsDownset (I : Nat → Nat → Bool) (p l : List Nat) : Prop := ∃ s, TraceEq I (p ++ s) l

/-! ### Basic facts -/

theorem TraceEq.refl' (I : Nat → Nat → Bool) (l : List Nat) : TraceEq I l l :=
  Relation.ReflTransGen.refl

theorem TraceEq.trans' {I : Nat → Nat → Bool} {a b c : List Nat}
    (h₁ : TraceEq I a b) (h₂ : TraceEq I b c) : TraceEq I a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem TraceStep.symm {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a) {l l' : List Nat}
    (h : TraceStep I l l') : TraceStep I l' l := by
  cases h with
  | swap p s a b hab => exact TraceStep.swap p s b a (by rw [hI]; exact hab)

theorem TraceEq.symm' {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a) {l l' : List Nat}
    (h : TraceEq I l l') : TraceEq I l' l :=
  Relation.ReflTransGen.symmetric (fun _ _ hs => hs.symm hI) h

/-- trace equivalence refines permutation: traces are multisets with extra order -/
theorem TraceEq.perm {I : Nat → Nat → Bool} {l l' : List Nat} (h : TraceEq I l l') :
    List.Perm l l' := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hs ih =>
    cases hs with
    | swap p s a b _ => exact ih.trans (List.Perm.append_left p (List.Perm.swap b a s))

theorem TraceStep.append_left {I : Nat → Nat → Bool} (q : List Nat) {l l' : List Nat}
    (h : TraceStep I l l') : TraceStep I (q ++ l) (q ++ l') := by
  cases h with
  | swap p s a b hab => simpa [List.append_assoc] using TraceStep.swap (q ++ p) s a b hab

theorem TraceStep.append_right {I : Nat → Nat → Bool} (q : List Nat) {l l' : List Nat}
    (h : TraceStep I l l') : TraceStep I (l ++ q) (l' ++ q) := by
  cases h with
  | swap p s a b hab => simpa [List.append_assoc] using TraceStep.swap p (s ++ q) a b hab

theorem TraceEq.append {I : Nat → Nat → Bool} {a a' b b' : List Nat}
    (ha : TraceEq I a a') (hb : TraceEq I b b') : TraceEq I (a ++ b) (a' ++ b') := by
  have h1 : TraceEq I (a ++ b) (a' ++ b) :=
    Relation.ReflTransGen.lift (· ++ b) (fun _ _ h => h.append_right b) ha
  have h2 : TraceEq I (a' ++ b) (a' ++ b') :=
    Relation.ReflTransGen.lift (a' ++ ·) (fun _ _ h => h.append_left a') hb
  exact h1.trans h2

/-- with total independence, trace equivalence is exactly permutation (multisets) -/
theorem TraceEq.of_perm {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = true) {l l' : List Nat}
    (h : List.Perm l l') : TraceEq I l l' := by
  induction h with
  | nil => exact TraceEq.refl' I []
  | cons x _ ih => simpa using TraceEq.append (TraceEq.refl' I [x]) ih
  | swap x y l =>
    exact Relation.ReflTransGen.single (by simpa using TraceStep.swap [] l y x (hI y x))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- a partial run's log followed by the resume log, if trace-equivalent to the rerun log,
makes the partial log a downset of the rerun -/
theorem isDownset_of_traceEq {I : Nat → Nat → Bool} {p r l : List Nat}
    (h : TraceEq I (p ++ r) l) : IsDownset I p l := ⟨r, h⟩

end Hopfkin
