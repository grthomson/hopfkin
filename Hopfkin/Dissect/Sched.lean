-- P17, Δ8 1(b): scheduler independence. Before this file no Lean theorem stated it: the cell
-- machine (`Machine.lean`) carries no values, and Haskell's `pcata = cata` check was the only
-- evidence. Here a *value machine* evaluates a term with partial results in place. A step either
-- evaluates an enabled leaf, completes a node whose children are values, or acts inside a child.
-- The children of `par` both act (either may move: the scheduler's choice). `seq` acts on its right
-- child only once its left child is a value (q's positions wait for all of p's). `rule r` completes
-- only after its premises are values (the root comes after its premises).
-- Results:
--   * `step_den`, `run_fold`: every step keeps `⟦·⟧`, so every run from `ofTerm u` that reaches a
--     value reaches `u.fold A`, whatever enabled step was chosen at each point;
--   * `progress`, `step_size`: a non-value always has a step, and every step lowers the size, so
--     every maximal run is complete and finite (`complete_run`).
-- No law of `A` is used: scheduler independence holds for every interpretation, because the
-- machine is compositional. The laws are needed for checkpoints (splitting), not for scheduling.
import Hopfkin.Dissect.Fold
import Mathlib.Logic.Relation

namespace Hopfkin.Dissect

universe u
variable {M : Type u} (A : ResAlg M)

/-- terms with values in place -/
inductive VT (M : Type u) where
  | val (v : M)
  | leaf
  | seq (a b : VT M)
  | par (a b : VT M)
  | rule (r : Nat) (a : VT M)

namespace VT

/-- the initial state: nothing evaluated (`nil` is already its value) -/
def ofTerm : SPTerm → VT M
  | .nil => .val A.unit
  | .leaf => .leaf
  | .seq a b => .seq (ofTerm a) (ofTerm b)
  | .par a b => .par (ofTerm a) (ofTerm b)
  | .rule r a => .rule r (ofTerm a)

/-- the value a state stands for -/
def den : VT M → M
  | .val v => v
  | .leaf => A.leaf
  | .seq a b => A.seqM (den a) (den b)
  | .par a b => A.parM (den a) (den b)
  | .rule r a => A.rootM r (den a)

/-- one step under any scheduler -/
inductive Step : VT M → VT M → Prop
  | leaf : Step .leaf (.val A.leaf)
  | seqV (x y : M) : Step (.seq (.val x) (.val y)) (.val (A.seqM x y))
  | parV (x y : M) : Step (.par (.val x) (.val y)) (.val (A.parM x y))
  | ruleV (r : Nat) (x : M) : Step (.rule r (.val x)) (.val (A.rootM r x))
  | seqL {a a' : VT M} (b : VT M) : Step a a' → Step (.seq a b) (.seq a' b)
  | seqR (x : M) {b b' : VT M} : Step b b' → Step (.seq (.val x) b) (.seq (.val x) b')
  | parL {a a' : VT M} (b : VT M) : Step a a' → Step (.par a b) (.par a' b)
  | parR (a : VT M) {b b' : VT M} : Step b b' → Step (.par a b) (.par a b')
  | ruleIn (r : Nat) {a a' : VT M} : Step a a' → Step (.rule r a) (.rule r a')

theorem den_ofTerm (u : SPTerm) : den A (ofTerm A u) = u.fold A := by
  induction u <;> simp only [ofTerm, den, SPTerm.fold, *]

/-- every step keeps the denotation -/
theorem step_den {x y : VT M} (h : Step A x y) : den A x = den A y := by
  induction h <;> simp only [den, *]

/-- **scheduler independence**: every run from the initial state that reaches a value reaches the
fold, whichever enabled step was taken at each point -/
theorem run_fold {u : SPTerm} {v : M} (h : Relation.ReflTransGen (Step A) (ofTerm A u) (.val v)) :
    v = u.fold A := by
  have : ∀ {x y}, Relation.ReflTransGen (Step A) x y → den A x = den A y := fun h => by
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (step_den A hs)
  exact (this h).symm.trans (den_ofTerm A u)

/-- **progress**: a state that is not a value can step -/
theorem progress : ∀ x : VT M, (∃ v, x = .val v) ∨ ∃ y, Step A x y
  | .val v => .inl ⟨v, rfl⟩
  | .leaf => .inr ⟨_, .leaf⟩
  | .seq a b => .inr <| by
    rcases progress a with ⟨x, rfl⟩ | ⟨a', h⟩
    · rcases progress b with ⟨y, rfl⟩ | ⟨b', h⟩
      exacts [⟨_, .seqV x y⟩, ⟨_, .seqR x h⟩]
    · exact ⟨_, .seqL b h⟩
  | .par a b => .inr <| by
    rcases progress a with ⟨x, rfl⟩ | ⟨a', h⟩
    · rcases progress b with ⟨y, rfl⟩ | ⟨b', h⟩
      exacts [⟨_, .parV x y⟩, ⟨_, .parR _ h⟩]
    · exact ⟨_, .parL b h⟩
  | .rule r a => .inr <| by
    rcases progress a with ⟨x, rfl⟩ | ⟨a', h⟩
    exacts [⟨_, .ruleV r x⟩, ⟨_, .ruleIn r h⟩]

/-- the number of unevaluated nodes -/
def size : VT M → Nat
  | .val _ => 0
  | .leaf => 1
  | .seq a b => size a + size b + 1
  | .par a b => size a + size b + 1
  | .rule _ a => size a + 1

/-- every step lowers the size, so every run is finite -/
theorem step_size {x y : VT M} (h : Step A x y) : size y < size x := by
  induction h <;> simp only [size] at * <;> omega

/-- **every maximal run is complete and yields the fold**: a run from the initial state to a state
with no further step ends in the value `u.fold A` -/
theorem complete_run {u : SPTerm} {x : VT M} (h : Relation.ReflTransGen (Step A) (ofTerm A u) x)
    (hx : ∀ y, ¬ Step A x y) : x = .val (u.fold A) := by
  rcases progress A x with ⟨v, rfl⟩ | ⟨y, hy⟩
  · rw [run_fold A h]
  · exact (hx y hy).elim

end VT

end Hopfkin.Dissect
