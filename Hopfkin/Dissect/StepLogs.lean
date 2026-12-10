-- P17, Δ8b(a): sets of *step* logs are not a resumable interpretation either. A step is the
-- multiset of labels fired together, kept as a sorted list. A step log is a list of steps. `par` is
-- the synchronous shuffle: interleave, or merge two steps into one. `seq` concatenates, `rootM r`
-- appends the step `[r]`, and a leaf fires the step `[0]`. Steps see more than interleavings:
-- `a ∥ (a ; b)` and `a ; (a ∥ b)` are now told apart. They still fail on autoconcurrency:
--   t₁ = (a;a) ∥ (a;a) ∥ (a;a)   and   t₂ = (a;a) ∥ ((a∥a) ; (a∥a))
-- have the same set of step logs (`steps_equal`). One bottom `a` of `(a∥a);(a∥a)` done leaves
-- `(a;a) ∥ (a;(a∥a))` pending, which has two minimal events. Every one-event split of `t₁` leaves
-- three, so that split occurs in `t₂` only (`stepSpl₂`, `not_stepSpl₁`). By `fold_split`, no split
-- relation satisfies the laws (`steps_not_resumable`). Python reports 10 split images for `t₁` and
-- 15 for `t₂`; only the one witness is checked here.
import Hopfkin.Dissect.Fold
import Mathlib.Data.Finset.Image

namespace Hopfkin.Dissect

/-- merge two sorted lists (structural, so `decide` evaluates it) -/
def mergeGo (x : Nat) (xs : List Nat) (m : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys => if x ≤ y then x :: m (y :: ys) else y :: mergeGo x xs m ys

def mergeS : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeGo x xs (mergeS xs) ys

/-- synchronous shuffles of `x :: xs` with a log, given those of `xs` (`sh`) -/
def sshufGo (x : List Nat) (xs : List (List Nat)) (sh : List (List Nat) → List (List (List Nat))) :
    List (List Nat) → List (List (List Nat))
  | [] => [x :: xs]
  | y :: ys => (sh (y :: ys)).map (x :: ·) ++ (sshufGo x xs sh ys).map (y :: ·) ++
      (sh ys).map (mergeS x y :: ·)

/-- all synchronous shuffles of two step logs -/
def sshuf : List (List Nat) → List (List Nat) → List (List (List Nat))
  | [], ys => [ys]
  | x :: xs, ys => sshufGo x xs (sshuf xs) ys

/-- sets of step logs, with any split relation -/
def stepAlg (split : Finset (List (List Nat)) → Finset (List (List Nat)) →
    Finset (List (List Nat)) → Prop) : ResAlg (Finset (List (List Nat))) where
  unit := {[]}
  leaf := {[[0]]}
  seqM X Y := X.biUnion fun a => Y.image (a ++ ·)
  parM X Y := X.biUnion fun a => Y.biUnion fun b => (sshuf a b).toFinset
  rootM r X := X.image (· ++ [[r]])
  split := split

abbrev stepAlg₀ := stepAlg fun _ _ _ => True

/-- `a ; a` -/
abbrev ch : SP := .seq .I .I
/-- `(a;a) ∥ (a;a) ∥ (a;a)` -/
abbrev st₁ : SP := .par ch (.par ch ch)
/-- `(a;a) ∥ ((a∥a) ; (a∥a))` -/
abbrev st₂ : SP := .par ch (.seq (.par .I .I) (.par .I .I))

def ss₁ : Shape st₁ := (((), ()), (((), ()), ((), ())))
def ss₂ : Shape st₂ := (((), ()), (((), ()), ((), ())))

theorem fold_stepAlg (S) (u : SPTerm) : u.fold (stepAlg S) = u.fold stepAlg₀ := by
  induction u <;> simp only [SPTerm.fold, *] <;> rfl

theorem spl_stepAlg (S) (t : SP) (s : Shape t) (d p) :
    Spl (stepAlg S) t s d p ↔ Spl stepAlg₀ t s d p := by
  simp only [Spl, fold_stepAlg S]

/-- the two terms have the same set of step logs -/
theorem steps_equal : den stepAlg₀ st₁ ss₁ = den stepAlg₀ st₂ ss₂ := by decide

/-- one bottom `a` of `(a∥a);(a∥a)` done -/
def D₂ : Pos st₂ ss₂ → Bool := fun x => decide (x = .inr (.inl (.inl ())))

/-- what is left: `(a;a) ∥ (a;(a∥a))` -/
def pend₂ : Finset (List (List Nat)) := (restrict st₂ ss₂ fun x => !D₂ x).fold stepAlg₀

theorem stepSpl₂ : Spl stepAlg₀ st₂ ss₂ {[[0]]} pend₂ :=
  ⟨⟨D₂, by decide⟩, by decide, rfl⟩

theorem not_stepSpl₁ : ¬ Spl stepAlg₀ st₁ ss₁ {[[0]]} pend₂ := by
  unfold Spl; decide

/-- **no split relation makes sets of step logs a resumable interpretation** -/
theorem steps_not_resumable (S) : ¬ Laws (stepAlg S) (Img (stepAlg S)) := fun hA => by
  have h₂ := (fold_split hA st₂ ss₂ _ _).2 ((spl_stepAlg S _ _ _ _).2 stepSpl₂)
  rw [show den (stepAlg S) st₂ ss₂ = den (stepAlg S) st₁ ss₁ by
    simp only [den, fold_stepAlg S]; exact steps_equal.symm] at h₂
  exact not_stepSpl₁ ((spl_stepAlg S _ _ _ _).1 ((fold_split hA st₁ ss₁ _ _).1 h₂))

end Hopfkin.Dissect
