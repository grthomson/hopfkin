-- P17, Δ6, A6b″(b): sets of effect logs are not a resumable interpretation. Target: finite sets of
-- logs (label lists, as hopfkin's evaluator produces them); `par` = shuffle, `seq` =
-- concatenation, `rootM r` appends `r`, a leaf fires label 0. For *every* split relation the laws
-- fail on folded values: `a ∥ (a ; b)` and `a ; (a ∥ b)` have the same set of logs
-- `{aab, aba}`, but different syntactic splits — `({a}, {ab})` (the left `a` done) occurs only in
-- the first. By `fold_split` the laws would force equal split sets. The cause is autoconcurrency:
-- a set of label sequences forgets which of two equally labelled events is concurrent with `b`.
import Hopfkin.Dissect.Fold
import Mathlib.Data.Finset.Image

namespace Hopfkin.Dissect

/-- interleavings of `x :: xs` with a log, given those of `xs` (`sh`) -/
def shuffleGo (x : Nat) (xs : List Nat) (sh : List Nat → List (List Nat)) :
    List Nat → List (List Nat)
  | [] => [x :: xs]
  | y :: ys => (sh (y :: ys)).map (x :: ·) ++ (shuffleGo x xs sh ys).map (y :: ·)

/-- all interleavings of two logs (structural, so `decide` evaluates it) -/
def shuffle : List Nat → List Nat → List (List Nat)
  | [], ys => [ys]
  | x :: xs, ys => shuffleGo x xs (shuffle xs) ys

/-- sets of logs, with any split relation -/
def logAlg (split : Finset (List Nat) → Finset (List Nat) → Finset (List Nat) → Prop) :
    ResAlg (Finset (List Nat)) where
  unit := {[]}
  leaf := {[0]}
  seqM X Y := X.biUnion fun a => Y.image (a ++ ·)
  parM X Y := X.biUnion fun a => Y.biUnion fun b => (shuffle a b).toFinset
  rootM r X := X.image (· ++ [r])
  split := split

/-- `a ∥ (a ; b)` -/
abbrev t₁ : SP := .par .I (.rule 1 .I)
/-- `a ; (a ∥ b)` -/
abbrev t₂ : SP := .seq .I (.par .I (.rule 1 .K))

def s₁ : Shape t₁ := ((), ())
def s₂ : Shape t₂ := ((), ((), ()))

abbrev logAlg₀ := logAlg fun _ _ _ => True

/-- the fold does not see the split relation -/
theorem fold_logAlg (S) (u : SPTerm) : u.fold (logAlg S) = u.fold logAlg₀ := by
  induction u <;> simp only [SPTerm.fold, *] <;> rfl

theorem spl_logAlg (S) (t : SP) (s : Shape t) (d p) :
    Spl (logAlg S) t s d p ↔ Spl logAlg₀ t s d p := by
  simp only [Spl, fold_logAlg S]

/-- the two terms have the same set of logs -/
theorem logs_equal : den logAlg₀ t₁ s₁ = den logAlg₀ t₂ s₂ := by decide

/-- `({a}, {ab})` is a syntactic split of `t₁` -/
theorem spl₁ : Spl logAlg₀ t₁ s₁ {[0]} {[0, 1]} :=
  ⟨⟨fun x => decide (x = .inl ()), by decide⟩, by decide, by decide⟩

/-- … but not of `t₂` -/
theorem not_spl₂ : ¬ Spl logAlg₀ t₂ s₂ {[0]} {[0, 1]} := by
  unfold Spl; decide

/-- **no split relation makes sets of logs a resumable interpretation**: the laws fail on
folded values -/
theorem logs_not_resumable (S) : ¬ Laws (logAlg S) (Img (logAlg S)) := fun hA => by
  have h₁ := (fold_split hA t₁ s₁ _ _).2 ((spl_logAlg S _ _ _ _).2 spl₁)
  rw [show den (logAlg S) t₁ s₁ = den (logAlg S) t₂ s₂ by
    simp only [den, fold_logAlg S]; exact logs_equal] at h₁
  exact not_spl₂ ((spl_logAlg S _ _ _ _).1 ((fold_split hA t₂ s₂ _ _).1 h₁))

end Hopfkin.Dissect
