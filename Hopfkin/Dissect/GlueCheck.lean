-- P17, Δ8 item 6(d): a correction to the lattice view. The configuration lattice J(p ; q) is the
-- *gluing* of J(p) and J(q): the top of J(p) is identified with the bottom of J(q) (in general:
-- `configSeq` / `configSeqLRT`, the Loday–Ronco law). It is not Stanley's star product `P ∗ Q`,
-- which deletes the glue point (so it has one element fewer). With `C₃` the 3-element chain,
-- gluing(P, Q) = P ∗ C₃ ∗ Q. Then Ehrenborg–Readdy's Leibniz rule for `∗` with the interior
-- coproduct Δ̄P = Σ_{0̂<x<1̂} [0̂,x] ⊗ [x,1̂] gives
--     Δ̄(gluing P Q) = Δ̄P · Q + P ⊗ Q + P · Δ̄Q,
-- where `P ⊗ Q` is the term at the glue point (p done, q pending): our seq law.
-- Attribution: Foissy–Malvenuto–Patras, Thm 19 (primary); Ehrenborg–Readdy via this derivation.
--
-- Everything below is a `decide` check on the test types I, I;I, I∥I (all 9 ordered pairs).
-- Finite bounded posets are coded as `(n, ≤)` on `0..n-1`, bottom `0`, top `n-1`; J of an order
-- on `0..k-1` lists its down-closed bitmasks in increasing order.
import Mathlib.Data.Nat.Bitwise

namespace Hopfkin.Dissect.GlueCheck

/-- a finite poset on `0..n-1`, as a reflexive relation -/
structure FP where
  n : Nat
  le : Nat → Nat → Bool

def FP.eqb (P Q : FP) : Bool :=
  P.n == Q.n && (List.range P.n).all fun i => (List.range P.n).all fun j => P.le i j == Q.le i j

/-- the configuration lattice of a strict order on `0..k-1` -/
def J (k : Nat) (lt : Nat → Nat → Bool) : FP :=
  let L := (List.range (2 ^ k)).filter fun m => (List.range k).all fun x => (List.range k).all
    fun y => !(lt x y && m.testBit y) || m.testBit x
  ⟨L.length, fun i j => (L.getD i 0 &&& L.getD j 0) == L.getD i 0⟩

/-- the ordinal sum of two strict orders -/
def seqO (k₁ : Nat) (l₁ l₂ : Nat → Nat → Bool) : Nat → Nat → Bool := fun i j =>
  if i < k₁ ∧ j < k₁ then l₁ i j else if k₁ ≤ i ∧ k₁ ≤ j then l₂ (i - k₁) (j - k₁) else i < k₁

/-- the test types: I, I;I, I∥I -/
def tests : List (Nat × (Nat → Nat → Bool)) :=
  [(1, fun _ _ => false), (2, fun i j => i == 0 && j == 1), (2, fun _ _ => false)]

/-- gluing: the top of `P` is the bottom of `Q` -/
def glue (P Q : FP) : FP :=
  ⟨P.n + Q.n - 1, fun i j =>
    if i < P.n ∧ j < P.n then P.le i j
    else if P.n - 1 ≤ i ∧ P.n - 1 ≤ j then Q.le (i - (P.n - 1)) (j - (P.n - 1)) else i < P.n⟩

/-- Stanley's star product: delete the top of `P` and the bottom of `Q`, then ordinal sum -/
def star (P Q : FP) : FP :=
  ⟨P.n - 1 + (Q.n - 1), fun i j =>
    if i < P.n - 1 ∧ j < P.n - 1 then P.le i j
    else if P.n - 1 ≤ i ∧ P.n - 1 ≤ j then Q.le (i - (P.n - 1) + 1) (j - (P.n - 1) + 1)
    else i < P.n - 1⟩

def C₃ : FP := ⟨3, fun i j => i ≤ j⟩

/-- the interval `[x, y]`, reindexed in increasing order -/
def interval (P : FP) (x y : Nat) : FP :=
  let L := (List.range P.n).filter fun z => P.le x z && P.le z y
  ⟨L.length, fun i j => P.le (L.getD i 0) (L.getD j 0)⟩

/-- the interior coproduct, as a list of tensors -/
def cop (P : FP) : List (FP × FP) :=
  ((List.range P.n).filter fun x => 0 < x && x + 1 < P.n).map fun x =>
    (interval P 0 x, interval P x (P.n - 1))

def pairsEq : List (FP × FP) → List (FP × FP) → Bool
  | [], [] => true
  | a :: as, b :: bs => a.1.eqb b.1 && a.2.eqb b.2 && pairsEq as bs
  | _, _ => false

/-- the test lattices J(I), J(I;I), J(I∥I) -/
def lats : List FP := tests.map fun t => J t.1 t.2

/-- non-vacuity: the test lattices have 2, 3, 4 elements, and J((I∥I);(I∥I)) has 7 -/
theorem lats_sizes : lats.map FP.n = [2, 3, 4] ∧ (J 4 (seqO 2 (fun _ _ => false) fun _ _ => false)).n = 7 := by
  decide

/-- J(p ; q) is the gluing of J(p) and J(q) -/
theorem J_seq_glue : (tests.all fun p => tests.all fun q =>
    (J (p.1 + q.1) (seqO p.1 p.2 q.2)).eqb (glue (J p.1 p.2) (J q.1 q.2))) = true := by decide

/-- the star product has one element fewer: it deletes the glue point -/
theorem star_drops_glue : (lats.all fun P => lats.all fun Q =>
    (star P Q).n + 1 == (glue P Q).n) = true := by decide

/-- gluing(P, Q) = P ∗ C₃ ∗ Q -/
theorem glue_eq_star : (lats.all fun P => lats.all fun Q =>
    (glue P Q).eqb (star (star P C₃) Q)) = true := by decide

/-- the Leibniz rule: Δ̄(gluing P Q) = Δ̄P · Q + P ⊗ Q + P · Δ̄Q -/
theorem leibniz : (lats.all fun P => lats.all fun Q =>
    pairsEq (cop (glue P Q))
      ((cop P).map (fun a => (a.1, glue a.2 Q)) ++ [(P, Q)] ++ (cop Q).map fun b => (glue P b.1, b.2)))
    = true := by decide

end Hopfkin.Dissect.GlueCheck
