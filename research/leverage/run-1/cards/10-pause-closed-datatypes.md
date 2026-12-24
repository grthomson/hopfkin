# Card 10 — Pause-closed datatypes (Foissy's Dyson–Schwinger classification)

## Imported theorems
- **Foissy 2008/2010**: classification of combinatorial Dyson–Schwinger equations X = B₊(f(X)) in H_CK whose
  solution generates a Hopf subalgebra. The answer is f(h) = (1−αβh)^{−1/β} (β ≠ 0) or e^{αh}, up to the trivial
  case. Stated from memory; verify which paper (Adv. Math. 2008, planar trees; Adv. Math. 2010,
  decorated rooted trees) gives the commutative one-equation case.
- **Connes–Kreimer universal property** (in the paper): H_CK → H, trees as orders with roots maximal.

## Statement (definitions inline)
A datatype T = μX.Σ_k p_k X^k (p_k constructors of arity k, ordered children) gives
x_n = Σ_{values v of size n} Ord(v) ∈ H, where Ord(v) is v's node-per-task order (children before
parent). Its arity series is f(h) = Σ p_k h^k. Here x_n is the degree-n part of the solution of the
Dyson–Schwinger equation X = B₊(f(X)) pushed into H.

**Claim (PROVED by transfer, if Foissy is read correctly).** The span of products of the x_n is closed
under the cut coproduct Δ iff f is of the form above. Then Δ(x_n) = Σ_k Y_{n,k}(x) ⊗ x_k.
- Pause-closed: lists (1+h), binary trees with optional children ((1+h)²), k-ary with optional
  children ((1+h)^k), rose trees (1/(1−h)).
- Not pause-closed: Leaf | Node T T counted with leaves as tasks (1+h²), and planar trees of arity ≤ 3
  (1+h+h²+h³).

## Programming side
Pause a uniformly random value of size n at a uniformly random checkpoint. For pause-closed datatypes,
the pending part (which contains the root), conditioned on its size k, is a uniformly random value of the
same datatype, independent of the finished forest. For other datatypes this fails. It can fail even when
the class of shapes is closed under pruning, as for arity ≤ 3: the residual shape is in the class, but the
multiplicities are wrong.

## Why this goes beyond an identification
Shape closure under pruning is set-level and necessary. Foissy's classification is the linear criterion
that separates "closed" from "uniformly closed": the arity-≤3 example passes the first and fails the second.

## Controls
- **C-lin.** Lists: x_n = C_n, and Δ(C_n) = Σ_k C_k ⊗ C_{n−k}. Pause-closed; this is McBride's setting.
- **C-anti.** Not a tree datatype (forests appear only as finished parts).
- **C-N.** **Fails the control**: tree datatypes never produce N, so the claim is vacuous there. Extending
  to constructors whose children have a dependency order P_s (the paper's general shapes, e.g. a 4-ary
  constructor with N-ordered children) is OPEN and would make it nontrivial.
- **Shadow.** Hopf-subalgebra closure with coefficients is linear, so it passes. Shape closure is its
  shadow, and that shadow is strictly weaker.

## Status
Transfer: PROVED, because the CK → H map is an injective Hopf morphism and closure is checked in H_CK.
Foissy's statement: not rechecked. The fold orders K_t (starts and finishes) are **not** of this form:
B₊∘B₊ is not a 1-cocycle, since ΔB₊B₊x has the extra term B₊x ⊗ C_1. So the result is about node-per-task
trees, not the paper's fold. **Survives weakly**; it fails control C-N.

## Kill test
A pause-closed f outside Foissy's family (would mean a misreading), or a proof that the extension to
P_s-ordered children is trivially empty.

## Prior art
Kock 2016 (in refs) connects Dyson–Schwinger equations with inductive datatypes. Not re-searched;
expected "partly known".
