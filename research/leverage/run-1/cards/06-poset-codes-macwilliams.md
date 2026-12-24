# Card 06 — Poset-metric codes: Haiman's identity as a weight enumerator; MacWilliams on the weak rung

## Imported theorems
- **Brualdi–Graves–Lawrence 1995** (Discrete Math.), poset metrics: w_P(v) = |↓supp(v)|.
- **Kim–Oh 2005** (Discrete Math.?): the MacWilliams identity holds for P-weight enumerators of all
  linear codes iff P is hierarchical, i.e. an ordinal sum of antichains (a weak order). From memory;
  verify.

## Statement (definitions inline)
For q a prime power, the P-weight enumerator of the whole space F_q^E is
W_P(x) = Σ_{v} x^{|↓supp v|} = Σ_{D∈J(P)} x^{|D|}(q−1)^{|max D|}q^{|D|−|max D|} = G_P(qx, (q−1)/q),
because ↓supp v = D forces max D ⊆ supp v ⊆ D.

**Claim 1 (PROVED).** W_P(x) = f_P(1, −x, qx) = (χ_{qx} ⋆ p_{−x} ⋆ χ_1)(P), a character value. At x = 1 it
is the paper's remainder identity (Haiman's G_P(q,(q−1)/q) = q^n): **every vector of F_q^E has exactly
one down-closed support, and the remainder identity is the count of all vectors**.

**Claim 2 (imported).** For a linear code C ⊆ F_q^E, the P-weight enumerator of C determines the
P^op-weight enumerator of C^⊥ for all C iff P is a weak order: exactly the weak rung of the M1-1 ladder.

## Programming side
Read w_{P^op}(v) = |↑supp v| as the cost of incremental recomputation after changing the inputs on supp v.
Read w_P(v) as the cost of a backward slice. For a linear space of possible changes (a code), the
distribution of rebuild costs determines the distribution of slice costs on the dual space iff
the dependency order is layered with complete dependencies between consecutive layers.

## Why this goes beyond an identification — and why it mostly does not
Claim 1 is a pleasant reverse reading of the remainder identity, but it is set-level (a partition of
F_q^E by down-closed support). Claim 2 is a real theorem, but the bialgebra plays no part in it: only
the full-space enumerator is a character, and MacWilliams for general codes does not factor through Δ.
The coincidence "hierarchical = weak rung" is unexplained.

## Controls
- **C-lin.** P-weights become the "ordered" (Niederreiter–Rosenbloom–Tsfasman) weights.
- **C-anti.** Hamming weight.
- **C-N.** Not hierarchical, so MacWilliams fails (imported).
- **Shadow.** Claim 1 is set-level, so it fails the shadow test. Claim 2 is imported and unrelated to H.

## Status
Claim 1: PROVED. Claim 2: imported, not rechecked. **KILLED as ornament** for the leverage test (no
bialgebraic step), but the reverse reading of Haiman's identity is worth a footnote.

## Kill test
Applied: is there any step of Claim 2 that uses Δ? None found.

## Prior art
Not searched (killed).
