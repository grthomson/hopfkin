# Card 04 — Randomised schedulers: which laws respect fork and join

Seed 6. Status: **killed on the shadow test** (C-shadow); exact laws **checked** on the controls.

## Concurrency statement (one sentence)

Among run distributions on fork-join programs that are compatible with ; (concatenate independent runs) and
with ∥ (a run of P∥Q is a run of P and a run of Q interleaved by a law that depends only on |P| and |Q|),
only the uniform law over runs is compatible with ∥ when the interleaving is the uniform shuffle; the random
walk (uniform among enabled moves) and random priority (PCT with d = 1) are ;-compatible but bias
cross-branch orders, by exactly computable amounts.

## Algebraic step tried

1. ∥-compatibility of a law Λ with the product of H: Λ(P∥Q) = Λ(P) ⧢ Λ(Q) with the uniform shuffle, and
   ;-compatibility Λ(P;Q) = Λ(P)·Λ(Q). By induction on the SP decomposition these force Λ(P) = U(P), the
   uniform law on linear extensions, because e(P∥Q) = C(|P|+|Q|, |P|) e(P) e(Q) and e(P;Q) = e(P) e(Q).
2. The brief's question "is F_P with probabilities as weights the law of the pause at time t?" (Exp(1)
   clocks, greedy start).

## Imported theorems

- Burckhardt–Kothari–Musuvathi–Nagarakatte 2010 (PCT; probabilistic guarantee 1/(n k^{d−1})), used only to
  name RP = PCT with d = 1.
- No imported theorem does work: see the shadow.

## Results (checked, `checks/check_newt_sched.py` section (6), 4.9 s; exact rationals)

| Program | TV(RW,U) | TV(RP,U) | ∥-compatible | min Pr over depth-2 constraints, RW / RP / U |
|---|---|---|---|---|
| C-lin C3 | 0 | 0 | all | — |
| C-anti A3 | 0 | 0 | all | 1/2 / 1/2 / 1/2 |
| C-N | 3/20 | 7/30 | vacuous (connected) | 1/4 / 1/3 / 1/5 |
| C-V = A2;C1 | 0 | 0 | all | 1/2 / 1/2 / 1/2 |
| C3∥C1 | 1/4 | 1/4 | U only | 1/8 / 1/4 / 1/4 |
| C2∥C2 | 1/6 | 1/3 | U only | 1/4 / 1/3 / 1/6 |
| C4∥C1 | 7/20 | 3/10 | U only | 1/16 / 1/5 / 1/5 |

Position of the lone task in C4∥C1: RW (1/2, 1/4, 1/8, 1/16, 1/16), RP (1/2, 1/6, 1/12, 1/20, 1/5), U uniform.
In general, next to a chain C_k, the lone task is at position j with probability 2^{−j} (RW, j ≤ k),
1/(j(j+1)) (RP, j ≤ k) and 1/(k+1) (U).

**F_P with probability weights is not the time-t law (proved by hand, on C-lin C2).** With Exp(1) clocks and
greedy start, the three reachable states of C2 at time t have probabilities e^{−t}, t e^{−t} and
1 − e^{−t} − t e^{−t}. A pause monomial z·a (a active, b pending) would need a weight for "pending" that is
positive, but a single task under greedy start is never pending; and no choice of weights (α, ζ, β) gives
the factor t in t e^{−t}. So the law has no product form indexed by monomials of f_P.

## Controls

C-lin: all laws agree. C-anti: all agree (all runs symmetric). C-N: RW and RP are both biased; U is the only
law with TV 0 by definition; nothing algebraic distinguishes N. C-V: all laws agree (A2;C1 is symmetric).
Shared lock: not tested (the laws are on runs, not traces).

## Shadow test (kills the card)

Every number above follows from independence of the Exp(1) clocks (RW) or of the random priorities (RP) and
a direct recursion over enabled sets; ∥-compatibility of U is the identity e(P∥Q) = C(m+n, m) e(P) e(Q). No
step uses the coproduct, a character beyond counting, or the antipode. The brief's kill condition
("independence of the clocks proves everything by itself") is met.

## Kill test

Met (see shadow). Also: F_P-with-weights fails on C-lin, so the seed's hoped-for identity is false.

## Reverse pointer

Characters of H give multiplicative laws only for statistics that factor through ∥. Is there a *character*
of the shuffle–concatenation bialgebra (not of H) whose pull-back to SP programs is the RW law? That would be
the first algebraic handle on PCT-type bounds; nothing found here suggests one.

## Prior art

None searched (killed before Phase 4).
