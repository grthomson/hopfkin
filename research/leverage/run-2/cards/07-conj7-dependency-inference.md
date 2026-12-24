# Card 07 — Type-directed dependency inference (run 1's Conjecture 7), extended to n = 11

Seed 3. Status: Conjecture 7 **checked** for all connected SP orders with n = 11 (exact certificate); the
consequence below is **proved, with the lemma certified by computer** (branches of size ≤ 11). Conjecture 7
itself remains **conjectured**.

**Known ground (supplied by the coordinator; nothing here is new).** For every finite order, f_P is
equivalent to the greedoid Tutte polynomial of the antimatroid of down-sets (run-1 card 01 found the same
identification). That it distinguishes series-parallel posets is a conjecture of Gordon and McMahon. Gordon
(Discrete Math. 158, 1996, "Series-parallel posets and the Tutte polynomial") proved it for a subclass.
Luo–Wu–Lai (arXiv:2609.27524, Sept 2026, "On the Tutte polynomial of series-parallel posets") prove it when all
components of parallel compositions have irreducible polynomials, which is run-1 Theorem 4 in their language,
and call the general case open. George–Yeats (arXiv:2511.14924, Nov 2025, "The generalized interval polynomial
of a poset") give a finer polynomial, counting up-sets, down-sets and their intersections, that distinguishes
all series-parallel posets. Abstracts of all three arXiv/Gordon items were checked in Phase 4; the
irreducibility condition in Luo–Wu–Lai is as stated by the coordinator and was not seen in the abstract.
What this card adds is only computational: the irreducibility lemma, which is the open piece, holds for every
connected SP order with n = 11.

## Concurrency statement (one sentence)

The census of checkpoint states of a fork-join program, that is, how many saved states have k tasks finished
and j tasks running, determines the program's dependency graph up to renaming whenever each parallel branch
has at most 11 tasks or a single entry or exit task; equivalently (prop:typeorder) the type of saved states
F_P determines P on that class.

## Algebraic step

- Rules table: f_{P∥Q} = f_P · f_Q (∥ is the product of H and f is a character), and the series-cut formula
  for ;.
- Unique factorisation in ℚ[q,t] after the substitution g_P(q,t) (run-1 `sp-injectivity.md`, Lemmas 1–2,
  Theorem 4): a disconnected program's polynomial factors as the product over its components, so factoring
  g recovers the components *provided each component's g is irreducible*. Conjecture 7 is that irreducibility.
- Without the product rule there is no reduction to components; without irreducibility the factorisation is
  ambiguous, and N shows it can be (g_N = g_{C3} · g_{C1}, f_N = f_{C3∥C1}).

## Imported theorems

- Eisenstein's criterion (1850) at the prime t of ℤ[t]: the unique-entry case (run-1 Lemma 3).
- Unique factorisation in polynomial rings (Gauss): Theorem 4's disconnected case.
- Gordon–McMahon 1989 (greedoid Tutte polynomial distinguishes rooted trees), recovered as the rooted-forest
  case (run 1).

## New evidence (this run)

`checks/check_conj7_n11.py 11` (reuses run-1 `check_irreducible.certify` and `g_from_f`; SP generation 41.9 s,
certification 323.1 s, total 5 min 26 s): n = 11, 135,292 SP orders, of which 83,950 are connected; **all
83,950 certified irreducible, 0 uncertified**. The certificate is exact: specialise t, factor modulo primes by
distinct degrees, and intersect the possible factor degrees; no degree 1..n−1 survives.

Consequence (run-1 Theorem 4 = the Luo–Wu–Lai reduction, with 𝒞 = connected SP orders of size ≤ 11,
together with Lemma 3): g, hence f and the state type, is injective on SP orders whose parallel branches have
at most 11 tasks, or a single entry or a single exit task. This extends run-1 Corollary 6 from 10 to 11. The
reduction is known; only the bound 11 is from this run.

## Controls

| Control | Result |
|---|---|
| C-lin C_n | unique minimum, Eisenstein applies: irreducible |
| C-anti A_n | disconnected: g = g_{C1}^n, recovered by factoring |
| C-N | **nontrivial**: N is connected but has no series cut, g_N is reducible and f_N = f_{C3∥C1}; the certificate correctly fails on N, and the census cannot tell N from C3∥C1. The theorem is sharp at the SP boundary. |
| C-V = A2;C1 | unique maximum: irreducible by the opposite-order case |
| Lock | not applicable (f ignores conflicts) |

## Shadow test

Survives. The proof factors a polynomial: with only the set of states (no product, no polynomial ring) there
is no factorisation to invert, and the argument does not exist.

## Kill test

A connected SP order (or any order with a series cut) whose g factors. None for n ≤ 11 (SP) and n ≤ 7 (all
orders with a series cut, run 1).

## Next step

Proof by two valuations: the t-adic Newton polygon handles one entry; for the bowtie (2;2) one valuation leaves a
possible linear factor, which a second valuation (q-adic at q = −t?, not tried) might exclude. Seed 9's Newton
polygon (card 05) is too coarse to help: it does not separate f-distinct SP orders.

## Reverse pointer

Hasebe–Tsujie / Liu–Weselcouch: the P-partition generating function K_P distinguishes SP orders, and so does
George–Yeats's generalized interval polynomial. Is there a concurrency statement for these finer invariants,
such as "the multiset of run-descent statistics"? f is coarser than both; the open problem is whether the
coarse census already suffices.

## Prior art

Known: everything except the n = 11 certificate (see "Known ground" above and `IDEAS.md`, search 12 and two
abstract fetches). The concurrency reading ("the checkpoint census determines the fork-join program") is only a
restatement of the Gordon–McMahon conjecture.
