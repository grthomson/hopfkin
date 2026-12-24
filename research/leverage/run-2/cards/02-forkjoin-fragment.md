# Card 02 — Fork-join programs under counted observation: ST is free, FIFO has no small presentation

Seed 8 (answers its completeness question for the fork-join signature), with seed 7. Status: **checked**
(exact, n ≤ 7) and **conjectured** in general.

## Concurrency statement (one sentence)

With multiplicities, start/finish observation (ST traces with pointers, arbitrary durations) satisfies no
equation between fork-join programs beyond associativity, commutativity and units, so even probabilistic
mixtures of fork-join programs are told apart; equal-duration (FIFO) observation does satisfy equations, but
fork-join programs and scalars cannot express all FIFO behaviours from five tasks on, and the equations
need new primitive laws in every size checked.

## Imported theorems

- **Hunt M1-1**: V = span(C) ⊕ K_C for the ext pairing; K_C is a bi-ideal for hereditary ;-closed C.
- **Hunt S2S8 II(B)**: ST (pointer) observation has kernel K_Int = R_{2+2}; **G2**: FIFO observation has kernel
  K_Semi = R_{2+2} + R_{3+1}.
- **Valdes–Tarjan–Lawler 1982**: series-parallel orders are exactly the N-free orders (used to enumerate SP).
- **Fishburn 1970** (interval orders = (2+2)-free) and **Scott–Suppes 1958** (semiorders = (2+2,3+1)-free):
  used to know that straightening terminates in the right basis.
- **Gischer 1988** (the bimonoid axioms are complete for series-parallel pomsets, set level) is the
  comparison point (verify in Phase 4).

## Statement

SP_n = series-parallel orders of size n (up to isomorphism), the shapes of programs built from single tasks
by ∥ and ;. π_C = projection onto span(C) along K_C, computed by straightening.

**(A) ST is free on fork-join programs.** π_Int is injective on span(SP_n) for n ≤ 7: rank 1, 2, 5, 15, 48, 167,
602 = |SP_n| (exact: full row rank modulo a prime). Equivalently K_Int ∩ span(SP) = 0 up to n = 7.
*Conjecture A:* for all n.

**(B) FIFO is not spanned by fork-join programs.** rank π_Semi on span(SP_n) = 1, 2, 5, 14, 40, 122, 378 for
n = 1..7, against |Semi_n| = 1, 2, 5, 14, 42, 132, 429 (exact rational ranks). From n = 5 the fork-join span is
a proper subspace (deficits 2, 10, 51). At n = 4 it is onto: N ≡ ½((a;b)∥(c;d) + (a∥c);(b∥d)).

**(C) FIFO laws between fork-join programs.** dim(K_Semi ∩ span SP_n) = 0, 0, 0, 1, 8, 45, 224 (n = 1..7).
Close all lower-degree laws under the contexts r ↦ r∥T, T;r, r;T (T fork-join) and add every instance of
the block 3+1 law of card 01 (X, Y, Z any fork-join programs, w one task). The number of laws of size n
not obtained this way is 0, 0, 0, 0, 1, 5, 21. The new law at n = 5 is L ≡ op(L) (op reverses the order),
with L = C1;(C1∥(A2;C1)) + C1∥(C1;(C1∥C2)) − C1;(A2∥C2). It comes from the pause law with W = C2,
whose non-SP terms (N-shaped) are eliminated using 2+2 straightenings.
*Conjecture C:* new primitive laws are needed in every size n ≥ 5, so FIFO observation has no finite
axiomatisation in the signature (∥, ;, scalars) with laws closed under contexts and block substitution of the
card-01 kind. Over all orders it does have a two-rule presentation (straighten 2+2 and 3+1 patterns,
G2/M1-1), so the obstruction is the signature, not the semantics.

## Concurrency reading

Seed 8 asked for a counted concurrent Kleene algebra. For ST observation the answer in the fork-join
signature is the free one: the counted exchange law (a;b)∥(c;d) = N + N′ − (a∥c);(b∥d) cannot be stated
without the non-fork-join constant N, and no other law exists between fork-join terms (to n = 7). For FIFO
observation there are genuine fork-join laws (the 3+1 law, its block form, the pause law's SP consequences),
but they do not close up into a small presentation. A probabilistic-testing reading: an observer that counts
ST traces distinguishes any two finite probability mixtures of fork-join programs (weighted by their number
of runs), while a FIFO observer already identifies the mixtures given by the 3+1 law at four tasks.

## Why it goes beyond the identification

M1-1 and S2S8 give the kernels on all orders. The fork-join question is about the intersection of a kernel with
a subalgebra, which the kernel description does not answer: K_Int ∩ span(SP) = 0 is a statement about linear
independence of the ST images of SP orders (hunt II(C), checked only to n = 5 before). The linear
structure is essential: at set level, supp Φ(2+2) = supp Φ(N) (hunt), so idempotent ST observation already
identifies a fork-join program with a non-fork-join one.

## Controls

| Control | Result |
|---|---|
| C-lin | chains are SP, semiorders and interval orders; π is the identity; no laws. |
| C-anti | antichains likewise; no laws. |
| C-N | N is not SP but is a basis element of both quotients. span(SP_4) maps onto both (rank 15 = |Int_4|, 14 = |Semi_4|), with N ≡ ½((a;b)∥(c;d) + (a∥c);(b∥d)) from the 2+2 relation. So N is a mixture of fork-join programs in both rungs; the first inexpressible FIFO shapes occur at n = 5, and in the ST rung at n = 5 as well (48 < 53). |
| C-V | V is SP and a semiorder; it appears in no law of size 3. |
| C-shadow | Over 𝔹 the ST image of 2+2 equals that of N (hunt), so the set-level "laws" differ; the dimension counts (B), (C) have no set-level meaning. Survives. |

## Status

- (A), (B), (C): **checked**, exact, n ≤ 7 (`checks/check_fifo_laws.py`, 6.8 s; `check_fifo_gap.py`, 1.5 s;
  `check_fifo_newlaws.py`, 5.4 s). Straightening is checked against brute-force ext for n ≤ 5.
- Conjectures A and C: **conjectured**. No proof idea for A beyond triangularity; for C, a growth argument
  would need the number of new laws per degree to grow faster than the instances a finite schema set
  produces, which the data (1, 5, 21) does not yet show.
- Not checked: block substitution into the new n = 5 law (its labelled form was not reconstructed), so the
  counts in (C) are upper bounds on what a richer schema set would need.

## Kill test

- A: a nonzero element of K_Int ∩ span(SP_n) for some n (none for n ≤ 7).
- C: a finite set of law schemas whose context and substitution closure reaches dim(K_Semi ∩ span SP_n) for all
  n ≤ 8 would refute the "every size" part.

## Reverse pointer

FJSZ (Fahrenberg–Johansen–Struth–Ziemiański) generate interval-order languages from discrete pieces by gluing
composition with interfaces. Counted analogue with no concurrency counterpart yet: is V/K_Int spanned by
counted gluing composites of starters and terminators, and what is the linear relation module?

## Prior art

Searches 6, 7 and 8, plus one abstract fetch (numbering of the log in `IDEAS.md`).

- **Set-level analogue: known.**
  - Gischer 1988 treats the equational theory of pomsets.
  - Tschantz 1994 and Bloom–Ésik 1996/1997/1998 cover languages under concatenation and shuffle; posets are
    free shuffle binoids.
  - Read together, these say that sets of linearisations satisfy no laws beyond the bimonoid ones.
  - (A) is the counted, ST-rung analogue of that result. No counted version was found.
- **Mathematics: related, not the same.**
  - Foissy (arXiv:1101.5231, "Algebraic structures on double and plane posets"; abstract checked) studies the
    Hopf algebras of plane posets and of posets "without N".
  - He shows they are free, cofree and self-dual, and gives an explicit Hopf pairing. The WN algebra is the
    free 2-As algebra on one generator.
  - His pairing is the Malvenuto–Reutenauer picture pairing on *plane* (doubly ordered) posets. It is not ext
    against interval orders, so it does not imply (A).
  - Worth reading in full before any novelty claim for (A).
- **HDA side: different object.** FJSZ (LMCS 2024) prove a Kleene theorem for subsumption-closed sets of
  interval pomsets. That result is idempotent and set-level, while (B) and (C) are linear and counted.
- **Verdict:** (A), (B) and (C) were not found.
