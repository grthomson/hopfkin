# G2-1 shadow review (draft, part 4 pending)

Script: `research/hunt/review/G2-1/shadow_check.py` (imports `research/hunt/lib/posets.py`).
Shadow = the same operations on *sets of states* (Boolean coefficients: only "which monomials
occur"), with no linear combinations, coassociativity or antipode.

## Part 1 (good = FIFO): stands at set level, with a small correction

Purely relational, so the shadow is the claim itself. Checked: all window families with k <= 4
statuses and integer endpoints in [0, 2k] (relations up to relabelling: 2, 7, 28, 126), against
all good relations on a k-chain (2, 5, 14, 42 = Catalan(k+1)).
- Every good relation is realised by a proper family (0 failures, k <= 4). Easy proof: take
  l_s = s, r_s = min{t : R(s,t)} (k if none); `Good` makes r monotone.
- Converse fails as stated: two *coincident instants* [c,c), [c,c) form a proper family but give
  R(s,t) and R(t,s) for s != t, so R is not contained in any chain order. Mismatches 1, 5, 20 at
  k = 2, 3, 4, all containing a coincident pair of instants (diagnosed). Same counts for either
  reading of "strictly inside".
- Weakened to: good = R of a proper family with pairwise distinct instants (equivalently, good up
  to merging coincident instants, which only substitutes y_a + y_b for one variable).

## Parts 2-3 (convolution = sequencing; placements; matrix law): set-level, survive whole

Verdict: **stands, and is entirely set-level** (as the card's own C-shadow row says). Every
statement in items 2 and 3 is a bijection of state sets; linearity only counts it.
- Item 2, general law. States of W1.W2 (W2 shifted strictly after W1) are in bijection with
  pairs (W1-state on a downset D, W2-state on the complement): f determines D = f^{-1}(W1).
  `shadow_check.py` part2: 17496 triples (W1, W2 window families with <= 2 windows and
  endpoints <= 2, nested ones included; all posets <= 4): equality of the two state *sets*, 0
  failures. Proof is one line (an R-edge from a W2 window to a W1 window is impossible, so
  f^{-1}(W1) is a downset; edges W1 -> W2 always hold), so the bijection holds for all sizes.
- Placements. `shadow_cells.py`, all 87 unlabelled posets <= 5: Config = {instant, instant}
  states <-> downsets (so |Config| = zeta*zeta); cell states <-> pairs of downsets D <= E with
  E \ D an antichain (the focus, weighted x^{|E\D|}), i.e. zeta * alpha_x * zeta; on chains
  n+1 splits and n grade-1 cells (McBride's list splits / one-hole dissections). 0 failures.
  These are the set-level shadows of the counts; "grade 1 = McBride dissections" is a bijection
  only on chains/lists (for a general P it is "downset + one minimal element of the rest",
  which is the poset analogue, not McBride's functor-level dissection; the card says no more).
  Joni-Rota deconcatenation on chains is likewise a bijection of downsets of a chain.
- Item 3 (matrix law, (first start, last finish) index). `shadow_check.py` part3: 31785
  triples (W with <= 3 windows, endpoints <= 4, nested allowed; P, Q of total size <= 5):
  P;Q states = pairs with U <= L' (as sets), index of the glued state = (L_P, U_Q), and the
  P||Q index is the min-max of the parts (checked with multiplicities). 0 failures. The law
  holds for all window families, nested or not, as stated.
- Nothing here needs the bialgebra: the "ornament" reading in C-shadow is right.
