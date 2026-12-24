# Card 06 — Session-typed processes (CP) and series-parallel causality

Seed 10. Status: the conjecture "tree topology forces series-parallel causal orders" is **killed** by an explicit
N-shaped CP process (**proved by hand**: typing and event order checked by hand, not mechanised).

## Concurrency statement (one sentence)

Wadler's CP, whose Cut forces tree-shaped communication topologies, still produces causal orders that are not
series-parallel: five sequential processes on a path realise the N order, so the fork-join (SP) fragment of the
bialgebra does not contain the causal semantics of CP.

## The process

Path topology P1 –x– P2 –z– P3 –y– P4 –w– P5, plus a free channel e3 : 1 at P3 (so the composite has a
well-formed type). On each internal channel the sender's end has type 1⊕1 and the receiver's ⊥&⊥.

Every `case` below has two identical branches; only the `inl` branch is written.

| Process | Term | Its synchronisations, in order |
|---|---|---|
| P1 | x[inl].x[].0 | a (on x) |
| P2 | case x {inl: z[inl].x().z[].0} | a, then c (on z) |
| P3 | case y {inl: case z {inl: y().z().e3[].0}} | b (on y), then c |
| P4 | y[inl].case w {inl: w().y[].0} | b, then d (on w) |
| P5 | w[inl].w[].0 | d |

The composite is (νx)(P1 | (νz)(P2 | (νy)(P3 | (νw)(P4 | P5)))) ⊢ e3 : 1: four Cuts along a path, no Mix.
Each Cut joins two processes on exactly one channel, as CP requires.

Let a, b, c, d be the selection synchronisations on x, y, z, w. Each process performs its synchronisations in
the order shown, so a < c (P2), b < c (P3) and b < d (P4). No process links a with b or d, or c with d. On
{a, b, c, d} the causal order is therefore a < c, b < c, b < d: an induced N. The closing actions (x[], x(),
and so on) come later and do not change this restriction; they also complete without deadlock.

## Algebraic step tried

None survives: the question was whether ∥ (forest product) and ; (ordinal sum) of H can express CP causality,
so that F_P of a process could be computed from its typing derivation by the rules table. The counterexample
shows they cannot, so the rules table (SP case) does not apply to CP processes, and the general F_P must be
used.

## Imported theorems

Wadler 2012/2014 (CP, "Propositions as sessions"): Cut composes on exactly one channel, giving tree
topologies; used to check the composite is typable. Valdes–Tarjan–Lawler 1982 (SP = N-free), used to conclude
the order is not SP.

## Controls

- C-lin: one process doing a sequence of synchronisations with neighbours gives a chain.
- C-anti: two unconnected processes need Mix, which plain CP lacks. With Mix (HCP), the order of a Mix is the
  ∥ of the two orders. That is a fact about orders only; this card does **not** establish ∥ = Mix as
  operations, since cut reduction was not related to Δ.
- C-N: realised (this card).
- C-V = A2;C1: a receiver P2 that takes a from P1 and b from P3 and then selects c to P4.
- Shared lock: not applicable (CP has no shared state).

## Kill test

Met: an N-shaped CP process exists. The SP conjecture is dead.

## Caveat

The event order above treats a synchronisation (select + case) as one event; with separate send and receive
events the order is larger but still contains the induced N on the synchronisations. Typing was checked by
hand against CP's rules for ⊕, &, 1, ⊥ and Cut; no type checker was run.

## Reverse pointer

Which orders do arise? Raw 30 asks for the class of causal orders of tree-shaped networks of sequential
processes (each event in at most two process chains). It contains fences (zigzags) and N; it is a
combinatorial question with no algebra yet. Cut reduction as firing a minimal event (raw 31) is set-level.

## Prior art

Not searched (killed). CP's deadlock freedom and tree topology are standard (Wadler 2014); the N example is
elementary and may be folklore.
