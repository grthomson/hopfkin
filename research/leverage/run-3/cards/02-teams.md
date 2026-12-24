# Card 02. What a team of k observers sees

**Status.** PROVED, all k. CODE-CHECKED: the key identity for all 286 pairs of unlabelled orders of equal size ≤ 4 at k = 2.
**Does not pass test 2 as a headline**: the equivalence (Theorem 1) has a set-level proof of the same length. The
statements on mixtures (Theorem 2) use linear algebra.

## Statement for a concurrency reader
A team of k sequential observers, allowed to refine actions, sees exactly the interval-dimension-k part of causality:
start/finish semantics is the case k = 1, two observers suffice for all fork-join programs, and no fixed k suffices for futures.

## Definitions
A k-observation of a run of p is a k-tuple of linearisations (Plotkin–Pratt, Def. 7), counted. A refinement s sends each
label to a finite mixture of nonempty orders; each event chooses its summand. Q has interval dimension ≤ k if it is an intersection
of k interval orders.

## Theorem 1
For a mixture p the following agree: (a) all counted k-observations of p[s] vanish for every s; (b) ext(p,Q) = 0 for every labelled Q
of interval dimension ≤ k. With variety only (s(a) a mixture of single events) replace interval dimension by dimension.

*(b)⇒(a).* Fix k words. A k-tuple of label-preserving linearisations of P amounts to one bijection f to positions together with
label-preserving permutations σ_i, so the count is Σ_σ ext(P,Q_σ) with Q_σ an intersection of k linear orders. Substituting,
ext(p[s],Q) = Σ_π ext(p,H_π) Π_D ext(s(a_D),Q|_D) over partitions of Q into labelled blocks, where D < D' in H_π iff every element of D
precedes every element of D' (lem:hulls). If Q = ∩L_i, then D < D' iff max_i D <_i min_i D' for all i, so H_π is an
intersection of k interval orders, and every term vanishes.

*(a)⇒(b).* Let H = ∩I_i on events x, with I_i interval orders. Let s(a) = Σ_{x∈H, label a} (x⁻ < x⁺) with fresh letters, and let u_i
be a word on all letters x^± with x⁻ before x⁺ always, and x⁺ before y⁻ iff x <_{I_i} y. Each letter occurs once in u_i, so a contributing
choice is a label-preserving bijection g: P → H, and it contributes 1 exactly when e < e' implies g(e) <_{I_i} g(e') for all i. The
count is exactly ext(P,H). ∎ (Without duration take s(a) = Σ x and linear orders.)

## Theorem 2 (mixtures)
Let C_k be the orders of interval dimension ≤ k. It is closed under restriction and ;, so H/K_{C_k} is a Hopf quotient
(prop:kernel-hopf) with basis C_k (perfect pairing of thm:duality). Hence:
- no nontrivial weighted mixture of programs in C_k is invisible to the team;
- every program outside C_k is equivalent to exactly one signed mixture of programs in C_k;
- team equivalence is a congruence for ∥, ; and refinement, compatible with pausing, and background work cannot mask (card 01).
Fork-join orders have dimension ≤ 2, so two observers with variety alone separate all fork-join mixtures. For one observer the
corresponding statement is run 2's Conjecture A, not used here.
Strictness: S_n (a_i < b_j for i ≠ j) has interval dimension ≥ n, since an interval order containing S_n leaves at most one pair a_i, b_i
unordered: r(a_i) < l(b_j) ≤ r(a_j) < l(b_i) ≤ r(a_i) otherwise.

## Theorem 3 (which test shapes give congruences)
Let C be a class of shapes, all labellings allowed, closed under restriction. K_C is stable under all refinements iff C is closed under block
orders H_π. *If:* the formula above. *Only if:* for Q ∈ C and a partition, refine a to Σ_{D labelled a} Q|_D with fresh distinct
labels; then ext(P[s],Q) = ext(P,H_π), so H_π annihilates K_C and lies in C by perfectness.
Block orders of chains are all interval orders, so interval orders are the least such class containing the chains. This reproves
thm:st-refine without stage recovery, at the price of allowing choice in refinements.

## Controls
Chain, antichain, V, N: interval dimension 1, one observer suffices. (a;b)∥(c;d) = S_2: interval dimension 2.
Block orders of all dimension-≤2 orders with ≤ 5 points, for partitions into ≤ 4 blocks: interval dimension ≤ 2 (3483 cases, `check_teams.py`, 4 s).

## Prior art
Plotkin–Pratt (read in full) prove that teams with variety see dimension k, and strictness for every class of refinements containing
variety. They do not state the exact equivalence; "interval dimension" does not occur in that paper. Two searches found no other source.

## Fit
s07-traces.tex (not in the current paper), after thm:st-refine. Better as a separate note than in P17.
