# M3-1 relevance review

**Verdict: weakened to: a combinatorial identity on marked posets (the 2+2 straightening carried over to k pre-opened slots). It gives a PL or concurrency programmer nothing they could not already do. The C-reading row does not improve the current reading.**

## What the card offers a programmer, item by item

**Item 2 (in-flight kernel), the only part that is new.** The C-reading row says a paused snapshot "can be replaced by any formal combination with the same continuation series". Three problems:

1. **Single snapshots collapse to isomorphism.** I checked whether two non-isomorphic marked posets can share a continuation series Φ(R; o). I enumerated every unlabelled poset with n ≤ 5 elements, every k, and every admissible ordered marking. For each I computed Φ by running the Cell machine directly (start a ready position, or end the i-th active slot), then grouped by series and tested isomorphism with marks. There were **no collisions**. Every marked poset has its own series. My counts match the card's C-trivial row: at n = 5 there are 101, 106 and 63 marked posets for k = 1, 2, 3, and 63 unmarked ones for k = 0. Status: BOUNDED-EVIDENCE (n ≤ 5). Script: C:\Users\gavin\AppData\Local\Temp\claude\s\389744002078\scratchpad\collide.py.

   So on actual programs, "same continuation series" means "the same marked dependency order". A scheduler can already decide that by comparing the residual DAG and its running set. The kernel R − R[a<d] − R[c<b] + R[a<d, c<b] holds only for signed formal sums. Σ_M has no choice or sum operator, so you cannot run such a sum or swap it in for a snapshot. The claimed replaceability is a statement about vectors, not about snapshots.

2. **The congruence (item 3) is empty on single states.** If ker Φ on single states is isomorphism of marked posets, then "ker Φ is a congruence for ∥_m and ;" on states just says that isomorphic residual orders stay isomorphic when placed in a context. The linear, run-counting content only appears for combinations, as in S2S8.

3. **What is left is counting.** Straightening into marked interval orders lets you count a snapshot's continuation schedules for each pointer-ST observation by inclusion–exclusion over interval orders. That is the S2S8 (B) use, with k slots already open. It adds no new task: direct enumeration of the residual already gives the same numbers. The card admits this (C-trivial: "S2S8's proof with marks"; C-auto: "adds nothing for this pair").

**Item 1 (GSOS presentation, ∥_m).** A programmer who wants to compare mid-run programs that have running actions already has set-level ST-bisimulation. It is defined on states with running actions and is a congruence (van Glabbeek–Vaandrager; Bravetti–Gorrieri use indexed ST labels for the same pointer problem). It also covers choice, which Σ_M does not. The card's own C-prior row says ∥_m is "likely close" to those indexings. Getting the congruence from Turi–Plotkin instead of proving it directly is a cleaner presentation but no new capability. C-shadow already concedes that items 1 and 3 hold at set level without the Hopf-sense bialgebra.

**Checkpointing mid-step.** The repository already reads mid-step snapshots. `inflight_split` (Hopfkin/Dissect/Replace.lean:189; specs/P17-dissection.md:416, Δ8c, mechanised) says the splits of ⟦σ t⟧ are exactly the in-flight checkpoints of t: a cell with active positions plus a block configuration at each position. So "the current reading covers only programs not yet started (or quiescent)" is not accurate for the framework as a whole. It is accurate only for the S2S8 series.

## Versus the two baselines
| baseline | what the card adds for a programmer |
|---|---|
| S2S8 (B), fresh programs | For k ≥ 1, the same straightening for signed combinations of snapshots. Single snapshots are separated by series (n ≤ 5), exactly as fresh ones are. |
| set-level ST bisimulation | Run multiplicities. These matter only for signed or weighted combinations, which the language cannot express. No new decision procedure and no new congruence on programs. |

## C-reading row
It does not improve the current reading. The improvement it claims, replacing a mid-step snapshot by something equivalent, has no instance among single programs (n ≤ 5). The only instances are signed formal sums, which are not programs. The honest reading is: "for k ≥ 1 the space of continuation series of snapshots has the marked interval orders as a basis". That is a fact about the target vector space, not an operation a programmer can perform.

## Range checked
- Statement file, BRIEF-categorical.md, and Grep hits in specs/P17-dissection.md and Hopfkin/Dissect/{Cell,Machine,Replace}.lean.
- All unlabelled posets with n ≤ 5, every k ≤ n, and every ordered marking of pairwise incomparable minimal elements: injectivity of Φ up to marked isomorphism.
- I did not check the card's kernel or basis claim, its GSOS derivations D1, or the prior art for ∥_m.
