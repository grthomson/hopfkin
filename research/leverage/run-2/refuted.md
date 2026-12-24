# run-2 refuted, killed and parked

One line each. "Shadow" = the C-shadow test of `PROMPT.md` §5: the claim survives with no linear structure.
Raw numbers refer to `raw.md`; card numbers to `cards/`.

## Killed cards

1. **Card 04 / seed 6, randomised schedulers.** The shadow test kills it, because independence of the clocks
   and priorities gives every law. Two further facts:
   - F_P with probability weights is not the time-t state law: proved by hand, already false on C-lin C2.
   - U is the only law compatible with ∥, and RW and RP are biased. Both are exact and checked, but neither
     is algebraic.
2. **Card 05 / seed 9, footprint and Newton polygon.**
   - The tropical laws are set-level (shadow).
   - The brief's kill test does *not* fire: Newt(f_P) is not determined by (n, width, height), and 12
     ambiguous classes appear at n = 7.
   - The polygon is too coarse to use. It is shared by f-distinct SP orders: 132 polygons at n = 7, and
     C3∥C1 = 2+2 = N.
   - It is not a generalised permutahedron (from the A2;C2 hull), so the Aguiar–Ardila face antipode does not
     apply.
3. **Card 06 / seed 10, CP processes.** The conjecture that tree topology forces SP fails: five sequential
   CP processes on a path realise N. The proof is by hand; the typing was not machine-checked.
4. **Card 09 / seed 7, linearizability.** The shadow test kills it. Locality, P-compositionality, counting
   linearizations and checking complexity all use the *set* of real-time orders. The kernel R_{2+2} never
   enters, so the brief's Fishburn kill condition is met.
5. **Card 10 / raw 47, record-and-replay log size.** Shadow: log₂(#trace classes) is set-level, and
   AO = (−1)^n η∘S is already in the conflicts note (thm:count).

## Seeds not carded

6. **Seed 1, Coxeter pauses (raw 34): parked as likely known.** The remainder identity with weights
   (−1)^{|J|} is Björner's weak-order Möbius formula. Aguiar–Sottile and Aguiar–Mahajan cover the antipode
   side. No concurrency statement went beyond "parallel adjacent swaps braid".
7. **Seed 4, OR-dependencies and conflicts (raw 35): parked as likely known.** Intervals of configurations
   are still meet-distributive, with Möbius values in {0, ±1} (Edelman). No new statement.
8. **Seed 11, snapshots and replicated state (raw 39, 44).** Birkhoff suffices: consistent cuts are J(hb),
   and replay from a prefix is the coaction (m/D)/E = m/(D∪E). This is set-level, with no algorithmic gain.
9. **Seed 12, wavefront programs (raw 22).** The corner-growth Markov chain on Young diagrams is classical
   (Rost 1981, Kulkarni–Adlakha). No step of the makespan law uses Δ beyond the Markov property at a cut,
   which is set-level.

## Raw ideas killed in Phase 1–3

10. **Raw 4.** The growth argument against finite presentations is the same at set level (shadow). It is
    superseded by card 02 (C), which counts the actual laws.
11. **Raw 7.** "Locality iff (2+2)-free" is a set-level statement about classes of orders (shadow).
12. **Raw 16.** The Euler-characteristic checksum Σ(−1)^{#active} = 1 for state enumeration is too weak:
    a missed toggle pair cancels.
13. **Raw 18.** The RW cross-component laws follow from independence of the Exp(1) clocks (shadow). Merged
    into card 04.
14. **Raw 20.** The snapshot law from prefix-completion laws is classical inclusion–exclusion on J(P).
15. **Raw 21, bounded workers p_{≤k}.**
    - p_{≤k} is not a character (A2∥A2 with k = 2), so there is no ∥ rule.
    - Polynomiality of the m-round count in m is set-level (count strict chains).
    - The value at m = −1 has no reciprocity partner.
16. **Raw 23, Knuth's estimator.** The second moment is ;-multiplicative but not ∥-multiplicative, so it is
    no character.
17. **Raw 24, 26, 27.** Max-plus layout, `MaybeDone` waste and pebbling are tropical or set-level (card 05's
    shadow). Pebbling is known (Sethi; Liu; Kayaaslan et al.).
18. **Raw 28, Griewank's binomial checkpointing.** C(s+r, s) = Ω_{C_s}(r+1) is a coincidence of recursions,
    with no fork-join generalisation found. Parked.
19. **Raw 30, 31.** The class of tree-network causal orders is combinatorial with no algebra, and cut
    reduction as firing a minimal event is set-level.
20. **Raw 36, Hibi/Gorenstein priority inversions.** The mathematics is Stanley's: W(P) is symmetric iff P is
    graded. Only the reading is new, and it duplicates run-1 raw 14.
21. **Raw 37, 38, 40, 41, 42, 45, 46, 49 (stranger-stance field matches).** Every one is a reading in which
    the states are pauses or cuts, and every count is set-level:
    - strand-persistency crash states;
    - Flink unaligned checkpoints;
    - tri-colour GC;
    - ROB states;
    - dynamic updating;
    - fork-join queues;
    - C-elements;
    - speculative backups.

    Raw 40 (tri-colour GC) reduces to run-1's antimatroid card.

## Warnings recorded (no card)

22. **Raw 43 (sagas, compensation) and raw 48 (Time Warp antimessages).** Compensation is undo, and an
    antimessage is an additive inverse in a free group of messages. Neither is the antipode: the antipode is
    the convolution inverse of the identity, *not* an inverse computation. Not to be read as such.
23. **∥ versus Mix.** Card 06 shows only that the order of a CP Mix is the ∥ of the orders. It does not
    establish ∥ = Mix as operations.
24. **Cuts versus Cut.** The down-set cuts of Δ (CK-style admissible cuts) were never identified with
    logical Cut. CP's Cut composes processes on a channel, and card 06 uses it only for typing.

## Sub-claims refuted inside surviving cards

25. **Card 01.** "Weight all nested pairs D ⊆ I by (−1)^{|I∖D|}" fails in 77 of 269 instances. The law also
    fails modulo K_Int (ST observation) in all 269.
26. **Card 01.** The one-task 3+1 law with W a two-task block and one-task coefficients fails (checked):
    W = A2 and W = C2 give a nonzero projection.
27. **Card 02.** "FIFO laws between fork-join programs are generated by the block 3+1 law and contexts" is
    false from n = 5. One new law is needed at n = 5, 5 at n = 6 and 21 at n = 7.
28. **Card 03.** "cor:enabled extends to k-step paths" is false for every k ≥ 3: proved. "Sleep-set blocked
    leaves are priority-independent" is false: 131 of 216 programs at n ≤ 4 show dependence.
