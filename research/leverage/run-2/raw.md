# run-2 raw ideas (Phase 1, unfiltered)

Format: gadget → concurrency object → hoped-for statement. Stance tags: [C] combinatorialist, [P] programmer or
concurrency theorist, [S] stranger. A star (*) marks a field **not named** anywhere in `PROMPT-run-2.md`
(17 of 49 ideas: 10, 23, 27, 28, 37–49). "New vs raw-1 n" says what differs from the run-1 raw line it develops.

## A. Observation, testing equivalence and axiomatisation (seeds 7, 8)

1. [P] K_semi ∩ span(SP) → laws between fork-join programs under FIFO / unit-timetable observation → the 3+1
   generator has all four terms series-parallel, so it *is* a fork-join law:
   (x;y;z)∥w = x;((y;z)∥w) + ((x;y)∥w);z − x;(y∥w);z. Is it, with bimonoid laws, complete for the SP fragment?
2. [P] Same law with blocks → which variables of the 3+1 law may be replaced by programs → hope: x,y,z by any
   programs, w only by a single task (a two-sorted schema).
3. [P] K_int ∩ span(SP) → ST (pointer) observation of fork-join programs → hope: zero ("counted Gischer": ST
   counts satisfy no law between fork-join programs beyond the bimonoid laws). Extends hunt II(C) (checked ≤ 5).
4. [C] Growth: |Int_n| (Fishburn numbers) is superexponential, terms over a finite signature are exponential →
   V/R_{2+2} has no finite presentation over any finite signature → expected to die on shadow (the set-level
   statement is the same).
5. [P] span(SP) → V/K_semi surjective? → "every equal-duration timetable pattern, N included, is a signed
   combination of fork-join programs" (N ≡ ½((a;b)∥(c;d) + (a∥c);(b∥d)) at n = 4).
6. [P] Probabilistic testing equivalence → mixtures of programs weighted by their number of runs → an observer that
   counts ST-traces cannot tell a 3:2 mixture of (a;b)∥(c;d) and (a∥c);(b∥d) from N; generalise to all rungs.
7. [P] Locality of linearizability (Herlihy–Wing) → interval orders → "a correctness condition defined by a class
   of real-time orders is local iff the class is (2+2)-free" → expect set-level (dies on shadow).
8. [P] Gibbons–Korach NP-completeness → semiorder histories (equal-duration operations) → does checking stay
   NP-complete? (no algebra; park).
9. [C] Timetable semantics: ext(P,Q) = number of ways to run task graph P on timetable Q → the ladder as
   "slot shapes you can see" → reading only (M1-1 already).
10. [S]* Sliding-window protocols (TCP with window w, cumulative acks) → the segment order i < j ⟺ j ≥ i + w is
    the canonical semiorder, acks are FIFO → sliding windows are the native example of the FIFO rung; cumulative
    acknowledgement is what limits observation to semiorders.

## B. Exploration and partial-order reduction (seed 5)

11. [P] Compositions of step operators L_j → path filters an explorer can compute from sets of independent moves
    → they all factor through the weak-order quotient (ABS + Féray kernel R_{1+2}); so cor:enabled cannot
    extend to k ≥ 3 moves.
12. [P] Sleep-set DFS with a fixed priority, no conflicts → explores the lexicographic normal forms → node count
    = |J(P)| = ζ⋆ζ(P), one path per prefix, i.e. sleep sets realise Pref(h) = Cut_{χ_h}.
13. [P] Same with locks (conflict graph G) → nodes = trace prefixes = Σ_D AO(P|_D) = ((η∘S)^{sgn} ⋆ ζ)(P,G), a
    character, priority-independent; sleep-blocked leaves are priority-dependent (kill test for that part).
14. [P] Optimal DPOR (source sets + wakeup trees) → explored complete executions = AO(P,G) = (−1)^n η(S(P,G)) →
    already in the conflicts note; explored *nodes* depend on the representatives chosen.
15. [P] Pref(h)^{-1} = L(−h) read for sleep sets → "the inverse of sleep-set exploration is the signed step
    operator", with conflicts the Cartier–Foata recursion Σ_S (−1)^{|S|} N(P∖S) = 1 → a counting check for an
    explorer's state cache.
16. [P] Euler characteristic Σ_pauses (−1)^{#active} = 1 → a checksum for exhaustive state enumeration → weak:
    toggle pairs that are missed together cancel.

## C. Randomised schedulers and testing (seeds 6, 12)

17. [P] Uniform-over-runs law U → bialgebra morphism (∥ ↦ uniform shuffle, ; ↦ concatenation) → on SP programs,
    ∥- and ;-compatibility force U; random walk RW and random priority RP are ;-compatible with correct
    ∥-marginals but bias cross-component orders.
18. [P] RW is the jump chain of Exp(1) clocks → cross-component order probabilities are last-passage comparisons
    → expect death by shadow (independence of clocks).
19. [P] Random-priority scheduler (PCT with d = 1) → Pr[lone task at step j next to a chain] = 1/(j(j+1)) versus
    2^{−j} (RW) and 1/(k+1) (U) → exact laws on C-N, C-V; no algebra.
20. [P] Exp(1) process at time s → Pr[X_s = D] = Σ_{T⊆N_D} (−1)^{|T|} Pr[D∪T done by s] (Möbius on J(P)) →
    snapshot law from prefix-completion laws; classical inclusion–exclusion.
21. [P] Bounded workers p_{≤k} → number of m-round k-processor schedules is a polynomial in m (graded connected),
    value at m = −1 is n![x^n]1/e_k(x) on antichains → no reciprocity partner; signals why P3|prec|Cmax resists.
22. [C] Wavefront grid C_m×C_n under Exp(1) → corner growth; Δ gives the Markov chain on Young diagrams →
    classical (Rost; Kulkarni–Adlakha's uniformly directed cutsets) → dies.
23. [S]* Knuth's tree-size estimator → estimating the number of runs e(P) or DPOR tree size by random probing →
    second moment Σ_L Π|N_{D_k}| is ;-multiplicative, not ∥; no character.

## D. Memory, layout and suspended state (seed 9)

24. [P] Max-plus evaluation of F_P → static size of an async state machine (enum of structs) → Trop(P∥Q) =
    Trop P + Trop Q, Trop(P;Q) = max(Trop P + α|Q|, β|P| + Trop⁺Q) → set-level, dies on shadow.
25. [C] Newt(f_P) → polygon with upper hull the concave hull of w_d = max_{|D|=d}|N_D| → brief's kill test:
    determined by (n, width, height)? (check all n ≤ 7).
26. [P] Struct-of-MaybeDone layout (join!) versus whole-state enum → waste Σ_v max(α_v,ζ_v,β_v) − max_pauses →
    compiler-relevant but set-level.
27. [S]* Register allocation / pebbling (Sethi; Liu's tree algorithm; Kayaaslan et al. for SP graphs) → peak
    memory of a schedule is a min–max path in J(P) → known, tropical.
28. [S]* Reverse-mode automatic differentiation, binomial checkpointing (Griewank 1992) → the bound
    β(s,r) = C(s+r, s) equals Ω_{C_s}(r+1), the order polynomial of a chain → is there an Ω_P-type bound for
    fork-join adjoint computations? (coincidence of recursions; park).

## E. Session types, choreographies, logic (seed 10)

29. [P] CP processes with tree topology → causal orders → N is realised by five sequential processes on a path
    (a on P1–P2, c on P2–P3, b on P3–P4, d on P4–P5): the SP conjecture dies.
30. [P] Which orders are causal orders of acyclic process networks of sequential processes → every event in two
    process chains, process graph a forest → a combinatorial class (fences at least); no algebra.
31. [P] Cut reduction as firing a minimal event → the step operator L on causal orders → set-level.

## F. Combinatorics carried over (seeds 1–4)

32. [C] Conjecture 7 at n = 11 → irreducibility certificate (reuse) → more evidence; proof by two valuations.
33. [C] Semiorders, f-injectivity at n = 10, 11 (reuse) → equal-duration timetables are recovered from the state
    census; a proof would use the Dyck-path encoding.
34. [C] Björner's weak-order Möbius formula → Coxeter "pauses" u·w_0(J) → the remainder identity survives with
    weight (−1)^{|J|}a^{ℓ(w_0 J)}; division needs a toggle in a parabolic → math only.
35. [C] General event structures (OR + conflict) → intervals of configurations are still meet-distributive →
    Edelman's Möbius values in {0,±1} unchanged → likely known.
36. [C] Hibi rings / Gorenstein (Stanley, Hibi) → descents of runs relative to a static priority = priority
    inversions → their distribution is symmetric iff all maximal dependency chains have equal length (from
    reciprocity Ω̄_P(m) = Ω_P(m − r) for graded P). New vs raw-1 14: the priority-inversion reading.

## G. Stranger stance: fields not named in the brief

37. [S]* Persistent memory, strand persistency (Pelley–Chen–Wenisch) → persist order is SP (strands ∥, barriers
    ;) → number of crash states = ζ⋆ζ(P), with torn writes f_P(1,t,1), by the rules table; Jaaru-style pruning
    as a quotient? (set-level count).
38. [S]* Stream-processing checkpoints (Flink aligned vs unaligned) → unaligned checkpoints store in-flight
    buffers = the active part of a pause of the message order → aligned = quiescent pauses (cor:quiet) →
    reading; the remainder identity gives Σ (−1)^{in-flight} = 1 over snapshot states.
39. [S]* Chandy–Lamport snapshots → for message-driven computations, consistent global states with channel
    contents are the pauses of the message order (send = start, receive = finish) → thm:exact gives "every
    recorded snapshot is reachable"; set-level.
40. [S]* Tri-colour garbage collection (Dijkstra et al. 1978) → black/grey/white = finished/active/pending; the
    strong invariant makes grey forced by black → pauses of the point-search antimatroid of the heap graph →
    run-1 card 02 (OR-dependencies) applies; GM greedoid polynomial for tree-shaped heaps.
41. [S]* Out-of-order processors (ROB, Tomasulo) → in-order issue and retire with dataflow execution → states
    are pauses of a bi-order (program order C_n, data dependencies P) → is there a remainder identity? (toggle
    must respect in-order issue).
42. [S]* Dynamic software updating (state transfer at update points) → migrate a pause of P to a pause of Q ⊇ P
    (more dependencies) iff it is a pause of Q → fraction f_Q/f_P of migratable states; set-level.
43. [S]* Sagas and compensating transactions → compensation is set-level undo, *not* the antipode → record as a
    warning, no card.
44. [S]* Durable-function/workflow replay (event sourcing) → deterministic replay from a history prefix is the
    coaction (m/D)/E = m/(D∪E) → set-level.
45. [S]* Fork-join queueing networks (Baccelli–Makowski–Shwartz) → stability and response time of fork-join
    queues → max-plus linear systems; Δ gives nothing a max-plus recursion does not.
46. [S]* Asynchronous circuits (Muller C-element, signal transition graphs) → a C-element is a join; the state
    graph of a marked-graph STG is a distributive lattice of markings → speed-independence as "every cut is
    reachable" (thm:exact); set-level.
47. [S]* Record-and-replay (deterministic replay logs) → bits needed to log one execution: log₂ e(P) without
    locks, log₂ AO(P,G) for lock order only → AO is the antipode count (−1)^n η∘S; Kahn–Kim graph entropy
    bounds log e(P) → a log-size formula multiplicative over independent components.
48. [S]* Optimistic parallel simulation (Time Warp, antimessages) → antimessages are additive inverses in a free
    abelian group of messages → tempting to read as the antipode; it is not (antipode ≠ undo) → warning only.
49. [S]* Speculative backup tasks for stragglers (MapReduce) → two copies of one active task, first finisher wins
    → states with copy multiplicities; set-level.

## Phase 0–1 web searches used (budget 10)

Recorded in the cards that use them; summary at the end of `IDEAS.md`.
