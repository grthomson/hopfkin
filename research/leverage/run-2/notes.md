# run-2 notes (Phase 0)

Run: run-2, 2026-12-24. Brief: `research/leverage/PROMPT-run-2.md` (wins over `PROMPT.md`).

## The setting in my words (at most 15 lines)

1. A program's tasks E carry a causal order P. A cut is a down-set D (finished work); J(P) is a distributive lattice.
2. A state (pause) is D ⊆ I with I∖D an antichain: finished D, active I∖D, pending E∖I. The state type is the
   polynomial functor F_P(A,Z,B) = Σ_pauses B^D Z^{I∖D} A^{E∖I}; its census polynomial is f_P(a,z,b).
3. F_P is computed one row per constructor (tab:rules): one task, choice, ∥ (product), ; (two summands), ∘ (chain rule
   F_{P∘Q} = F_P(τ_Q)). Type isomorphisms: division F ≅ (A⊔Z)×Quot ⊔ B^E (a scheduler's choice ν), the toggle τ,
   and the coaction (m/D)/E = m/(D∪E).
4. F_P ≅ F_Q iff f_P = f_Q (prop:typeorder); for anchored SP orders this forces P ≅ Q (UFD + Eisenstein).
5. The bialgebra H: ℚ-span of finite orders, product ∥, coproduct Δ(P) = Σ_D P|_D ⊗ P|_{D^c}; graded connected
   commutative, so Hopf, antipode = Möbius on J(P). Characters (ζ, χ_a, p_z, η), convolution powers
   (ζ^{⋆m} = checkpoints Ω_P(m), p_1^{⋆m} = synchronous rounds Ω̄_P(m), δ^{⋆n} = runs e(P)), reciprocity.
6. f_P = χ_b ⋆ p_z ⋆ χ_a; p_z = χ_{−z}∘S; remainder f_P(a,−a,b) = b^n is the counted shadow of the toggle.
7. Operators on states: Cut_d = (d⊗id)ρ, Cut_e∘Cut_d = Cut_{d⋆e}; L (moves), L_k (k-steps), Pref(h)^{-1} = L(−h),
   L² − 2L₂ = Cut_{1_{C2}} (cor:enabled).
8. Kernels (M1-1): ext(P,Q) = #order-preserving bijections P → Q pairs (∥,Δ) with (;,Δ_res). For a class C of
   target shapes, K_C = ∩_{Q∈C} ker ext(·,Q); V = span C ⊕ K_C; bi-ideal iff C hereditary and ;-closed.
   Ladder: chains ⊂ weak ⊂ semiorders ⊂ interval ⊂ all, kernels R_{1+1}, R_{1+2}, R_{2+2}+R_{3+1}, R_{2+2}.
9. Conflicts G (mutual exclusion): execution classes = compatible acyclic orientations = (−1)^n η∘S.
10. Reading of ext I will use: ext(P,Q) counts the ways to run task graph P on a timetable Q of |P| time slots,
    a task's slot ending before each dependent's slot starts. C = semiorders: unit-length slots.

## Five programming-side operations with no algebraic law yet (PROMPT §7)

1. **Observation of anonymous tasks with multiplicities, restricted to fork-join syntax.** The ladder kernels are
   known on all orders; which linear laws hold between *fork-join* (∥, ;) programs under each observation, and is
   there a finite presentation? (seed 8; nobody has asked what K_C ∩ span(SP) is.)
2. **Multi-step path filters.** cor:enabled filters two-move paths by enabling. No law says what a k-move filter
   built from step operators can select.
3. **Bounded-worker execution** (at most k active). p_{≤k} (antichains of size ≤ k) is not a character, so the
   k-worker state space, k-worker rounds and the k-semaphore state complex have no product law under ∥.
4. **Static layout of a suspended computation** (max over states of a footprint). The rules table gives the type,
   but max-plus evaluation of a type has no stated law, and no law relates it to the census f_P.
5. **Abort with cascading** (speculation). The toggle aborts one task; aborting an active task whose dependents are
   active speculatively leaves the class of pauses. No law for speculative states D ⊆ I with I∖D not an antichain.

## Five concurrency problems where state spaces of partially ordered tasks appear (brief §6)

| # | Problem (where) | State space | Quantity practitioners need |
|---|---|---|---|
| 1 | Stateless model checking with partial-order reduction (DPOR, Nidhugg/GenMC style) | trees of execution prefixes of a task DAG with locks | number of complete executions explored (one per Mazurkiewicz trace for optimal DPOR), number of explored nodes, number of sleep-set-blocked (wasted) explorations, and whether the count depends on the exploration order |
| 2 | Randomised concurrency testing (PCT, POS, random walk) | runs (linear extensions) of the task DAG | probability that a scheduler realises a given set of d ordering constraints (a depth-d bug), and the worst case of that probability over bugs |
| 3 | Crash-consistency testing under strand persistency (persistent memory) | down-sets of the persist order; with torn writes, pauses | number of post-crash states a checker must enumerate, and how it grows with strands and barriers |
| 4 | Suspended async computations (Rust `join!`/`.await` state machines, effect-handler schedulers, Haxl rounds) | the state type F_P | size of the compiled state type (worst-case footprint of a suspended computation) and the number of variants (discriminant width) |
| 5 | Distributed snapshots and predicate detection (Chandy–Lamport, Garg's slicing, Cooper–Marzullo) | consistent cuts of happened-before, plus in-flight messages | number of consistent global states, and the in-flight data a snapshot must store |
| 6 | Linearizability checking (Wing–Gong–Lowe search with memoisation) | down-sets of the history's real-time interval order × object state | number of candidate linearizations e(H) and of memo entries |J(H)| |
| 7 | Testing with an anonymous monitor (thread-pool metrics: start/finish events without task identity) | ST-runs of the task DAG | which programs, and which probabilistic mixtures of programs, an observer can tell apart; the equational theory of that observation |

## Phase 0–1 web searches

Budget for Phases 0–1: at most 10. Used in Phase 1 to fix exact statements (see `raw.md` footer and the cards).
