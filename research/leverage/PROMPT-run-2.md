# Leverage run 2: what the algebra of datatypes says about concurrency

You are starting a fresh research session on this repository. You have no memory of earlier sessions.
Read this whole file first. Then read `research/leverage/PROMPT.md` §2 (the setting) and §4 (known or
ruled out); both still apply. Where the two files differ, this one wins.

## 0. The job

Run 1 asked what deep mathematics says about dissection types. Its best results were combinatorics: the
pause polynomial determines a tree-shaped computation, and OR-dependencies carry over through
antimatroids. Their payoff for concurrency was thin.

Run 2 asks the reverse question. **What does the algebraic analysis of datatypes tell a concurrency
researcher that they would not otherwise know, and that holds because of the algebraic setting?**

The algebraic setting means two things:
- **Types.** The state types F_P(A,Z,B) are polynomial functors. They are computed one rule per
  constructor (the rules table `tab:rules`: choice, ∥, ; and substitution ∘) and obey type
  isomorphisms: division (`eq:rightdiv`), the chain rule (`thm:substitution`), and the coaction law
  for pausing a paused computation (`eq:coaction`).
- **The bialgebra H.** Its product is ∥ and its coproduct cuts at down-sets. It comes with characters,
  convolution, the antipode, the grading, and Hopf quotients and kernels (the hunt's M1-1 ladder).

A result must be a statement about concurrency: schedulers, testing, model checking, snapshots,
linearizability, deadlock, the memory held by suspended computations, checkpoint and restart,
semantics, or axiomatisations. Its proof must use one of the algebraic facts above at a step you can
point to.

## 1. Permissions and budget

- Write only under `research/leverage/run-2/`. Do not edit `Hopfkin/`, `haskell/`, `specs/` or
  `paper/`. Commit nothing. Do not spawn subagents.
- **Web search:** about 40 searches, standard mode by default, extended mode only for top candidates.
  - Up to 10 may be used in Phases 0–1, to get the exact statement of a concurrency result a seed
    depends on (for example, what optimality of DPOR means).
  - The rest are for prior art (Phase 4).
  - Every citation in this file was written from memory and is unverified. Verify each one you rely on.
- **Computation:** larger than in run 1, but exact enumeration only, with no random testing.
  - Limits: all orders with n ≤ 7 (2045 of them); series-parallel orders and semiorders with n ≤ 10;
    specific families a seed needs, such as grids C_m × C_n or small Coxeter groups of rank ≤ 5.
  - Each script must finish in under 10 minutes. Record its runtime and exactly what it checked.
  - Reuse `research/leverage/run-1/checks/check_psi.py`, `check_irreducible.py` and
    `research/hunt/lib/posets.py` rather than starting over.
- **Lean:** no builds. If a card is ready to mechanise, say so.
- **Statuses:** conjectured, checked (say exactly what), proved (a written proof), mechanised. Make no
  novelty claim without a recorded search.
- **Distinctions to keep:**
  - The antipode is not an undo operation.
  - The paper's cuts (down-sets) are not logical Cut.
  - Parallel composition ∥ is not linear logic's Mix, unless seed 10 establishes a precise
    correspondence.

## 2. What changed since run 1

**The paper** (`paper/P17-final-draft-20261712/`, 37 pages):
- **New section `sec:generic`** (`sections/s096-generic.tex`), containing:
  - the rules table, with each row derived from a law of Δ;
  - the Haskell `Cel` instances;
  - `ForkJoin`, a constructor of shape V (cobegin s₁∥s₂ coend; s₃) with 11 states;
  - a subsection on N;
  - **`prop:typeorder`**: F_P ≅ F_Q exactly when f_P = f_Q. Anchored series-parallel orders are
    determined by f (proved on paper). The pair N and C₃∥C₁ collides. The general series-parallel case
    is run 1's Conjecture 7.
- **Other moves:**
  - the counting section is cut;
  - reciprocity is `prop:reciprocity` in `sections/inversion.tex`;
  - `prop:toggle` sits with division in `sections/s03-calculus.tex`.

**Lean** (map in `Hopfkin/Dissect/README.md`), new this round:
- `Division.lean`: `divide`, `toggle`;
- `Coaction.lean`: `resumeTwice`.

Already there: `CellLaws` (rows of the table), `RecursiveRun` (`run_cata`, `resume_cata`,
`complete_run`) and `ExactRuns` (`exact_runs`).

**Run 1 outputs:** `research/leverage/run-1/`, with `IDEAS.md` (ranked survivors), `cards/`,
`refuted.md`, `raw.md`, `sp-injectivity.md` (Conjecture 7 and its evidence) and `checks/`.

## 3. Known ground: do not rediscover

**Run 1**
- **Card 01.** f is the greedoid Tutte polynomial of the order antimatroid. Gordon–McMahon 1989 gives
  the tree case. ABS universality shows that K_P determines f.
  - The version for all orders is false: N against 3+1.
  - The hard step, irreducibility, is polynomial algebra.
  - Writing a Tutte-type polynomial as a convolution of characters is known for graphs and matroids
    (Krajewski–Moffatt–Tanasa 2018; Dupont–Fink–Moci 2018; from memory).
  - The order antimatroid is a matroid only for antichains.
- **Card 02.** OR-dependencies through antimatroids (Edelman's crosscut formula). The state complex is
  contractible but not CAT(0). Prior-art leads to read: Ma 2025, arXiv 2205.05772.
- **Card 07.** Real roots for claw-free programs (Chudnovsky–Seymour). Log-concavity fails for
  C_{184320} ; A_15.
- **Other survivors:**
  - card 03, Koszulity (Polo–Woodcock; Iyama–Marczinzik);
  - card 05, #BIS-hardness (DGGJ);
  - card 08, Stanley 1981;
  - card 09, Foissy;
  - card 10, which fails C-N.
- **Killed:** cosheaf, MacWilliams, q-Fock, rowmotion.
- **`raw.md` already lists** ideas you may develop, as long as you say what is new relative to the raw
  line:
  - snapshots and recovery lines (13, 19, 44);
  - Hibi rings (14, 38);
  - last-passage percolation (40);
  - model-checking counts (20);
  - speculation (28);
  - priority schedulers (29);
  - choreographies (31);
  - work stealing (17).

**Structure of H**
- H is graded, connected and commutative but not cocommutative, and it is free commutative on connected
  orders. It is a Hopf monoid in graded vector spaces with the Cauchy product.
- Before passing to isomorphism classes, it is Aguiar–Mahajan's Hopf monoid of posets in species, and H
  is its Fock image.
- Species also have a substitution product, whose monoids are operads. It matches nesting P∘(Q_i).
- Cutting against substitution is a cointeraction: hunt S1-1, and Foissy's double bialgebras.

**Differentials and homology**
- **Cellular chains of X_P.** These are monoidal under ∥. f_P(1,z,1) counts cells by dimension, and the
  Euler characteristic is the remainder identity. X_P is contractible, so the homology says nothing.
- **The chain-of-cuts (cobar-type) complex.**
  - Its Euler characteristic is ζ∘S(P) = p₋₁(P), by Philip Hall's theorem.
  - Its homology is that of the open interval (∅,E) in J(P): a sphere S^{n−2} if P is an antichain, and
    contractible otherwise (distributive lattices are shellable).
  - This categorifies the antipode identity, but the topology is known.
- **Speculative:** a graph-complex style differential that deletes events.
- **Where homology becomes non-trivial:** only with shared resources (mutual exclusion) or loops. That is
  directed algebraic topology (Fajstrup–Goubault–Raussen), a crowded field.
  - The conflicts note (`paper/P17-conflicts-20261223/`) has the splitting over cuts, asphericity
    (Bestvina–Brady), and the right-angled Coxeter commutator subgroups.

**Coxeter dictionary** (finite orders, right-angled case; worked out by hand)
- W is the right-angled Coxeter group on the events, with generators commuting when the events are
  incomparable.
- Linear extensions are reduced words of one element w_P, and its heap is P.
- **Cuts and states:**
  - cuts are the weak-order prefixes of w_P;
  - X_P is the interval [1, w_P] in the Davis complex, hence CAT(0);
  - its cubes are the paper's states.
- **Operations:**
  - Δ splits w_P as u·v with lengths adding;
  - ζ⁻¹ = p₋₁ is the right-angled case of Björner's Möbius formula;
  - ∥ gives a direct product, and ; gives a free product;
  - series-parallel orders correspond to cographs, and N corresponds to P₄;
  - substitution gives graph products.
- **Counts:** Ω̄_P(m) counts factorisations of w_P into m products of commuting generators. The greedy
  one is the Cartier–Foata normal form, which is also a Niblo–Reeves normal cube path.
- For finite orders this is only a dictionary.
- **A correction, from memory:** the Davis complex is CAT(0) (Moussong). Coxeter groups act properly on
  CAT(0) cube complexes (Niblo–Reeves), and cocompactly only without Euclidean reflection triangles
  (Caprace–Mühlherr).

**Types and logic**
- **Higher inductive types:** a HIT whose points are cuts, whose paths are moves and whose 2-cells are
  squares is X_P, so it is contractible. Homotopical patch theory (Angiuli–Morehouse–Licata–Harper 2014)
  is prior art.
- **No typed calculus is planned.** P17 is a calculus of types in McBride's sense: one rule per
  constructor, with laws as isomorphisms, and no typing judgment. Build a typed calculus with structural
  rules only if a metatheorem needs the bialgebra laws, as the substitution lemma of graded type systems
  needs the semiring laws.
- **HCP (Kokke–Montesi–Peressotti):**
  - Mix is independent composition, recorded by the hypersequent bar; it corresponds to ∥.
  - Cut, (νx)(P|Q), is communication, and it is what creates the order edges and ;.

## 4. Seeds

These are starting points. Phase 1 must also contain many ideas of your own.

### A. Carried over from run 1

**1. Beyond right angles: Coxeter groups.**
- **What changes:** non-right-angled groups add braid relations sts = tst. A concurrency example is
  sorting by parallel adjacent swaps: overlapping swaps do not commute, but they do braid. The state
  complex of "sort by adjacent swaps" is the permutahedron, with hexagons as new 2-cells.
- **The question:** which results survive when "antichain" becomes "longest element of a finite
  parabolic subgroup":
  - division;
  - the uniqueness theorem;
  - the remainder identity;
  - `thm:exact`.
- **Expected:** Björner's Möbius formula says the antipode result should survive.
- **Prior-art risks:** Aguiar–Sottile (weak-order Möbius for the Malvenuto–Reutenauer antipode), and
  Aguiar–Mahajan's Coxeter bimonoids.
- **Loops:** right-angled Artin groups give Mazurkiewicz traces, and a loop gives an infinite complex
  with a group acting on it.

**2. Why f tells semiorders apart.**
- **Evidence:** no f-collisions among semiorders with n ≤ 9 (`check_psi_output.txt`, section A''). By
  contrast, interval orders collide from n = 4. (3+1)-free orders collide from n = 6, and every colliding
  pair found contains 2+2 (`check_31free_output.txt`).
- **Concurrency reading:** semiorders are the real-time orders of operations of equal duration.
- **Imported results to try:**
  - the Stanley–Stembridge e-positivity conjecture, reduced to unit interval orders by Guay-Paquet and
    reportedly proved by Hikita in 2024 (verify);
  - Stanley's sink theorem, which counts acyclic orientations by their sinks; compare the conflicts
    note's η∘S count of execution classes.

**3. Conjecture 7: type-directed dependency inference.**
- **The statement:** if P has a series cut, then g_P is irreducible (`sp-injectivity.md`). It implies
  that the state type determines every series-parallel task graph.
- **Concurrency reading:** knowing how many checkpoint states have k finished and j active tasks
  recovers the dependency graph.
- **Proof routes:**
  - several valuations at once;
  - Newton polytopes (Ostrowski: Newt(gh) = Newt(g) + Newt(h)), which links to seed 9.
- **Computation:** extending the exact irreducibility certificate to n = 11 or 12 is allowed if it fits
  the time limit.

**4. OR-dependencies together with conflicts (general event structures).**
- **What breaks:** the Möbius function is no longer supported on Boolean intervals.
- **Questions:**
  - Is there a Greene-type class of lattices, with Möbius values in {0, ±1}, that plays the role of
    pauses?
  - Can Ma's ab/cd-index for convex geometries be read as statistics of OR-schedules?

### B. New, concurrency first

**5. Partial-order reduction.**
- **The hook:** `cor:enabled` says that L² − 2L₂ = Cut_{1_{C₂}} keeps exactly the two-move paths in
  which the first move enables the second. That is a two-step sleep-set filter obtained from a
  convolution identity.
- **Questions:**
  - Is there a k-step operator identity whose surviving paths are exactly those explored by:
    - sleep-set DFS (Godefroid 1996);
    - persistent sets with sleep sets;
    - optimal DPOR with source sets and wakeup trees (Abdulla–Aronis–Jonsson–Sagonas 2014)?
  - Is the size of each exploration tree (nodes, transitions) a character, or recursive over Δ? Ask this
    for orders, and for orders with conflicts, where the conflicts note counts Mazurkiewicz traces by
    η∘S.
- **Payoff:** the exact cost of stateless model checking for series-parallel programs, and optimality of
  a reduction proved by an algebraic identity.
- **Kill:** exploration counts that depend on the DFS order in a way no character captures, or an
  identity that survives the shadow test unchanged.

**6. Randomised schedulers and concurrency testing.**
- **The hook:** give each enabled task an independent Exp(1) delay. The scheduler that picks a uniformly
  random enabled move is then the jump chain. The law of the pause at time t is multiplicative under ∥,
  and the coproduct gives the Markov property at a cut.
- **Questions:**
  - On series-parallel programs, compute through the rules table the exact probability that each of
    these satisfies a given set of d ordering constraints (a bug of depth d):
    - the random walk;
    - PCT (Burckhardt–Kothari–Musuvathi–Nagarakatte 2010, bound 1/(n·k^{d−1}));
    - POS (Yuan–Yang–Gu 2018).
  - Quantify how far the random walk is from uniform over linear extensions.
  - Is F_P with probabilities as weights the generating function of the state at time t? Raw idea 44 is
    the independent-snapshot version.
- **Kill:** independence of the clocks proves everything by itself (shadow).

**7. Linearizability and the interval rung.**
- **The hook:** the real-time order of a concurrent-object history is an interval order (Lamport 1986;
  Herlihy–Wing 1990). The ST-trace kernel R_{2+2} has the interval orders as a basis (hunt M1-1 and
  S2S8 II(B)). Semiorders are histories whose operations take equal time.
- **Question:** do the counted exchange law or the ext pairing say anything about:
  - counting candidate linearizations;
  - locality (Herlihy–Wing);
  - P-compositionality (Horn–Kroening 2015);
  - NP-completeness of checking (Gibbons–Korach 1997), restricted to semiorder histories?
- **Kill:** everything reduces to Fishburn's characterisation of interval orders.

**8. A counted concurrent Kleene algebra.**
- **The hook:** the counted exchange law (a;b)∥(c;d) = N + N′ − (a∥c);(b∥d) holds in V/R_{2+2}, and
  idempotent CKA cannot express it.
- **Questions:**
  - Is there a finite ℚ-linear axiomatisation (∥, ;, scalars, counted exchange) that is complete for
    V/R_{2+2} (interval-order semantics), or for the semiorder quotient?
  - Is equality decidable?
  - How does it compare with interval-order languages of HDAs (Fahrenberg–Johansen–Struth–Ziemiański)
    and with completeness for pomsets and CKA (Gischer 1988; Laurence–Struth 2014;
    Kappé–Brunet–Silva–Zanasi 2018)?
- **Kill:** a completeness counterexample at n = 5 or 6, found by computing quotient dimensions.

**9. Memory held by suspended computations.**
- **The hook:** tropicalise f_P (sum becomes max, product becomes +). The result is the maximum over
  pauses of β|D| + ζ|I∖D| + α|E∖I|: the largest live state of a paused computation, when a finished,
  active and pending position hold β, ζ and α bytes.
- **The programming object:** compiled async state machines (Rust `join!` and sequential `.await`, C#
  async).
  - In Rust, pending and active children both store the child future, so α = ζ there.
  - Verify the layout rules before relying on them.
- **Newton polytopes:** they add under ∥ (Minkowski sum). Use the f_{P;Q} formula for ;.
- **Questions:**
  - What are the laws of the footprint, derived from the rules table?
  - Is Newt(f_P) a generalised permutahedron, or another known polytope, so that Aguiar–Ardila's antipode
    from faces applies?
  - Does the footprint function determine P on some class (compare seed 3)?
- **Kill:** Newt(f_P) is determined by n, width and height alone. Check the controls and all n ≤ 7.

**10. Session-typed processes (CP and HCP).**
- **The hook:** in CP, Cut joins two processes on one channel, so communication topologies are trees,
  and with Mix, forests.
- **Questions:**
  - Which causal orders arise from typable processes?
  - Does tree topology force series-parallel causal orders? N's topology is the path a–c–b–d, which is a
    tree, so test whether N is realisable.
  - How does F_P of a process behave under cut reduction? Is reduction compatible with Δ, or a map of
    comodules?
- **Kill:** an N-shaped CP process (kills the series-parallel conjecture), or reduction incompatible
  with the order.
- **Linked work:** the user's `potkin` work on hypersequents. There, CK admissible cuts and logical Cut
  must be kept apart.

**11. Lower priority: snapshots and replicated state.**
- **Known:** consistent global states form J(happened-before) (Mattern 1989; Cooper–Marzullo 1991;
  Garg–Mittal slicing). Delta-CRDTs decompose states into join-irreducibles, which is Birkhoff.
- **Pursue only if** the coaction (a snapshot of a snapshot) or division gives an algorithmic
  consequence, such as incremental snapshots or delta synchronisation, that Birkhoff alone does not.

**12. Wild card: wavefront programs.**
- **The hook:** a dynamic-programming table or stencil has the grid order C_m × C_n. With Exp(1) task
  times its makespan is last-passage percolation (Rost 1981; Johansson 2000), which is raw idea 40.
- **Pursue only if** a step uses the bialgebra, for example a cut decomposition of the makespan law
  obtained from Δ.

**Fields to force a match with in Phase 1:**
- weak memory models (pomsets with preconditions);
- transactional memory and aborts;
- build systems;
- GPU barriers and warps;
- Kahn networks and dataflow;
- Petri net unfoldings (adequate orders, cut-off events);
- algebraic effects for async;
- probabilistic programming.

## 5. What counts as a result

A card survives only if all six hold.

1. **A concurrency statement.** One sentence that a PODC, CONCUR or PLDI reader would care about. Name
   the algorithm, tool, semantics or cost it changes.
2. **An algebraic step.** Name the law the proof uses: a row of `tab:rules`, compatibility of Δ with ∥ or
   ;, coassociativity or the coaction, a character identity, the antipode, or a quotient or kernel.
   - Apply the C-shadow test (`PROMPT.md` §5): if the claim survives with no linear structure, it dies.
   - Say what fails, or becomes unprovable, without the algebraic step.
3. **An imported theorem doing work.** Give the author, the year and the step where it is used. It may
   come from mathematics or from concurrency theory.
4. **Controls:**
   - C-lin, a chain;
   - C-anti, an antichain;
   - C-N, the N poset, where the claim must be nontrivial;
   - C-V, the `ForkJoin` order;
   - for seeds with conflicts, two tasks sharing one lock.
5. **A kill test.**
6. **A reverse pointer:** a theorem on the other side that has no concurrency counterpart yet.

## 6. Method

Follow the phases of `PROMPT.md` §7, with these changes:
- **Phase 0:** add to `notes.md` five concurrency problems where state spaces of partially ordered tasks
  appear, drawn from verification, testing, runtimes or distributed systems. For each, name the quantity
  practitioners need.
- **Phase 1:** at least 40 ideas, with at least a third from fields not named in this file.
- **Phase 2:** at most two cards per seed, and at least four cards from seeds 5–12 or from your own
  concurrency-first ideas.
- **Phase 4:** search both literatures for each of the top five.

## 7. Output

The same files as `PROMPT.md` §8, in `research/leverage/run-2/`.

`IDEAS.md` gets one extra section, **What the algebra bought**. For each survivor, give the step where
the algebra did work and what fails without it.

"Nothing survived" is an acceptable outcome. Report it honestly.
