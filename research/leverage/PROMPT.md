# Leverage brainstorm: what else can the bialgebra of finite orders do for dissection types?

You are starting a fresh research session on this repository. You have no memory of earlier sessions.
Read this whole file before doing anything else, then follow the method in §7.

## 0. The job

This project joined two literatures that do not cite each other:

- **Functional programming:** McBride's derivatives and dissections of datatypes. A derivative is a type of one-hole contexts. A dissection splits a structure at a hole, with "clowns" (finished) on the left and "jokers" (pending) on the right.
- **Algebraic combinatorics:** the bialgebra of finite orders, whose coproduct cuts an order into a down-set and its complement.

The bridge is this. A pause in a traversal where several positions are in progress at once is a nested pair of cuts of a causal order. The coproduct of the bialgebra enumerates these pairs. On chains, McBride's dissection is the one-hole part. That insight came from the user, and it has produced one paper.

**Your job** is to find what else the bridge can do. Look for theorem targets and connections in which deep results from the following fields say something new about dissection types, resumable folds, schedulers, cursor movement or concurrent executions:
- combinatorics;
- Hopf algebras, combinatorial or general;
- topology and geometry;
- representation theory;
- probability or physics.

You are looking for **leverage**: a theorem imported from one of these fields doing real work on the programming side.

The previous sessions kept finding that each new structure was an instance of something classical. Typical examples were Foissy's double bialgebras, Hochster's formula, Stanley's acyclic orientations and Cartier–Foata heaps. Treat that as the expected first stop, not the end of the line (§5).

## 1. Permissions and budget

- Write only under `research/leverage/<run>/`, where `<run>` is the run name the user gives you, or today's date if none.
- Do not edit `Hopfkin/`, `haskell/`, `specs/` or `paper/`, and commit nothing.
- **Web search** is authorised for the prior-art phase only (§7, Phase 4).
  - Budget: about 30 searches, standard mode by default. Use extended mode only for your top candidates.
  - Verify every citation you rely on. Citations in this file were written from memory and are unverified.
- **Small computations** are allowed for sanity checks and counterexamples:
  - limits: the controls in §5, plus unlabelled posets with up to 5 elements;
  - toolkit: `research/hunt/lib/posets.py`;
  - no random testing, and do not push the size up.
- **Lean:** no Lean builds. If a card is ready to mechanise, say so in the report.
- **Statuses:**
  - conjectured;
  - checked (say exactly what was checked);
  - proved (a written proof);
  - mechanised (Lean, no `sorry`).

  A check is evidence, not a proof. Make no novelty claim without a search, and record what you searched.
- Do not interpret the antipode as undoing a computation. That reading was tested and died (§4).
- Work alone; do not spawn subagents.

## 2. The setting

- **Causal order.** A shape's positions carry a finite strict partial order P = (E, <), where u < v means that v needs u's result.
- **Cuts and pauses.**
  - A **cut** is a down-set D of P. The cuts form a distributive lattice J(P) (Birkhoff).
  - A **pause** is a nested pair of cuts D ⊆ I such that I∖D is an antichain. Read the pieces as:
    - D: finished positions, which hold results;
    - I∖D: positions in progress, which hold work;
    - E∖I: pending positions, which hold inputs.
- **Concurrent dissection.** The sum over pauses of Res^D × Work^(I∖D) × Pend^(E∖I). Summed over shapes, it is a polynomial functor in three type variables.
- **The bialgebra H.** It is the ℚ-span of isomorphism classes of finite orders.
  - Product: disjoint union, i.e. parallel composition ∥.
  - Coproduct: Δ(P) = Σ_{D ∈ J(P)} P|_D ⊗ P|_{E∖D}.
  - It is graded and connected, hence Hopf. The antipode is Möbius inversion on J(P) (Schmitt).
  - Further operations appear in the project: sequential composition ; (ordinal sum), adjoining a root B₊, and substitution ∘.
  - The iterated coproduct Δ⁽²⁾ gives two cuts. Applying the antichain test to the middle factor counts pauses.
- **Characters.** Algebra maps H → k, such as ζ ≡ 1 and the round character. They form a group under convolution. Convolution powers count multichains of cuts, synchronous rounds and interleavings.

## 3. What exists

### The paper

`paper/P17-final-draft-20261712/` contains `main.tex` and `sections/`. Its main results:
- Pauses are exactly the nested cuts with an antichain middle, with reachable labels characterised (`thm:three`).
- On chains, the one-hole part is McBride's dissection.
- On any order that is not a chain, every linear traversal misses some one-hole dissections (`prop:extra`, `thm:rigid`).
- The antichain condition is characterised through the antipode by Möbius inversion (`thm:status-antipode`, `lem:mark`).
- A uniqueness result. Consider linear operators that:
  - commute with further cuts;
  - weight work in progress independently of inputs and results.

  Exactly one such operator makes the weighted count of all nested pairs of cuts equal to the weight of the finished state, when an active position is weighted as minus a pending one. Its weights are the Möbius function of a distributive lattice.
- Division and cursor movement (`s03-calculus.tex`, including `prop:toggle`, "Toggling the selected position").
- A chain rule for substituting a computation for a position (`thm:substitution`, `lem:lexcut`), mechanised for nonempty blocks.
- The resumable tree fold (`s09-evaluation.tex`):
  - Reachable states correspond bijectively to down-sets of the order of starts and finishes, with reachability given by inclusion (`thm:exact`).
  - Quiescent states are the pauses whose two cuts coincide.
  - The inverse of the reachability matrix is nonzero exactly on pauses (`cor:quiet`).
  - Encodings of quiescent states are closed under bind in the free monad exactly when children are independent (`prop:quiet`).
  - Stack frames (`prop:genstack`); fusion at every pause (`prop:fusion`); conversion (`cor:future`).
  - Scheduling: stepping a parallel composition (`prop:batch`), Möbius inversion on the prefix lattice (`prop:res-inv`), newly enabled moves (`cor:enabled`).
- Counts of executions from characters: checkpoints and rounds (`prop:reciprocity`).
- Lean: `Hopfkin/Dissect/README.md` maps results to declarations. The entry point is `Hopfkin.Dissect.JLAMP`.

### Drafted, but not in the current paper

The files `sections/s07-traces.tex`, `s08-updates.tex`, `inversion.tex` and `cut-material.tex` hold:
- observation rules for the product and coproduct, including a duality theorem (`thm:duality`);
- when a quotient is Hopf (`prop:kernel-hopf`);
- universal quotients for holes (`thm:least-step`);
- refinement of actions under ST semantics (`thm:st-refine`, `cor:least-st`);
- "the square" (`thm:square`, mechanised);
- pattern kernels (`thm:kernels`).

### Companion drafts

- **Machine paper** (`paper/P17-machine-20261223/`): a frame machine for the fold.
  - Its exact reading is mechanised in `Hopfkin/Dissect/FrameMachine.lean`: readings of machine runs are exactly the runs of the abstract step relation, and a complete run takes 3|t| steps.
  - There is also a greedy round bound (`Greedy.lean`).
- **Conflicts note** (`paper/P17-conflicts-20261223/`): adds a conflict graph G (mutual exclusion).
  - State complex X^G_P: the cellular chain complex splits as ⊕_D Σ C̃(Ind G[min(E∖D)]).
  - X^G_P is locally CAT(0).
  - Execution classes up to directed homotopy correspond to the acyclic orientations of the conflicts that are compatible with P. They are counted by η∘S, where η is the round character.
  - For antichains, all of this is classical. The general-order splitting may be new.

### The earlier hunt

`research/hunt/HANDOFF.md`, with `BRIEF*.md` and `LEDGER.md`. Survivors worth building on:
- **M1-1.** ext(P,Q), the number of order-preserving bijections, is a perfect pairing between two structures on posets: (∥, down-set Δ) and (;, restriction Δ).
  - Its kernels give a ladder of semantics, each a quotient of the bialgebra: chains ⊂ weak ⊂ semiorders ⊂ interval orders ⊂ all.
  - The interval-order and semiorder kernels have not been seen in print.
- **S2S8 II(B).** The ST-trace kernel R_{2+2} gives a counted exchange law: (a;b)∥(c;d) = N + N′ − (a∥c);(b∥d), where N and N′ are the two N-shaped orders on the four tasks. Idempotent concurrent Kleene algebra cannot express it.
- **G5-1.** Logs form a coalgebra morphism exactly when events are keyed.
- **M2-1.** Counted logs are not resumable.

### References already used

The fuller bibliography from before the paper's references were trimmed is
`paper/P17-final-draft-20261712/archive-17-pages-2026-12-20/refs.bib`. It includes:
- Aguiar–Mahajan 2010;
- Aguiar–Ardila;
- Aguiar–Bergeron–Sottile;
- Foissy;
- Fauvet–Foissy–Manchon;
- Kock 2016 and 2017;
- Gambino–Kock;
- Gálvez-Carrillo–Kock–Tonks;
- Carlier;
- Lawvere–Menni;
- Piponi–Yorgey;
- Fahrenberg–Legay;
- Breuer–Klivans.

Read it in Phase 0. The project already knows these sources, so citing them is not a finding. Using one of their theorems for a new consequence is.

`archive-17-pages-2026-12-20/sections/cut-material.tex` already notes that Kock's generating series of binary P-trees has a Faà di Bruno coproduct.

Do not read `specs/P17-dissection.md` whole; it is the large spec. Grep it for definitions.

## 4. Known or ruled out: do not re-find these

- **From the hunt's prior-art list:**
  - Joni–Rota incidence coalgebras;
  - Schmitt (antipode = Möbius);
  - Takeuchi's formula;
  - Aguiar–Bergeron–Sottile (QSym is terminal);
  - Kock 2017 (antichains and the Connes–Kreimer core);
  - Abbott–Altenkirch–Ghani–McBride (∂ for data);
  - McBride;
  - Bird et al. 2013;
  - Cartier–Foata and heaps of pieces;
  - Lodaya–Weil (series-parallel rational languages).
- **Killed in the hunt:**
  - The contraction–extraction cointeraction: an instance of Foissy and Fauvet–Foissy–Manchon (S1-1).
  - "The antipode as undo": a general fact about commutative Hopf algebras (S5).
  - The graded dual: the Joni–Rota/Schmitt incidence algebra (S6).
  - Holes as Hopf modules: standard, and set-level (S7).
  - Provenance of statuses: reduces to ABS/Schmitt (S4).
  - Classification of linear checkpoint semantics: Loday–Ronco plus textbook (S2S8 I).
  - Directed containers and comonads: set-level (M5).
  - A relational B₊ universal property: dead (M4).
  - GSOS for the cell machine: known (M3).
- **Found classical in the latest session:**
  - The conflict splitting for antichains: Hochster's formula, and the state complex is a real moment-angle complex.
  - Execution classes as acyclic orientations: Stanley 1973 and Cartier–Foata.
  - Reciprocity for the schedule polynomial: probably Beck–Bogart–Pham on mixed graphs.
  - "Who went first" 1-cocycles: the projection lemma for traces.
  - A cancellation-free antipode with conflicts: Foissy's double-bialgebra antipode, and Humpert–Martin for graphs.
  - Non-commuting shared-state actions: reduce to the trace monoid.
  - Asphericity: Bestvina–Brady.

## 5. The leverage test: what counts as a result

A candidate counts only if all five of these hold:

1. **A programming-side statement.** It is a theorem about dissection types, pauses, folds, resumption, cursor movement, schedulers, bind and fusion, executions, or semantics quotients. A functional programmer or concurrency theorist could read it.
2. **An imported theorem does work.** Name the theorem (author, year) and the step of the proof where it is used.
   - "X is an instance of Y" is step zero. Continue it to: "therefore, by Y's Theorem n, dissection types satisfy …".
   - If the instance is all you have, read on to the next theorem in Y's paper and ask what it says about types.
3. **Not ornament.** The algebraic, geometric or topological content must matter.
   - For claims about the bialgebra, apply the hunt's set-level shadow test (C-shadow): if the claim survives unchanged with no linear structure (no signs, cancellations, convolution, antipode or coassociativity), it dies.
   - For claims imported from geometry, topology or dynamics, ask whether the imported theorem gives something a direct combinatorial argument does not.
   - Prefer candidates in which the bialgebra itself connects to the imported field. Keep the bialgebra central.
4. **Controls.** Check at least these three:
   - C-lin, a chain: what does the claim say about McBride's dissection?
   - C-anti, an antichain.
   - C-N, the N poset: the claim must be nontrivial there.
5. **A kill test.** State what would refute the claim.

Bonus: **reverse leverage.** The programming side gives combinatorics something back, such as a typed or proof-relevant refinement of an identity, an algorithm, or a new natural class of orders.

## 6. Starter lenses

These are prompts from the previous session. They are starting points, not a menu. Your Phase 1 list must also contain many ideas of your own.

### The user's hunch: take it seriously

Parametrising the three types by the cursor, or moving to labelled types, may add k-cells or other topological structure beyond heaps of pieces. It may point towards higher-categorical Hopf structures, such as Hopf categories. Work out what the cells are, what complex they form, and what algebra acts on it.

### The user's pointer: Aguiar and collaborators

Start from Aguiar–Mahajan, *Monoidal Functors, Species and Hopf Algebras* (2010), and the work that grew from it:
- Hopf monoids in species, whose structure maps are indexed by decompositions I = S ⊔ T of a label set;
- Takeuchi's formula over set compositions;
- characters and Lie monoids, the primitive part, and Cartier–Milnor–Moore for species;
- Hadamard products;
- the **Fock functors**, which are bilax monoidal and send Hopf monoids in species to graded Hopf algebras:
  - the full Fock functor keeps labels;
  - the bosonic one takes coinvariants;
  - the **q-deformed** Fock functors give a one-parameter family of Hopf algebras;
- *Bimonoids for Hyperplane Arrangements* (2020): the Tits product, structure indexed by faces, and Eulerian and Dynkin idempotents;
- Aguiar–Ardila on generalised permutahedra: an antipode read off from faces of polytopes.

Labelled types are species (Joyal; Yorgey's thesis; Piponi–Yorgey; Carette–Uszkay), and positions keyed by occurrence are labels. This is the natural home for the user's labelled-types idea.

Questions to ask:
- Is concurrent dissection a Hopf monoid in species?
- What do the full, bosonic and q-Fock images of it say?
- What does the parameter q measure for a pause?
- What do the arrangement idempotents project the pause states onto?

Before using the Fock functors, read card M2-1 in the hunt handoff. It found that keyed versus autoconcurrent events do not match full versus bosonic Fock.

### A. Derivatives as derivations

1. **Infinitesimal structure.** McBride's ∂ obeys Leibniz's rule, so it is a derivation. Use the standard Hopf machinery:
   - infinitesimal characters;
   - primitives of the graded dual;
   - log and exp in the convolution algebra;
   - the Eulerian idempotent.

   Targets:
   - a Taylor theorem that expresses multi-hole concurrent dissection as an order-twisted exponential of the one-hole part;
   - what the Eulerian idempotent projects pauses onto.
2. **Plugging as pre-Lie insertion.** Filling a hole is insertion. The dual of a commutative connected bialgebra is an enveloping algebra (Milnor–Moore), often of a pre-Lie algebra of insertions (Chapoton–Livernet, Oudom–Guin). Target: the laws of filling holes as a pre-Lie presentation, with a program-side consequence.
3. **Recursive datatypes as Dyson–Schwinger equations.**
   - A datatype μX.F(X) gives a combinatorial Dyson–Schwinger equation X = B₊(F(X)), where B₊ is a Hochschild 1-cocycle.
   - Foissy classified the equations whose solutions generate Hopf subalgebras. See also Bergbauer–Kreimer on Hochschild cohomology.
   - Targets:
     - which datatypes are closed under pausing, i.e. the residual work is again a forest of the same datatype;
     - generating-function or renormalisation-group equations for the pause counts of all values of a datatype.
4. **Differential λ-calculus.** Ehrhard–Regnier Taylor expansion and differential categories (Blute–Cockett–Seely) also expand programs as sums of multi-hole linear substitutions. Use only the programming and semantic side; proof theory is out of scope here. Target: concurrent dissection as an order-constrained Taylor expansion.

### B. Coactions, cocycles and twists that do something

5. **Characters acting on characters.** Do not stop at "this is a cointeraction". Use its theorems: the monoid of characters of the second coproduct acts on the characters of the first (Foissy; Calaque–Ebrahimi-Fard–Manchon on B-series; Bruned–Hairer–Zambotti on renormalisation). Targets: how a semantics or cost model transforms under a program transformation, such as batching tasks into atomic blocks, inlining or coarse-graining.
6. **Comodules and Hopf–Galois objects as normal forms.** S7 died as "standard". The open question is what the fundamental theorem of Hopf modules, or a Hopf–Galois or torsor structure, computes for the frame machine:
   - a canonical basis or normal form of reachable states;
   - a canonical scheduler;
   - whether saved states form a torsor.
7. **Twists, braidings and deformations.**
   - Drinfeld twists are 2-cocycles that change the coproduct and keep the algebra.
   - Hochschild or Cartier cohomology of the coalgebra controls its deformations.
   - Nichols algebras of diagonal type, with braiding q_{ij} recording interference: q_{ii} = −1 means each task runs once, and q_{ij}q_{ji} = 1 means the tasks commute.
   - Heckenberger's classification.
   - Target: encode conflicts in a braiding rather than in an extra graph, and find out what the classification says about execution algebras.

### C. Big theorems of combinatorial Hopf algebra

8. **Even and odd characters.** Use Aguiar–Bergeron–Sottile's even and odd characters, generalised Dehn–Sommerville relations, Eulerian posets, the cd-index (Ehrenborg–Readdy) and the peak algebra (Billera–Hsiao–van Willigenburg).
   - Hook: the paper's uniqueness theorem weights an active position as minus a pending one. That looks like a conjugate character.
   - Target: the linear relations that the pause counts of every program satisfy.
9. **Positivity, real roots and log-concavity.**
   - Results to draw on:
     - Lorentzian polynomials (Brändén–Huh);
     - Chudnovsky–Seymour;
     - the Stanley–Stembridge e-positivity conjecture (reportedly proved by Hikita in 2024; verify);
     - Shareshian–Wachs chromatic quasisymmetric functions;
     - Hessenberg varieties (Brosnan–Chow, Guay-Paquet);
     - Stanley's sink theorem: the e-coefficients of the chromatic symmetric function count acyclic orientations by their number of sinks.
   - Hook: semiorders are a rung of the M1-1 ladder, and unit-interval conflict graphs arise when tasks occupy overlapping time windows.
   - Targets:
     - positivity or unimodality of pause counts by the number of active positions;
     - execution classes counted by their number of initial tasks.
10. **Polytopes for pauses.** This lens follows on from the Aguiar lens above. Target: a cone, fan or polytope whose faces are the pauses, giving a geometric antipode and a polytope for each value of a datatype.
11. **Universal deletion–contraction invariants** (Krajewski–Moffatt–Tanasa on Hopf algebras and Tutte polynomials; Kook–Reiner–Stanton's convolution formula). Read deletion as dropping a dependency or conflict, and contraction as fusing two tasks.
    - Targets: recurrences for program transformations, such as lock elision and task fusion.

### D. Topology, geometry and categorification

12. **Directed topology and higher-dimensional automata (HDAs).** Draw on:
    - Fahrenberg–Johansen–Struth–Ziemiański, interval-order languages of HDAs;
    - Raussen–Ziemiański, trace spaces;
    - Dubut–Goubault–Goubault-Larrecq, natural homology.

    The pause complex is a precubical set.
    - Targets:
      - match the M1-1 ladder with classes of HDA languages;
      - give the coproduct as gluing of HDAs at a cut;
      - a Kleene-type theorem for dissection types.
13. **Categorification.**
    - Tools:
      - chromatic homology (Helme-Guizon–Rong);
      - 0-Hecke actions on linear extensions (Jia Huang);
      - Zelevinsky's positive self-adjoint Hopf (PSH) algebras;
      - Krob–Thibon.
    - Targets:
      - a chain complex of pauses whose Euler characteristic is the Möbius count in the uniqueness theorem (the conflict splitting is a first instance);
      - a tower of algebras whose Grothendieck group K₀ is H or a quotient on the ladder.
14. **Objective and homotopical combinatorics.** Use decomposition spaces (Gálvez-Carrillo–Kock–Tonks), 2-Segal spaces (Dyckerhoff–Kapranov), Hall algebras, and polynomial functors (Kock).
    - Targets:
      - concurrent dissection as the incidence coalgebra of a decomposition space of pause groupoids;
      - objective Möbius inversion giving sign-free bijections that a program could run;
      - a Hall-type algebra dual to cutting, i.e. a sum over extensions.
15. **Hopf categories, Hopf algebroids and weak Hopf algebras** (Batista–Caenepeel–Vercruysse; Böhm–Nill–Szlachányi). The user's cursor idea makes the frame type depend on the cut.
    - Target: dependent concurrent dissection for indexed containers (Altenkirch–Ghani–Hancock–McBride–Morris), and the algebra it carries over the category of cuts.

### E. Native to programming languages and concurrency

16. **Language derivatives for concurrency.** Use Brzozowski and Antimirov derivatives of pomset languages (Kappé–Brunet–Luttik–Silva–Zanasi, "Brzozowski goes concurrent", 2017; pomset automata). Target: dissection as a derivative coalgebra on pomset expressions.
17. **Clowns and jokers as half-coproducts.**
    - Dissection splits a structure into a left part (done) and a right part (pending). Half-shuffles and dendriform splittings do the same to a coproduct (Ebrahimi-Fard–Patras), and they express the moment–cumulant relations of free, Boolean and monotone probability.
    - Independence notions indexed by structure:
      - by graphs: Młotkowski's Λ-freeness; Speicher–Wysoczański;
      - by posets: Wysoczański's bm-independence;
      - by trees: Jekel–Liu.
    - Targets:
      - relations between all pauses and irreducible pauses;
      - which independence notion matches which rung of the ladder.
18. **Choreographies and session types.** Global types have pomset semantics (Guanciale–Tuosto). Target: pausing a choreography; dissection of global types; how projection interacts with cuts.
19. **Codata and completions.** Infinite orders with finite down-sets (streams, infinite trees); the completed bialgebra; characters on infinite executions. Target: concurrent dissection of codata, with productivity as continuity of characters.

### F. Wild cards

20. **Toggles, rowmotion and homomesy.**
    - Sources: the toggle group (Cameron–Fon-Der-Flaass; Striker–Williams), rowmotion on order ideals and antichains, and homomesy (Propp–Roby).
    - The paper's cursor already toggles positions, and an antichain is exactly the work in progress.
    - Propp–Roby show that the size of an antichain is homomesic under rowmotion on products of two chains. The scheduling reading: the average number of tasks in progress over a rowmotion orbit is constant.
    - Rowmotion looks like a maximally parallel step for a computation that repeats, as in software pipelining.
    - Find the bialgebraic hook, or label the card "outside the bialgebra".
21. **Max-plus and Rota–Baxter.**
    - Makespans and critical paths as tropicalised characters.
    - Spitzer and Baxter identities, which come from fluctuation theory and queueing (Lindley's recursion for waiting times).
    - Connes–Kreimer's Birkhoff decomposition.
    - Target: waiting-time or makespan laws for random task durations.
22. **Further fields to force a match with:**
    - knot theory: chord diagrams, and finite-type invariants as characters;
    - statistical mechanics: growth models on J(P), TASEP, hook-length formulas;
    - promotion Markov chains on linear extensions (Ayyer–Klee–Schilling);
    - cyclic sieving;
    - information theory: entropy of executions;
    - Tannakian reconstruction: a semantics as a subgroup or quotient of the character group;
    - motivic or Galois actions on renormalisation Hopf algebras.

## 7. Method

**Phase 0, orientation (bounded).**
- Read §3's files selectively: abstracts, theorem statements, and the hunt handoff. Grep rather than reading whole files.
- Write `notes.md` with two things:
  - the setting in your own words, in at most 15 lines;
  - five operations on the programming side that have no algebraic law yet.

**Phase 1, divergence.**
- Write at least 40 one-line ideas in `raw.md`, unfiltered. Each line has the form: gadget → object on the programming side → hoped-for statement.
- Generate from three stances:
  - **The combinatorialist:** which big theorem about this object do we not yet use?
  - **The programmer:** which operation on types or programs lacks a law?
  - **The stranger:** take a field not named in this file and force a match.
- At least a third of the ideas must come from fields not named in §6.
- A concrete wrong idea is worth more here than a vague safe one.

**Phase 2, selection.**
- Choose 10–12 ideas by the leverage test and write cards (§8).
- Keep at most two cards from any single lens.

**Phase 3, pressure.**
- For each card: attempt the key step by hand, run the controls, and run at most a few small checks.
- Kill freely, and record each kill in `refuted.md` with the control or step that killed it.

**Phase 4, prior art.**
- For the best five survivors, search the literature.
- Record what you searched and found, and a verdict for each: known, partly known, or not found.

**Phase 5, report.** Write `IDEAS.md` (§8). "Nothing survived" is a valid outcome, and you must report it honestly.

## 8. Output

**Files** in `research/leverage/<run>/`:
- `notes.md`
- `raw.md`
- `cards/<n>.md`
- `refuted.md`
- `IDEAS.md`

**Each card contains:**
- Title.
- Imported theorem(s), with authors and years.
- A self-contained statement, with definitions inline.
- What it says on the programming side, in one paragraph.
- Why it goes beyond an identification: what the bare identification does not give.
- Controls: C-lin, C-anti, C-N and the shadow test.
- Status: which steps are proved, which are checked, which are open.
- Kill test.
- Prior art: searches made and the verdict.

**`IDEAS.md`** ranks the survivors. Score each 1–5 on:
- leverage;
- relevance to programming;
- novelty after search;
- feasibility;
- surprise.

Add one paragraph per survivor on the next concrete step: a proof, a small computation, or a Lean statement.

End with three things:
- your judgment of which lens was most productive;
- what you would try in a second run;
- which cards deserve a blind review in the style of `/hunt`.
