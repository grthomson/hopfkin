# P17 paper: outline, writing standard, proof plan

Title: *Many Holes at Once: The Bialgebra of Running Programs*.
Target: JLAMP, possibly via RAMiCS first. The spine is McBride and holes; the spectrum and updates are the payoff.
Source: `paper/P17/` (LaTeX, elsarticle). Terms: `P17-notation.md`. Status: `P17-theorems.md` (the ledger wins).

**Consolidation (2026-12-12).** This outline supersedes all earlier section briefs for §2–§8.
- **Process.**
  - No new prose while a decision about that section is pending.
  - Revise §2–§6 in one pass after this outline is approved; then write §7 and §8.
  - The build fails on undefined citations or references.
- **Page budget** (preprint, total ≤ 35 pp with references): §1 ≈1, §2 2, §3 3, §4 5, §5 6, §6 4, §7 5, §8 4, §9 2, §10 2, §11 1. paper-reviewer checks the budget per section.

## Writing standard
- **Lead with ideas.** Applications come as consequences.
- **Voice: sober and precise.** This replaces the earlier "McBride tradition / occasional wit" instruction.
  - "We" is fine.
  - No metaphors or flourishes (e.g. "in disguise", "the whole of the semantics", "stop reading positions").
  - No evaluative adjectives.
  - At most one plain motivating paragraph per section.
  - No "What we now know" heading: use an unnumbered closing paragraph, or none.
  - Never "In this section we…".
  - Mention McBride's clowns/jokers once, when citing; use terminated / not started thereafter.
  - Systems (Temporal, JSON-RPC/MCP) appear as evidence that the theorems describe practice, never as an opening.

## Statement and proof standard
- **Statements.**
  - Theorems state equalities of sets, or explicit named bijections (give the map), not "≅" with unions.
  - Disjoint union is ⊔. Never mix + with set difference.
  - §2 states once that every construction commutes with order isomorphisms (so everything descends to isomorphism classes, as H needs). Do not say "natural" elsewhere unless it matters.
- **Selection.** A result goes in the paper only if a later section uses it, or it is a headline. Supporting facts stay in Lean and are listed by name in Appendix B. No paragraph that restates a result just proved.
- **Length.** Each section within 120% of its target.
- **Space follows novelty.** "Routine facts about orders, down-sets and states are mechanised in Lean (Appendix B); we state them and give proofs only where the argument is new or instructive." (This sentence is in §2.)
  - Routine facts go in prose, without an environment; a fact cited by later proofs gets a numbered equation (e.g. `eq:added`, `eq:jcomp`, `eq:jinterval`).
  - Routine theorems get a statement plus a one-line proof or a citation. Full proofs only for new arguments (e.g. the square, antipode by grouping, the resumption failures, keyed sufficiency).
- **Bijection proofs (when a full proof is given):** define both maps, show each is well defined, and show they are mutually inverse.
- **Symbols.**
  - No symbol is reused with two meanings: start and termination times are τ⁺(x) and τ⁻(x).
  - The one-event order is [x], never • (which clashes with ●) and never 1 (the unit of H).
  - No forward use of undefined objects. Every new symbol is defined at first use, in a Definition. Later sections use only §2's notation plus their own Definitions.
- **Mechanisation:** one uniform footnote per result ("Mechanised: file, names" / "Checked for n ≤ k"). A result without a footnote is proved in the text; never write "Proved here" / "not mechanised". No per-section mechanisation paragraph as well.
- **Informal readings (§6–§8).** Theorems whose meaning is not self-evident (main ST theorem, keyed logs, update criterion, dynamic execution) get one informal sentence in the theorem's lead-in. No separate "Read for a system:" paragraphs.
- **Form:** a mathematics-and-PL paper, not a ledger.
  - Prose paragraphs, with definitions in mathematical notation.
  - Numbered Definitions, Theorems, Propositions and Examples, with proofs.
  - Bullet lists only for genuinely parallel items.
- **No Lean identifiers in the main text.** Each theorem gets one footnote: "Mechanised: <file>, <name>", "Proved on paper", or "Checked for n ≤ k". The full name map goes in Appendix B.
- **Every theorem has:**
  1. an informal sentence saying what it means for a programmer;
  2. a precise statement in mathematical notation;
  3. a proof, sketch or citation, as in the proof plan;
  4. an example or figure, or a pointer to the running example.
- Explain why each result holds, not only that it does. Each section closes with what the reader now knows.
- **Sources.** Write proofs from the written derivations, rewritten as readable proofs, not pasted:
  - main theorem: `research/hunt/review/S2S8/reproof.md`;
  - square: `research/hunt/lines/G4/`;
  - frame: `research/hunt/lines/M1/derivations.md`;
  - cointeraction and no-go: `research/hunt/lines/S1/derivations.md`;
  - `lines/G2/`, `lines/G5/`, `lines/M2/derivations.md`;
  - the Lean files, for structure.
- **Citations.** Mark every citation not read in full with a `% not read in full` comment at the `\cite`, and list them in §9.
- **FP framing.** Use types, functors, fixpoints, F-algebras, catamorphisms and natural transformations wherever they apply:
  - §2: recap;
  - §3: the dependency order of a derivation is a fold;
  - §4: the payload rules are natural isomorphisms of functors;
  - §5: composition is composition of functors; recursion;
  - §6: semantics are algebras, Φ is a catamorphism.
- **Terminology, one meaning each** (fixed in `P17-notation.md` once approved):
  - *semantics* (or *algebra*): a meaning of whole programs;
  - *log*: the run-level record of a partial run (start/terminate entries, possibly keyed);
  - *trace*: interleaving, step, ST- or Mazurkiewicz traces, as semantics (§7);
  - Δ is the *past/future split*; "consistent cut"/"checkpoint" only in the distributed-systems reading.

## Proof standard (applies to §§4–6 in the revision pass and to all later sections)
1. Every proof opens with one sentence, "Idea: …", saying why the result holds.
2. Structure: numbered steps or displayed cases; each step is one claim plus one justification. No run-on paragraphs of case analysis.
3. Use our own results to shorten proofs:
   - Thm 6.5 follows from Thm 6.3 plus witnesses;
   - the antipode results are two displayed lines from the convolution identity.
   An argument used twice becomes a lemma.
4. Witnesses and counterexamples go in a small table or figure, not prose.
5. Length:
   - headline theorems (state rules, square, split laws, keyed logs, main ST theorem, update criterion, recursion theorem): ≤ ⅓ page;
   - everything else: ≤ 6 lines, or "Idea" plus a Lean footnote.
   - A "proof sketch" over 6 lines is not allowed.
6. Elementary verifications (counting, small-case enumerations) are stated as facts with a Lean or checker footnote, not proved by hand.
7. Key identities and bijections are displayed; no inline index juggling.

Models:
- **Thm 6.5 as a table.** Idea: by Thm 6.3 splits are a function of the semantics, so equal semantics force equal remainders after one-event cuts. The witness table has three rows:
  - (i) a∥(a;b) vs a;(a∥b): interleavings {aab, aba}; remainders a;b vs a∥b;
  - (ii) a;(a∥a) vs (a∥a);a: counted 2·aaa; remainders a∥a vs a;a;
  - (iii) t₁ vs t₂: steps (compositions of 6 into parts ≤ 3, checked in Lean); remainders with 3 vs 2 minimal events.
- **Thm 4.11 (square) in three steps.** Idea: escaping both refinements needs d ahead of a and b ahead of c, and the two chains forbid both at once.
  - Orders: a cycle through both new pairs would force d ≤ c.
  - States: each refinement adds one condition; violating (a, d) forces (c, b).
  - Runs: τ⁺(d) < τ⁻(a) < τ⁺(b) < τ⁻(c) < τ⁺(d).

paper-reviewer flags:
- proofs without an Idea line;
- run-on case analysis;
- sketches over 6 lines;
- hand proofs of mechanised enumerations;
- re-derivations of earlier theorems;
- terminology that disagrees with the notation file;
- sections over their page budget.

## Running example W
W = (a;b) ∥ (c;d): two independent two-step threads, for example fetching and answering two tickets. Only §2 has a hole (in b).

| section | what W shows |
|---|---|
| §2 | Hole b = ?u, bound(u) = {send}; d = eff log, c = eff fetch with fetch I send. If log I send, the second premise runs ahead and dep = (a;?u) ∥ (c;d); otherwise it blocks and dep = (a;?u) ; (c;d). |
| §3 | 25 states (5×5), 9 consistent cuts, 12 dissections, 4 states with two events running (F1); the square on W (F4). |
| §4 | Δ(W), and the K4 table read on W. |
| §5 | One label. After the log "start, terminate, start", did the second start continue the same thread or begin the other one? The two states are not isomorphic, and every unkeyed format, ST-traces included, fails here. Keys answer it. "start, start, terminate" loses only identity: the two states are swapped by W's symmetry. |
| §6 | W is the 2+2: Φ_ST(W) = Φ_ST(N) + Φ_ST(N′) − Φ_ST((a∥c);(b∥d)) (F6). |
| §7 | Safe: drop a<b, or add a<d at a state with a terminated. Unsafe: add a<d with d and a running. Marker needed: a history that terminated d before a (F7). |

## Figures (standalone TikZ in `paper/P17/figures/`)

| figure | section | content |
|---|---|---|
| F1 | §3 | W's 25 states as a 5×5 grid, shaded by number of running events. Generated by the Haskell checker. |
| F2 | §2 | Example 2.6's derivation, both outcomes. |
| F3 | §4 | The ; seam: St(P;Q) as two state spaces glued at one state; Δ(W). |
| F4 | §3 | The square on W: the two refinements' state spaces covering the grid, and their overlap. Generated. |
| F5 | §6 | The spectrum: shape classes, formats and kernels. |
| F6 | §6 | The 2+2 relation on W as Hasse diagrams. |
| F7 | §7 | Safe and unsafe updates on W's grid. Generated. |
| F8 | §4 (optional) | Groupings of a small order, and the antipode formula. |

## Proof plan
full = complete proof in the text; sketch = key steps; cite = reference only.

| result | treatment |
|---|---|
| three-rule state theorem (natural isomorphisms) | headline, ≤ ⅓ p |
| reachability | Idea + Lean |
| counting laws | stated as consequences, no proofs |
| square | headline, three steps (model above) |
| 2-As, bialgebra, cocycle, forests (CK, CEFM) | ≤ 6 lines each |
| cointeraction / double bialgebra | Idea + numbered steps + checked footnote |
| synchronous rounds (Q[X]), duality (ext) | ≤ 6 lines each |
| antipode, Möbius, antipode by grouping, Lagrange | one remark, two displayed lines |
| composition, many-hole chain rule, division | Idea + Lean |
| composition dichotomy | Idea + witness table |
| recursion theorem (machine states as a fixpoint) | headline, ≤ ⅓ p |
| split laws (Thm 6.3) | headline |
| failures (Thm 6.5) | witness table (model above) |
| keyed logs | headline |
| main ST theorem | headline, four steps; bridge lemma as Idea |
| frame and spectrum | Idea + cite Malvenuto–Reutenauer |
| bounded concurrency, split traces, FIFO | stated, checked, no proof |
| update criterion | headline |
| dynamic execution | Idea + Lean |

---

## §1 Introduction (1.2k; written last)
**Puzzle.** McBride's dissection splits a structure around one hole into done and to-do. That is a sequential picture. What replaces left and right when a program runs in parallel and several holes are open at once?

**Arc.**
1. McBride: derivatives as one-hole contexts, dissection as done/to-do. It breaks under parallelism.
2. The dependency order replaces left/right.
   - States are not started / running / terminated.
   - ∥ multiplies states, and ; glues them at one seam.
   - Counting gives a bialgebra: its product runs programs side by side, and its coproduct cuts a run into finished ⊗ remaining.
   - Rule nodes are Connes–Kreimer cocycles.
3. Punchline: the coproduct is a checkpoint, so the bialgebra laws are the laws of pausing and resuming. They answer three questions exactly:
   - what a log must record: identity, not time;
   - what cheaper logs confuse: Milner's expansion law with one worker, and a single 2+2 law for ST-traces, a counted exchange law that concurrent Kleene algebra cannot state;
   - which code changes are safe mid-run: change the future, never the past.
4. Evidence, two sentences: Temporal histories and JSON-RPC ids already record exactly what the necessity theorem demands.
5. Contributions with status (mechanised / proved / checked), then one short honest-positioning paragraph. The known algebra is cited (Malvenuto–Reutenauer, Foissy, Féray, Loday–Ronco, Joni–Rota, Schmitt, Calaque–Ebrahimi-Fard–Manchon). Ours is the reading, the necessity and update theorems, the new kernels, and the mechanisation.
6. Paper map.

**Tone reference** (adapt, don't copy blindly): "McBride taught us that the derivative of a datatype is its type of one-hole contexts, and that dissecting a structure splits it, around a hole, into the part already processed and the part still to come. That picture is sequential at heart: left of the hole is done, right of it is pending. Run the program in parallel and it breaks. Several holes are open at once, and position in the syntax no longer tells us what has finished. What replaces left and right is the dependency order. … That coproduct is a checkpoint. The bialgebra laws are therefore the laws of pausing and resuming, and they answer three questions exactly."

## Section briefs §2–§8 (consolidated 2026-12-12; supersede all earlier briefs)

## §2 Preliminaries (2 pp)
- **Orders.**
  - Finite strict orders P = (E_P, <_P), restriction P|Y, P ∥ Q, P ; Q, P[r], [x].
  - Induced 2+2; J(P); min(P); linear extensions.
- **Naturality.** One sentence: every construction commutes with order isomorphisms, so everything descends to H.
- **Statuses.** S = {∘ < ◐ < ●}; allowed relation A, with transitivity in prose. Payload triples X = (X_●, X_◐, X_∘).
- **H.** The span of isomorphism classes of orders.
- **FP recap (≈ ½ p, new).**
  - Polynomial functors and bifunctors F(A, R), with element and recursive positions; containers (Abbott–Altenkirch–Ghani–McBride 2005).
  - μF as the initial F-algebra; fmap.
  - An F-algebra φ : F B → B, and cata φ as the unique algebra morphism μF → B (Meijer–Fokkinga–Paterson 1991; Gibbons 2007, datatype-generic programming).
  - Natural transformations and isomorphisms.
  - McBride's derivative and dissection (McBride 2001, 2008); clowns/jokers named once.
  - Verify DOIs; mark not read in full.
- The sentence on routine facts being mechanised.

## §3 The Core calculus (3 pp)
- Core evaluates around typed holes. The pair rule joins its premises by ⋈ (∥ if the second premise's labels are independent of the first's pending footprint, ; otherwise). Rules in mathpartir.
- **Def:** terms and t ⇓ r ▷ ℓ (fragment); ⋈; evaluation contexts.
- **Def (FP):** the dependency order of a derivation is a fold over the derivation tree. The algebra combines the children by their ⋈ and grafts the rule's event on top (B₊). This is the same shape as §5.6.
- **Prop:** dep(𝒟) is series-parallel, and its ∥-nodes are the run-ahead instances. Idea: induction, i.e. the fold. ≤ 6 lines.
- **Example:** W with the hole in the first thread (F2). Remark: event-level dependence is future work.
- Resumption after fill is cited from the Core paper, not reproved. Fix the HopfkinCore citation.

## §4 States of a running program (5 pp)
- **Def:** state, machine, reachable.
- **Payload functor** F_P(X) = ⊔_{s ∈ St P} Π_x X_{s(x)}.
- **Thm (state rules), stated as natural isomorphisms of functors** (headline):
  - F_[x] ≅ X_● + X_◐ + X_∘;
  - F_{P∥Q} ≅ F_P × F_Q;
  - F_{P;Q} ≅ F_P^{≠●} · X_∘^{E_Q} ⊔ X_●^{E_P} · F_Q, glued at the seam.
  - Counts are specialisations and need no proofs.
- **Reachability** with κ: St_0 ≅ J(P). Idea + Lean.
- **Dissections.** McBride on chains: q_i, clowns = terminated, jokers = not started.
- **Substitution**; restriction lemma in prose; eq:added.
- **Square** in three steps (model). F4.
- Growth moves to §8.

## §5 One space, two compositions, three splittings (6 pp)
**5.1 Overview (≈ 1 p).**
- One space H; two compositions ∥, ;; three splittings: time Δ (past/future split at a down-set), granularity δ (groupings into atomic blocks), space Δ_res (all subsets).
- Compatibilities stated once:
  - (∥, Δ) connected bialgebra, hence Hopf;
  - (;, Δ) unital infinitesimal, so (H, ∥, ;, Δ) is a 2-As bialgebra (Loday–Ronco 2006);
  - (∥, δ) bialgebra in cointeraction with Δ: a double bialgebra (Foissy);
  - (;, Δ_res) is the graded dual of (∥, Δ) under ext (Malvenuto–Reutenauer).
- Pairwise interactions as the theorems:
  - time × composition: multiplicativity, the infinitesimal law, 2-As;
  - time × granularity: cointeraction;
  - time × space: duality → spectrum (§7);
  - granularity × composition: chain rule, dichotomy.
- **Readings table** for Δ: chains (prefix ⊗ suffix; a dissection is a split with one running event at the seam); derivations with holes (completed subderivations ⊗ remaining derivation; CK pruned ⊗ trunk); build systems (built ⊗ to build); distributed systems (snapshot ⊗ remaining work).
- **Dictionary table.**
  - Rows chains and their ∥-products / forests / all orders, by columns Δ / δ:
    - deconcatenation (Sym) / Faà di Bruno;
    - Connes–Kreimer with the B₊ cocycle / Calaque–Ebrahimi-Fard–Manchon extraction–contraction;
    - past/future split (cf. Schmitt, Malvenuto–Reutenauer, FFM) / groupings (cf. FFM, Foissy).
  - Plus a 2-As row and a duality row.
  - The incidence-coalgebra reading (Joni–Rota, Schmitt) is one sentence.
  - No subsection per named algebra.

**5.2 Time (≈ 1 p).**
- Def Δ; Thm bialgebra; Prop seq; Thm 2-As.
- Series-parallel orders: free for commutative ∥, not free 2-As; compare Foissy 1101.5231, stating what differs; not the 1998 planar-binary-tree algebra.
- Cocycle; forests = Connes–Kreimer; Ex Δ(W).

**5.3 Granularity (≈ 1 p).**
- Def groupings; Thm cointeraction = double bialgebra (Idea + steps).
- Prop forests (CEFM).
- Prop synchronous rounds: the unique double-bialgebra morphism to Q[X] is the strict order polynomial; Δ ↔ X+Y, δ ↔ XY.
- QSym (Aguiar–Bergeron–Sottile), one sentence.
- **Remark (antipode):** Möbius via Takeuchi and Hall; antipode by grouping in two displayed lines from the convolution identity; multiplicative and Lagrange inversion on chains.

**5.4 Programs and observations (≈ ½ p).**
- Def Δ_res and ext. Thm duality: ∥ dual to Δ_res, Δ dual to ;, perfect pairing.
- Each trace semantics is P ↦ (ext(P, Q))_{Q ∈ C} for a class C of observation shapes, and its equational theory is the kernel K_C, used in §7.

**5.5 Composition (≈ 1 p).**
- Def P∘(Q_e); Thm comp.
- **Many-hole chain rule:** τ_{P∘Q} ≅ τ_P ∘ τ_Q, with τ_Q(X) = (X_●^{E_Q}, F_Q^{mid}(X), X_∘^{E_Q}); F_{P∘Q} ≅ F_P ∘ τ_Q. Mechanised: ChainRule.lean. One running event gives McBride's chain rule.
- Faà di Bruno on chains (δ is dual to composition of series).
- Antichain division; dichotomy (witness table).
- Code figure Cel.

**5.6 Recursive datatypes and catamorphisms (≈ 1 p, Δ15).**
- Ordered bifunctors; μ; cata.
- Dependency order of a catamorphism run = B₊ ∘ composition: the CK cocycle is the order-level shadow of applying an algebra.
- **Recursion theorem (headline):** machine states ≅ Fr_{B,R} = μZ. R × F(A,B) ⊔ Σ_s F⁺_s(μF, Z, B), exact at B = μF.
- Chain shapes with one running event: List(∂F(B, μF)) × F(A,B) × R, McBride's stack; under ∥, a tree of frames.
- pcata: correct and resumable. Haskell figure (base bifunctor, Fix, Frame, pcata signature); binary-tree example.
- Greatest fixpoints are open (§11).

## §6 Resumption (4 pp)
- **Semantics as algebras.** Terms over the signature (labels, ∥, ;). A semantics is an algebra M for the signature; Φ_M is the catamorphism from the initial term algebra.
- **Two questions, named and separated:**
  - (Q1) *resumable semantics*: Φ(t) determines the splits of t.
    - Thm 6.3: split laws = the coproduct laws of §5 read on M (headline).
    - Thm 6.5: interleaving, counted and step semantics are not resumable (Thm 6.3 + witness table).
    - Remark on minimality: checked.
  - (Q2) *recoverable logs*: the log of a partial run determines its state.
    - Thm keyed (headline): keyed logs suffice, and are necessary under autoconcurrency.
    - ST-traces and Mazurkiewicz (Prop trace-logs, Idea + Lean).
    - W-crash and C1 numbers.
- Informal reading inside each theorem's lead-in; no "Read for a system:" paragraphs.
- Fix citations Aceto 1991 and Diekert–Rozenberg.
- Thm 6.5(iii): stated with a Lean footnote; no hand count.

## §7 What traces identify (5 pp)
- Uses ext and K_C from §5.4. Setting: one label, as mechanised; the labelled case is not checked.
- Frame (Idea + cite Malvenuto–Reutenauer).
- Bridge lemma (Idea).
- Main theorem: ker Φ_ST = span of the 2+2 relations, with interval orders a basis of the quotient (headline, four steps).
- Spectrum: chains / weak orders / semiorders / interval orders, with kernels (F5).
- Bounded concurrency (Milner's expansion law at k = 1); split traces; exchange law on W (F6); Conj (ST separates SP); checker.

## §8 Changing running programs (4 pp)
- Update criterion St P ⊆ St P′ ⇔ <_{P′} ⊆ <_P (headline).
- Safe at s ⇔ s reachable in P′.
- Growth (moved from §4) and discovery; dynamic execution (Idea + Lean); per-component check; F7; marker statistics.
- BSalC dynamic dependencies.

## §9 Evaluation (1.0k)
**Puzzle.** The theorems say what must be logged. What does that cost, and does it matter on a real build?

**Content.** B and C1–C5 (ledger §11), as tables. It closes with what the measurements do not show: timeouts, retries, scale.

## §10 Related work (1.3k)
- **McBride's line:** derivatives, dissection, containers (Abbott–Altenkirch–Ghani–McBride), zippers (Huet) as defunctionalised continuations (Danvy), Kock's polynomial functors.
- **Kleene algebra and pomsets:** CKA (Hoare–Möller–Struth–Wehrman), Kappé et al. (pomset languages, series-parallel rational expressions).
- **Poset Hopf algebras:** Malvenuto–Reutenauer, Foissy, Féray, Aguiar–Bergeron–Sottile, Schmitt, Loday–Ronco, Joni–Rota, Calaque–Ebrahimi-Fard–Manchon, Fauvet–Foissy–Manchon.
- **True concurrency:** van Glabbeek–Vaandrager, van Glabbeek–Goltz, HDA (FJSZ), Janicki–Koutny, event structures.
- **Ludics and L-nets:** Girard, Faggian–Maurel.
- **Dynamic software updating.**
- **Durable execution and tracing:** Temporal, Chandy–Lamport.
- **Containers as interaction:** Hancock–Setzer, Videla.
- **Build Systems à la Carte.**

Mark every citation not read in full.

## §11 Open problems; appendices (0.7k)
**Open problems.**
- Classify compositional observations beyond shape classes.
- Conj 6.11.
- Do the four unkeyed formats always fail on the same programs (C1)?
- The coproduct form of A5.
- Values in A4.
- A polynomial checker.
- The labelled main theorem.
- Event-level dependence in Core (Remark 2.7).

**Appendix A** (remarks): Turi–Plotkin; not initial; not the free applicative; no Selective counterpart; directed container (Uustalu–Vene; Hancock tensor).

**Appendix B:** mechanisation map.
