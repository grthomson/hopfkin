# P17 paper: notation and terminology

Rules. Use terms of art and cite the source on first use. A working name (right-hand column of
the first table) may appear at most once, as a gloss. Say "bialgebra(ic)" throughout; say "Hopf"
only where an antipode is used: §4's antipode paragraphs and the Faà di Bruno remark.

## Terms

| paper term (cite on first use) | working name (spec, ledger, Lean) | notes |
|---|---|---|
| not started / running / terminated | pending / active / done | Write ∘, ◐, ●. Avoid "in flight" except once, as a gloss for running |
| state; formally a cell of the precubical set of states (higher-dimensional automata; Fahrenberg et al.) | cell | |
| past/future split (split at a down-set) for Δ; a down-set D is the past, its complement the future | checkpoint, configuration | Neutral name used in the paper. Readings (§5 Table "readings"): chains prefix ⊗ suffix; derivations with holes; build systems built ⊗ to build; distributed systems consistent cut / global snapshot (Chandy–Lamport 1985) ⊗ remaining work. "Consistent cut"/"checkpoint" only for the distributed-systems reading |
| dissection (McBride 2008) | dissection | A state with exactly one running event |
| typed hole (Hazel: Omar et al. 2019) | hole | |
| interleaving trace / step trace / ST-trace | interleaving log / step log / pointer-ST log | ST-traces: Aceto 1991; van Glabbeek–Vaandrager |
| split trace (van Glabbeek–Vaandrager) | start/finish log without pointers (SF) | |
| fragment of the linear-time spectrum for true concurrency (van Glabbeek 1990; van Glabbeek–Goltz 2001) | the ladder | |
| log with unique event identifiers | keyed log | Keys = activity ids, request ids |
| autoconcurrency | same-label concurrency | Two concurrent events with one label |
| bounded concurrency of degree k | k workers | |
| dynamic software updating (Hicks–Nettles 2005); safe update at an update point | migration; admissible change | |
| dynamic dependencies (Mokhov–Mitchell–Peyton Jones 2018/2020) | growth / discovery | |
| grouping into atomic blocks | chunking, grouping coproduct δ | |
| inlining along modules (modular decomposition; Gallai) | module inlining ∘, lexicographic sum | |
| bialgebra of dependency orders | the P17 bialgebra | Hopf only with an antipode |

| hole (McBride) | — | §3 only: the position of a running event in a dissection. Distinct from the typed holes ?u of §2 |

## Objects and notation

- **N, N′.** The N: a<b, c<d, a<d (the smallest order that is neither ∥ nor ; of smaller ones). N′ is its mirror c<b. On W, W[a<d] = N and W[c<b] = N′.
- **conc(x).** The events incomparable to x.
- **Execution class.** The set of complete runs connected by swaps of adjacent independent steps.
- **Container vocabulary** (§3 division, Remark on containers):
  - a series-parallel description p is a container whose shapes σ are programs and whose positions Pos(σ) are their events;
  - its extension is p X = Σ_σ X^{Pos(σ)};
  - ◁ₖp X: the shapes with k minimal positions, with an X at each non-minimal one;
  - p∘q: inlining along modules, each event e replaced by a block q_e;
  - (superseded in the paper by payloads, below).
- **Payloads (paper §4.2).** A payload triple X = (X_∘, X_◐, X_●) (§2, Def "naturality in payloads"; natural families are written α). F_P(X) = ⊔_{s ∈ St(P)} Π_{x ∈ E_P} X_{s(x)}, elements (s, φ); F^k_P(X): s ∈ St_k(P); F^+_P(X): s ≠ ∘^P. λ_∥, λ_; are the bijections of Prop "payload rules". Equivalently F_P(X) ⊆ (⊔_u X_u)^{E_P}, the maps whose status part is a state.
- **§5 symbols.** Seam state: (●^P, ∘^Q) in P;Q. Δ, ε (counit), S (antipode), ζ, μ_{J(P)}; B₊(P) = P;[o]; forest (every ↑x a chain); grouping ∼, P/∼, P|∼, δ, ε_δ, m^{1,3}; characters β, β′, Φ_β, ν = ε_δ⁻¹; composition P∘(Q_e) (nonempty blocks; "inlining along modules" when the blocks are the classes of a module grouping); block status map blk; module; P^∼ = (P/∼)∘(P|K); division state h_P; min(P) (§2). In §4, run(s) is the running event of a dissection and θ, θ′ the substitution bijections (renamed from ε(s), η to free ε, η for Hopf notation). In §2, ↓U (U ⊆ E_P).
- **Other §4 symbols.** Reach(P) reachable maps; κ(s) = s⁻¹(●); χ_D; q_i the dissections of C_n; τ⁺(x), τ⁻(x) start/termination step indices (inside the square proof only); N = W[a<d], N′ = W[c<b]. Subsets of E_P are written Y (X is reserved for payloads).
- **Window family.** Time windows [l, r). A pair is allowed when the first closes before the second opens. Proper (FIFO): no window strictly inside another, endpoints distinct. Good status relations = proper window families.

- **Program / dependency order.** A finite strict partial order P = (E, <). Events carry labels λ: E → Σ (effects, activity types) and, where stated, keys (unique identifiers). Labels and keys are orthogonal to the state rules.
- **Statuses.** S = {∘, ◐, ●} (not started, running, terminated), ordered ∘ < ◐ < ●. Allowed pairs for x < y: if y ≠ ∘ then x = ●.
- **State.** s: E → S with x < y, s(y) ≠ ∘ ⇒ s(x) = ●. St(P) is the set of states. Equivalently, an order-preserving map P → S landing in the allowed pairs (state classifier).
- **St_k(P).** States with exactly k running events (paper §4, Def 4.1).
- **Consistent cut.** A state in St_0(P). κ(s) = s⁻¹(●) is a bijection St_0(P) → J(P) (Lemma "cuts"), inverse D ↦ χ_D. J(P) is the set of down-sets, ordered by inclusion; prose may say "the cut D" for χ_D.
- **Dissection.** A state in St_1(P). (Earlier drafts wrote ∂P; the paper uses St_1(P) only.)
- **Map notation (paper §2).** s|_X restriction, s⁻¹(u) preimage, s{x↦u} update (not s[x↦u]: brackets are reserved for P[r]), s ⊔ t gluing, u^E constant map. res / glue are the maps of Thm "state rules"; θ, η the substitution bijections; γ, γ′ the growth bijections; ε(s) the running event of a dissection. ρ is reserved for the 2+2 relation and Φ for trace series.
- **Composition.** P ∥ Q is the disjoint union. P ; Q is the ordinal sum: every event of P is below every event of Q. B₊(P) = P ; [x] (a single event on top). Never write • for an event.
- **Restriction.** P|D is the induced suborder on D. The residual at a cut D is P|Dᶜ.
- **Machine.** Steps: start an enabled event (∘ → ◐, all predecessors ●) and terminate a running one (◐ → ●). A state is reachable if some run from the all-∘ state reaches it.
- **§5 organisation.** One space H; two compositions ∥, ;; three splittings: time Δ (past/future split), granularity δ (groupings), space Δ_res (all subsets). (H, ∥, ;, Δ) is a 2-As bialgebra (Loday–Ronco 2006; not the 1998 planar-binary-tree algebra); (H, ∥, Δ, δ) a double bialgebra (Foissy); (H, ;, Δ_res) the graded dual of (H, ∥, Δ) under ext. Programs: (H, ∥, ;, Δ); observations: (H, ;, Δ_res). ω_P(n): executions in n synchronous rounds (strict maps to {1..n}).
- **Coproduct (past/future split).** Δ(P) = Σ_{D ∈ J(P)} P|D ⊗ P|Dᶜ. Counit: P ↦ [P = ∅]. Product: ∥.
- **Space splitting.** Δ_res(P) = Σ_{Y ⊆ E_P} P|Y ⊗ P|Yᶜ.
- **Pairing.** ext(P, Q) = #{order-preserving bijections P → Q}: the ways P is observed with shape Q (Malvenuto–Reutenauer). ∥ dual to Δ_res, Δ dual to ;. For a class C of observation shapes, K_C = ⋂_{Q ∈ C} ker ext(·, Q) is the equational theory of the trace semantics that sees C.
- **Shape classes.** Chains ⊂ weak orders ⊂ semiorders ⊂ interval orders. An interval order is (2+2)-free (Fishburn). I_w is the interval order of an ST-trace w.
- **2+2 relation.** For an induced 2+2 (a<b, c<d, otherwise incomparable): ρ = P − P[a<d] − P[c<b] + P[a<d, c<b], with P[r] the transitive closure of P plus r.
- **Trace series.** Φ_f(P) = Σ_w (number of runs of P with log w in format f) · w.
- **Expansion law (Milner).** For incomparable x, y: P = P[x<y] + P[y<x] (bounded concurrency 1). Aₖ is the k-antichain.
- **Growth.** grow_S(P) adds one event above ↓S (and nothing above it).
- **Grouping coproduct δ.** Sum over equivalences ∼ with connected convex classes and acyclic quotient: δ(P) = Σ_∼ P/∼ ⊗ ∥_{K ∈ P/∼} P|K.
- **Inlining along modules.** P ∘ (Q_x)_x substitutes Q_x for each event x (lexicographic sum).

## Core calculus (§2; paper.md §3)

- Terms t (constants, pairs, boxes, letbox, effects `eff k t`, holes ?u^i, …). Big-step evaluation t ⇓ r ▷ ℓ with an effect context: bound(u) is the set of labels a hole's code may fire, and I is a symmetric independence relation on labels.
- **⊕ / premise join ⋈.** In the pair rule (⊕ in the paper), the premises are joined by ⋈. ⋈ = ∥ when the second component's effects are independent of the first's pending footprint (run ahead), and ⋈ = ; otherwise (block). Evaluation contexts: under ;, E ⊕ e and v ⊕ E; under ∥, E ⊕ e and e ⊕ E, with no side condition.
- **Dependency order of a derivation.** Its events are rule instances (effect firings). Children come before parents. Between sibling subderivations the order is the one their ⋈ says. (New definition for this paper; not mechanised.)
- **Effect histories.** Mazurkiewicz traces over I (Diekert–Rozenberg). I-consistent order: concurrent events have independent or equal labels.

## Δ12 definitions, restated

- **Reachable state.** A state reachable from the all-not-started state. Reachability theorem: the reachable states are exactly St(P). The reachable states with nothing running are exactly J(P).
- **Keys.** Unique event identifiers that persist across executions and code versions (activity ids, request ids).
- **Order change.** Replacing P by P′ on the same keyed events (possibly with new events added) while an execution is at a state s of P.
- **Safe update at s** (admissible at s). s, read along keys, is a state of P′. Equivalently, s is reachable in P′.
- **Safe update for all executions** (migration). Safe at every state of P.
- **Growth step.** P′ = grow_S(P). **Discovery:** a growth step at a state where ↓S is terminated. This models dynamic dependencies discovered by finished work.
- **Dynamic execution.** A path through states in which each step is a machine step or a safe update. Its log is the keyed ST-trace of its machine steps plus a marker for each update.
