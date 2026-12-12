# M3-1 prior-art review

**Verdict: weakened.**
- Item 1 (GSOS): stands as a correct statement, but it is an instance of known material. ST operational semantics with
  start/end-split labels, extended syntax for in-progress actions, and position pointers built from left/right paths
  all predate it. The "annotation is needed" witness is a folklore observation from that literature.
- Item 2 (in-flight kernel): stands as an easy corollary, not a new method. For k = 0 it is Fishburn plus a
  straightening (inclusion–exclusion) argument of Stanley's fundamental-lemma kind. The marked objects are already
  known: they are interval ipomsets with a source interface. I could not recall the linear kernel / basis statement
  for the marked case (or for k = 0) appearing verbatim in the literature.
- Item 3 (congruence): an instance of the weighted/linear GSOS (behavioural differential equation) congruence theorem.
  The coideal half is the standard derivative-closure property of series under deconcatenation. Neither half adds
  theory beyond its instance.

No web access: all citations below are from memory. [exact] = I am confident of the author, title, and the result
attributed. [general] = I am confident the result is in that body of work, but not of the precise paper, statement,
or numbering. No theorem numbers are given.

## Item 1: Cell machine as a positive GSOS with pointer labels
- ST-bisimulation and the split of actions into start/end: van Glabbeek–Vaandrager, "Petri net models for
  algebraic theories of concurrency" (PARLE 1987) [exact]. Also "The difference between splitting in n and n+1"
  (Inf. Comput. 1997) [exact].
- Extended syntax with in-progress constants (a⁺ style) and an axiomatisation of ST-bisimulation:
  Busi–van Glabbeek–Gorrieri, "Axiomatising ST-bisimulation equivalence" (PROCOMET 1994) [general as to the exact
  notation]. Aceto–Hennessy, "Towards action-refinement in process algebras" (Inf. Comput. 1993) [exact title],
  timed/split semantics with start/finish events [general]. Gorrieri–Laneve, "Split and ST bisimulation semantics"
  (Inf. Comput. 1995) [exact title].
- Pointer labels: Bravetti–Gorrieri give an ST operational semantics in which each end event carries a pointer to
  its start. The pointer is a static path of left/right moves through the parallel structure, and the point of it is
  to avoid dynamic names (EXPRESS'99 / ENTCS, and "Deciding and axiomatizing weak ST bisimulation for a process
  algebra with recursion and action refinement", ACM TOCL 2002) [general on the venue/title pairing; the
  left/right-pointer technique itself I am fairly confident of]. The card's m ∈ {L,R}* annotation of ∥ is the
  dual bookkeeping. It keeps start-order indices (dynamic-name style labels −i) and stores the map
  index ↦ side-path in the operator. Static pointers (labels carrying the path) and dynamic names (labels carrying an
  index, with the name state held in the term) are the two known options. The card's choice is the second, and the
  annotation is where the name state lives. The C-prior guess "likely close" is right.
- "No LTS on plain {atoms, ∥, ;} with index labels" is the standard reason both techniques extend the syntax (a⁺
  terms, or name-annotated terms) [general]. The witness a⁺ ∥ b⁺ is the usual one.
- GSOS format: Bloom–Istrail–Meyer, "Bisimulation can't be traced" (JACM 1995) [exact]. Turi–Plotkin, "Towards a
  mathematical operational semantics" (LICS 1997) [exact]. An infinite signature (one ∥_m per m) is fine for abstract
  GSOS, but it is outside the finite-signature setting of Bloom–Istrail–Meyer. The card should say "abstract GSOS".
- ST-traces determine interval orders (Aceto's result as cited in P17 Δ9 A2 7(c), `specs/P17-dissection.md` l. 539–544):
  Aceto, "Full abstraction for series-parallel pomsets" (TAPSOFT 1991) [exact title; general on the precise theorem].
  Vogler: ST-traces / interval semiwords and refinement-congruence results, monograph "Modular construction and
  partial order semantics of Petri nets" (LNCS 625, 1992) [general]. Janicki–Yin, "Modeling concurrency with
  interval traces" (Inf. Comput. 2017) [general]: begin/end sequences modulo commutation ↔ interval orders. That is
  essentially Φ's domain of pointer words taken up to the equivalence that fixes I_w.

## Item 2: in-flight (marked) interval-order kernel
- Fishburn, "Intransitive indifference with unequal indifference intervals" (J. Math. Psych. 1970) [exact]:
  interval order ⇔ (2+2)-free. Fishburn, *Interval Orders and Interval Graphs* (Wiley 1985) [exact].
- The kernel argument. Any extension of R to an interval order must resolve each induced 2+2 (a<b, c<d) by a<d or
  c<b, so ext(R) = ext(R[a<d]) + ext(R[c<b]) − ext(R[a<d,c<b]). Straightening terminates because each step adds
  comparabilities. Independence of interval orders follows from unitriangularity (I appears in Φ(I) through its own
  pointer words). This is the interval-order analogue of Stanley's fundamental lemma of P-partitions (Stanley,
  *Ordered structures and partitions*, Memoirs AMS 1972 [exact]). In that case P = P[a<b] + P[b<a] and the quotient
  basis is the linear orders. [general: I know of no paper that states the interval-order version as a kernel/basis
  theorem, but it is a routine transfer.]
- Marks. A marked poset (R; o_1..o_k), with the o_i minimal, pairwise incomparable, and linearly ordered, is the same
  data as an ipomset with source interface S = {o_i}, where the event order restricted to S fixes the list order.
  Sources: Fahrenberg–Johansen–Struth–Ziemiański, "Posets with interfaces as a model for concurrency"
  (Inf. Comput. 2022) [exact title; general on venue/year]. Their "Kleene theorem for higher-dimensional automata"
  (CONCUR 2022) [general]. Interval ipomsets are exactly gluing compositions of starters/terminators, i.e. step
  words with pre-opened events. The card's words "with slots 0..k−1 already open" are this [general].
  Interfaces = started-but-unfinished events, as the launcher notes.
  - One caveat. In ipomsets the interface order is a coordinate (event) order. In the card it is the start order.
    Up to relabelling these carry the same information for minimal antichains.
  - arXiv 2403.16626: I cannot verify its content offline, so it is not cited for any specific statement.
- What the HDA/ipomset literature does: it works at set level (languages closed under subsumption, Kleene and
  Myhill–Nerode theorems) [general]. I do not recall a Q-linear kernel/basis statement for interval ipomsets with
  interfaces. So item 2 is the linearisation of a known object with a known characterisation, by a known
  straightening argument. The card's C-trivial row ("S2S8's proof with marks") is accurate.
- Marked-relation side condition (consistent with C-N). Marks are minimal, so in an induced 2+2 a mark can only be
  a or c. Hence R[a<d], R[c<b] are always marked posets again: no relation ever puts something below a mark.
  No extra mark-specific relations are needed, because pre-opened intervals all start before every unmarked one.
  This is a sanity argument, not a proof.

## Item 3: congruence, ideal and coideal halves
- Linear/run-counting congruence. Klin, "Structural operational semantics for weighted transition systems"
  (in *Semantics and Algebraic Specification*, LNCS 5700, 2009) [exact title]: WGSOS, where weighted bisimilarity
  is a congruence. Klin, "Bialgebras for structural operational semantics: an introduction" (TCS 2011) [exact].
  Rutten, "Behavioural differential equations: a coinductive calculus of streams, automata, and power series"
  (TCS 2003) [exact]: the shuffle and other operators on series are well defined via BDEs. Bonchi–Bonsangue–
  Boreale–Rutten–Silva, "A coalgebraic perspective on linear weighted automata" (Inf. Comput. 2012) [exact title]:
  weighted language equivalence = kernel of the final map in vector spaces. Silva–Bonchi–Bonsangue–Rutten,
  "Generalizing determinization from automata to coalgebras" (LMCS 2013) [exact title]: the lifted-law route to
  congruence of language equivalence.
  - Each ∥_m / ; rule uses one argument's transition per step. So Φ(s ∥_m t) is a pointer-renumbering shuffle of
    Φ(s), Φ(t), and Φ(s ; t) is a concatenation-type product. Both are well defined on series, and the kernel is a
    congruence. That is exactly the WGSOS/BDE instance; the card's "linear form of TP" matches it.
- Coideal half. "Δ_W = behaviour iterated along balanced prefixes" says Φ intertwines Δ_W with deconcatenation of
  series at balanced cut points. A kernel of a map that intertwines coproducts is a coideal. Brzozowski/Fliess
  left-quotient closure of series is the standard form: Berstel–Reutenauer, *Noncommutative Rational Series with
  Applications* (CUP 2011) [general]. The project-specific content is only that balanced-prefix states are
  quiescent initial terms (`cellConfig`, Hopfkin/Dissect/Cell.lean:84; `reach_config`,
  Hopfkin/Dissect/Machine.lean:220; both present, SOURCE-PRESENT / NOT RECHECKED). That is internal, not
  prior art.
- C-root: directed containers are from Ahman–Chapman–Uustalu, "When is a container a comonad?" (FoSSaCS 2012 /
  LMCS 2014) [exact]. The card's distinction (an ordered antichain focus rather than one focus) is fair.

## Range checked
From memory only, no web access. Grep in `specs/` (P17-dissection.md l. 241, 539–554) and `Hopfkin/` (existence of
the cited Lean names). No other reviews and no `research/hunt/lines/` read. Bravetti–Gorrieri's exact paper and
arXiv 2403.16626 are not verified. The most likely place the m-annotation or a marked kernel already appears is in
those two sources.
