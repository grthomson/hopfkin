# P17 hunt — results sheet (all three tracks)

Scope: the outward (BRIEF.md), internal (BRIEF-internal.md) and categorical (BRIEF-categorical.md)
tracks of the P17 hunt, 2026-12-11. Full record: LEDGER.md, HANDOFF.md, review/<card>/, lines/<seed>/.

Conventions. "Poset" = finite strict order, one label unless stated. V = Q{iso classes of posets}.
∥ = disjoint union, ; = ordinal sum (P entirely below Q). Δ(P) = Σ_{D downset} P|D ⊗ P|Dᶜ is the
P17 checkpoint (Config) coproduct, with multiplicity. P[a<d] = transitive closure of P with a<d added.
ext(P,Q) = number of order-preserving bijections P → Q. "Bialgebra" means the Hopf-algebraic notion
unless marked Turi–Plotkin (TP). Status words: **mechanised** (Lean, no `sorry`), **proved** (written
proof), **checked** (exhaustive computation in the stated range), **conjectured**.

Lean status of scratch files: "no `sorry`" below means a text scan this session found no `sorry`,
`admit` or `axiom` declaration. Compilation was reported by the explorer that wrote the file and was
**not re-run** for this sheet. None of these files is in `Hopfkin/`.

---

## Part 1 — Keepers

### 1.1 S2 / S2S8 Part II: the pointer-ST map and its kernel

**Definitions.** A complete run of the Cell machine of P (start a pending x whose predecessors are
all done; terminate an active x) is recorded as a *pointer ST word*: `+` for each start, `k` for the
termination of the k-th started slot (slots numbered in start order). W = Q{pointer words}, with
shuffle product (slots renumbered in start order) and coproduct = deconcatenation at *balanced*
prefixes (no slot open). For a word w, I_w is the interval order read off w. Φ(P) = Σ_{complete runs r} word(r).

**(A) Morphism.** Φ : V → W is a bialgebra morphism: Φ(P∥Q) = Φ(P) ⧢ Φ(Q) and
(Φ⊗Φ)Δ(P) = Δ_W Φ(P) (checkpoints ↦ cutting where nothing is in progress). Also Φ(P;Q) = Φ(P)·Φ(Q)
(concatenation, Q's slot numbers shifted by |P|). The coefficient of w in Φ(P) is ext(P, I_w).

**(B) Kernel.** ker Φ = R_{2+2} := span{ P − P[a<d] − P[c<b] + P[a<d, c<b] : a<b, c<d an induced 2+2 in P }.
R_{2+2} is a bi-ideal, and V/R_{2+2} is a bialgebra with basis the interval orders, coproduct Δ
unchanged and product ∥ followed by 2+2 straightening. Φ embeds V/R_{2+2} into W.

**(C) Conjecture.** Φ is injective on span(series-parallel posets), i.e. span(SP) ∩ R_{2+2} = 0.

**Status.**
- (A), (B): **proved** three times, independently. Cleanest: `review/S2S8/reproof.md` (per-step:
  run ↔ (word, bijection) bijection; 2+2 relations killed via the interval axiom; termination of
  straightening; triangularity on interval orders incl. both directions of Fishburn; both halves of
  the bi-ideal). Others: `lines/S2/derivations.md` (card), `review/S2S8/counterexample.md`.
- The inclusion–exclusion core of (B) is **mechanised**: `lines/S2/Straighten.lean`, `S2.straighten22`
  (2+2 step) and `S2.straighten12` (1+2 step), no `sorry`; axioms reported: propext, choice, Quot.sound.
- **Checked** n ≤ 5: coefficient formula, coproduct and shuffle laws, every 2+2 relation killed,
  rank Φ = #interval orders (1, 1, 2, 5, 15, 53), dim R_{2+2} = 0, 0, 0, 0, 1, 10.
- (C): **conjectured**; checked full rank on SP for unlabelled n ≤ 5 (48/48), labelled n ≤ 4, two
  labels n ≤ 4, rooted forests n ≤ 5.
- Not the same map as "SF"/split traces (start/finish without pointers): that map has kernel
  dimension 2 at n = 4 and 21 at n = 5 and is not injective on SP. The pointers matter.

**Touches.** P17-theorems §1 rows `cellParT` (CellLaws.lean) and `reach_iff_cell` (Machine.lean), used
informally; §1 row "Cell P is the track object of one execution iff P is an interval order"
(checked ≤ 5, conjectured) via 1.2. specs Δ9 C1.

**Reading.** A quantitative exchange law: (a;b)∥(c;d) = N + N′ − (a∥c);(b∥d) holds for weighted
ST-trace counting and cannot be stated in an idempotent theory such as concurrent Kleene algebra.

### 1.2 G4: the 2+2 square (explanation of 1.1(B))

**Statement.** Cell P = maps P → {done, active, pending} with x<y, c(y) ≠ pending ⇒ c(x) = done,
a precubical set (`cellCub`). Let a<b, c<d be an induced 2+2 in P, P1 = P[a<d], P2 = P[c<b],
P12 = P[a<d, c<b]. Then
- (S) Cell P = Cell P1 ∪ Cell P2 and Cell P1 ∩ Cell P2 = Cell P12: a pushout of precubical sets;
- (R) every complete run of P lies wholly in Cell P1 or wholly in Cell P2.
Linearised, (S)/(R) is the generator P − P1 − P2 + P12 of R_{2+2}: the straightening relation is
this cell-complex gluing, counted. Consequence (B): Cell P is the colimit of the track objects
Cell Q over interval extensions Q ⊇ P.

**Status.** (S), (R) **mechanised**: `lines/G4/Square.lean`, `isCell_add`, `square_union`,
`square_inter`, `square_run`, `run_in_square`; no `sorry`. Pushout reading: standard. (B): paper
sketch, checked n ≤ 5 (30/30 squares, 88/88 colimit fibres). Prior art (outside review): (S)/(R) are
Fishburn's interval condition on cells and runs; (B) plausibly implicit in
Fahrenberg–Johansen–Struth–Ziemiański 2021 (doi 10.1017/S0960129521000293). Disposition: lemma for
1.1(B), not a separate claim.

**Touches.** `cellCub`, `two_two`, `two_two_runs`, `run_chain`, `pairwise_mem_or` (Precubical.lean),
`IsCell` (Cell.lean), `cellParT`; P17-theorems §1 "track object iff interval order" (supplies the
non-interval half); specs Δ9 C1.

### 1.3 M3: 1.1(B) for programs with actions already running; the Turi–Plotkin question

**Definitions.** A *marked poset* (R; o) is a residual order R with active positions o_1..o_k
(minimal, pairwise incomparable, listed in start order). Its continuation series is
Φ(R; o) = Σ_w ext_o(R, I_w) w over pointer words with slots 0..k−1 already open, where ext_o counts
order-preserving bijections R → I_w with o_i ↦ slot i.

**Statement (in-flight kernel).** On marked posets, ker Φ = span of the marked 2+2 relations
R − R[a<d] − R[c<b] + R[a<d, c<b]; the marked interval orders form a basis of the quotient; k = 0 is 1.1(B).
(In an induced 2+2 neither b nor d is minimal, so marks stay minimal and all four terms are valid.)

**Turi–Plotkin outcome.** Over the plain syntax {atoms, ∥, ;} there is no transition system on terms
with pointer labels (witness: a⁺∥b⁺ is reached by two start orders and "end slot 0" ends different
actions). With ∥ annotated by the start-order word m ∈ {L,R}*, the Cell machine is a positive (abstract,
infinite-signature) GSOS specification whose complete-run series is Φ. The TP congruence theorem then
gives only the **ideal half** of 1.1(B)'s bi-ideal (compatibility with ∥_m and ;), in its linear form
(Klin's weighted GSOS). The **coideal half** (resumability) comes from a separate fact: states after a
balanced prefix are quiescent and are fresh programs on P|Dᶜ (`cellConfig`, `reach_config`).

**Status.** In-flight kernel: **proved** (S2S8 proof with marks; `lines/M3/derivations.md`);
**checked** all marked posets n ≤ 5, all k (`review/M3-1/counterexample.md`; kernel dims at n = 4:
1, 1, 1, 0 for k = 0..3; n = 5: 10, 17, 19, 9). GSOS = Φ: checked on 275 SP terms ≤ 5 atoms. Not
mechanised. Reviews: shadow weakened (GSOS, congruence set-level), counterexample stands, prior art
weakened (ST with in-progress syntax: van Glabbeek–Vaandrager, Busi–van Glabbeek–Gorrieri; Bravetti–Gorrieri
likely close to the annotation; Klin 2009), relevance weakened (no programmer gain; mid-run
checkpoints are already covered by `inflight_split`, Replace.lean). Disposition: remark under 1.1(B).

**Touches.** Machine.lean, `cellConfig`, `reach_config`, `inflight_split`.

### 1.4 M1: the tower (chains ⊂ weak orders ⊂ semiorders ⊂ interval orders)

**Definitions.** V′ = Q{posets} with product ; and coproduct Δ_res(Q) = Σ_{S ⊆ Q} Q|S ⊗ Q|Sᶜ (all
subsets). For an iso-closed class C ∋ ∅ of "target shapes", K_C = ∩_{Q∈C} ker ext(·, Q).

**Statement.**
0. ⟨P, Q⟩ = ext(P, Q) is a perfect bialgebra pairing of (V, ∥, Δ) with (V′, ;, Δ_res):
   Σ_D ext(P|D, Q₁) ext(P|Dᶜ, Q₂) = ext(P, Q₁;Q₂) and ext(P∥P′, Q) = Σ_S ext(P, Q|S) ext(P′, Q|Sᶜ).
1. V = span(C) ⊕ K_C, so dim K_{C,n} = #posets_n − #C_n. K_C is a ∥-ideal ⇔ C is hereditary (closed
   under induced subposets); K_C is a Δ-coideal ⇔ C is closed under ;. For hereditary C: ;-closed ⇔
   C = Forb(F) with every forbidden pattern ;-irreducible (connected incomparability graph). Then V/K_C
   is a bialgebra with basis C, coproduct Δ, product ∥ followed by straightening.
2. C ⊆ C′ ⇒ K_{C′} ⊆ K_C. The ladder Forb(1+1) ⊂ Forb(1+2) ⊂ Forb(2+2, 3+1) ⊂ Forb(2+2) (chains ⊂
   weak orders ⊂ semiorders ⊂ interval orders) has kernels R_{1+1} (interleaving) ⊇ R_{1+2} (steps;
   Féray) ⊇ R_{2+2}+R_{3+1} (FIFO windows, 1.5) ⊇ R_{2+2} (pointer ST, 1.1).
3. On the weak rung the quotient is QSym via the ABS map of the antichain character. Every ABS map has
   rank ≤ 2^{n−1} in degree n, so none reaches the semiorder or interval rung.
4. Forb(N) (series-parallel) and width ≤ k = Forb(A_{k+1}) are further rungs (bi-ideals). For SP the
   quotient is trivial: span(SP) is already a sub-bialgebra (closed under ∥). Rooted forests are
   hereditary but not ;-closed: ideal, not coideal.

**Status.** **Proved** (written; `lines/M1/derivations.md`). Pairing perfect for all n by
triangularity (ext(P,Q) ≠ 0 ⇒ Q has at least P's comparabilities; diagonal |Aut Q|). **Checked** n ≤ 5:
pairing identities; both criteria on 16 named classes incl. mixed cases and all 256 classes ∋ ∅ on
sizes ≤ 3 (0 mismatches); generators span each rung kernel (chains 1/4/15/62, weak 0/1/8/47,
semiorders 0/0/2/21, interval 0/0/1/10 at n = 2..5). Not mechanised. Reviews: shadow stands (the
Boolean ladder collapses: weak and semiorder rungs coincide for n ≤ 5), counterexample stands, prior art
weakened (see Part 4). Relevance review and reprover **not run**.

**Touches.** Subsumes 1.1(B), 1.5, the Féray step level; P17-theorems §5 (status classifiers) via 1.5.
No Lean declarations.

**Reading.** An observation semantics is "count the schedules of the program's dependency order as a
shape from C". It is compositional for ∥ exactly when sub-schedules of allowed shapes are allowed,
and compatible with checkpoints exactly when allowed shapes can be run one after another.

### 1.5 G2: the semiorder kernel

**Definitions.** A *window family* W is a finite set of windows [l_s, r_s), l_s ≤ r_s, with allowed
pairs R(s,t) ⇔ r_s ≤ l_t. A state of P is f : P → W with x<y ⇒ R(fx, fy); χ_W(P) = Σ_states Π_x y_{f(x)}.

**Statement.** (i) A status relation is *good* (StatusGood.lean) iff it is the allowed-pairs relation
of a proper window family (no window strictly inside another: FIFO) **with pairwise distinct
instants** (correction from review). (ii) The common kernel of all good state series is
R_{2+2} + R_{3+1}, a bi-ideal whose quotient has basis the semiorders. (iii) With nested windows
allowed, the common kernel is R_{2+2} (1.1(B)). So the ST kernel does not follow from the matrix law
for any good R; it needs non-FIFO completion, which is exactly when ST words need slot pointers.

**Status.** (ii): **proved** (written, `lines/G2/derivations.md`), relying on 1.1's reproof steps
(ii)–(iv) and Scott–Suppes (cited, not reproved); **checked**: kernel dims 2 (n = 4), 21 (n = 5), and
(via M1's counterexample review) spanned by R_{2+2}+R_{3+1} for n ≤ 5. Now an instance of 1.4.
(i): classical (Scott–Suppes; Roberts; unit/proper interval representations). Not done: shadow
review of (ii), counterexample review. Wording error on the card: "Φ is the squarefree part of
χ_{Int_{2n}}" is wrong; correct: keep only monomials whose 2n window endpoints are distinct.

**Touches.** `Good`, `glue_good`, `good_of_glue` (StatusGood.lean), `Mx_seq`, `Mx_par`
(StatusMatrix.lean); P17-theorems §5; specs Δ9 C2.

### 1.6 S1-1: coarsening into atomic chunks

**Definitions.** An *admissible grouping* ∼ of P: every class induces a connected suborder and the
class order P/∼ (transitive closure of cross-class relations) is acyclic (classes are then convex).
P|∼ = ∥_K P|K. δ(P) = Σ_∼ P/∼ ⊗ P|∼.

**(A) §9 row.** δ is coassociative, ∥-multiplicative, with counit ε_δ(P) = [P antichain], and
cointeracts with Δ: (Δ ⊗ id)δ = m^{1,3}(δ ⊗ δ)Δ.
**(B) Antipode.** S(P) = Σ_∼ (−1)^{#classes(∼)} P|∼ (from the cointeraction: S = (ε_δ∘S ⊗ id)δ).
**(C) No-go.** If a grouping family 𝒜 (acyclic quotients) satisfies the cointeraction (A), has
𝒜(•) = {single grouping} and lets the one-block grouping of the 2-chain C₂ in, then 𝒜(fork) contains a
grouping ∼ and a checkpoint D whose class-status map (done / straddled / pending) is not a cell of P/∼.
So lexicographic (module) inlining, P17's ∘, whose in-flight states are cells (`compCell`), never
cointeracts.

**Status.**
- (A): **proved** for all finite posets: `lines/S1/derivations.md` §§1–2 and independent
  `review/S1-1/reproof.md` (no class ever straddles the checkpoint in the bijection). **Checked**
  n ≤ 5 (88 posets, exact multiset equality). This closes P17-theorems §9 "connected convex classes,
  order quotient — checked ≤ 5, conjectured in general".
- (B): **proved** (derivations §§3–4); **checked** n ≤ 5 against the recursive antipode (twice).
- (C): **proved** (derivations §5); module groupings fail (A) on 69 of 88 posets ≤ 5. Set-level.
- Not mechanised.
- Prior art: (A), (B) are instances of Foissy / Fauvet–Foissy–Manchon 2017 (doi 10.5802/aif.3100) via
  the collapse map π (quasi-poset ↦ poset of classes); the card's "FFM modulo non-posets" reduction is
  wrong. (C): no known source; the module case is already recorded in specs Δ9 C4.

**Touches.** P17-theorems §9 (A7); `compCell`, `cellSub`, `compConfig` (Comp.lean); specs Δ9 C4;
`haskell/explore/Cointeract.hs`.

### 1.7 G5: keyed logs iff checkpoints

**Statement.** Σ effect labels, I ⊆ Σ×Σ symmetric independence (Core `EffCtx.indep`), M(Σ, I) the
trace monoid with Δ_M[w] = Σ_{[u][v]=[w]} [u]⊗[v] (each factorisation once). P an I-consistent
labelled order (incomparable events have equal or independent labels), Φ(P) its trace class. Then
(Φ⊗Φ) Δ(P) = Δ_M Φ(P) iff P is *keyed*: (i) no two incomparable events share a label, and (ii) the
order is generated by its comparable pairs with dependent or equal labels. If (i) fails some
left-hand coefficient is ≥ 2; if (i) holds and (ii) fails the right side has extra prefixes. Always
supp LHS ⊆ supp RHS. Equivalently: the log map Config → trace coalgebra is a coalgebra morphism iff
the events are keyed.

**Status.** **Proved** on paper (`lines/G5/derivations.md`), using the cited trace-prefix ↔ downset
bijection and the Lean lemma `osum_log`. **Checked**: one label n ≤ 5; two labels n ≤ 4 (all
independent / none independent); three labels n ≤ 3. Prior art (outside review): IF direction
classical (Diekert–Rozenberg, doi 10.1142/2563); ONLY-IF not seen stated, elementary.
**Disposition: Lean target** (no further review).

**Touches.** P17-theorems §3 rows `keyed_split`, `lin_determines` (KeyedLogs.lean),
`logs_not_resumable` (LogsFail.lean), `steps_not_resumable` (StepLogs.lean); Core `TraceEq`,
`isDownset_of_traceEq` (Trace.lean), `resume_effectful` (ResumeThm.lean), `Fill.lean` `dup`,
`N2_positional_not_invariant` (NegativeThm.lean).

### 1.8 M2: counted logs are not resumable

**Statement.** Φ_ℕ : (labelled posets, ∥, Δ) → (ℕΣ*, shuffle, deconcatenation), P ↦ Σ_{ℓ linear
extension} word(ℓ), is a bialgebra morphism (the bosonic-Fock image of Lin : 𝐏_Σ → 𝐋*_Σ, a morphism of
bimonoids in species). It separates both mechanised pairs (a∥(a;b) vs a;(a∥b): 2aab+aba vs aab+aba;
the C-auto pair: 90a⁶ vs 60a⁶) but is **not resumable**: a;(a∥a) and (a∥a);a both give 2·aaa, and the
split (a, 2aa) occurs only for the first. Without autoconcurrency Φ_ℕ is injective (all n).
Keyed vs autoconcurrent is **not** full vs bosonic Fock.

**Status.** Morphism: **proved** (`lines/M2/derivations.md`, from `osum_log`, `lin_restrict`,
`lin_restrict_compl`); checked 0 failures (88 + 234 coproduct cases, 246 + 676 product pairs).
Witness: proved by hand, checked. "No collisions without autoconcurrency": **proved** for all n
(each word determines its extension; Szpilrajn / `lin_determines`). "Every collision is a
resumability failure": checked only (one label n ≤ 5: 24 classes / 92 pairs; two labels n ≤ 4:
23 / 31). Prior art: the morphism is known (Aguiar–Mahajan; Malvenuto–Reutenauer); the witness is new
to the project but elementary.

**Touches.** P17-theorems §3 rows `logs_not_resumable`, `steps_not_resumable`, `keyed_split`;
`osum_log`. The project currently states non-resumability only for set logs.

### 1.9 G1: the cell growth law

**Statement.** For S ⊆ P, grow S P adds one new element above exactly ↓S (Growth.lean). Then
Cell(grow S P) ≅ Cell P ⊕ {d, a} × Cell(P ∖ ↓S): the new element is pending (any cell of P), or
done/active (↓S done, any cell of the rest). The a = 0 grade is `configGrow`.

**Status.** **Proved** on paper (`lines/G1/derivations.md`). **Checked**: all P ≤ 4 and every S (307
cases), and as an explicit bijection on 181 growth instances ≤ 5 (`review/G1-1/counterexample.md`).
Not in Lean (Growth.lean and GrowthTerms.lean cover configurations only). The card's main claim (one
gluing lemma for all laws) died on C-shadow and is already in the project (`glue_iff`, `glue_good`).

**Touches.** P17-theorems §8 `configGrow`; Growth.lean.

---

## Part 2 — To re-judge: M4 and M5

Both died on the **old** shadow definition (the claim survives with Boolean coefficients, i.e. does
not need linearity). Under the **new** definition (does it need compose/split compatibility, in Set,
Rel or Vect?) both use such compatibility, so the shadow alone would not kill them; C-trivial and
C-prior would then decide. Not rerun.

### M4 (initiality; free commutative applicative)
- **Found (card).** In `Fold.lean`'s setting (operations unit, leaf, seqM, parM, rootM and a split
  *relation*; Laws = unit, leaf, ∥-multiplicative, Loday–Ronco on ;, B₊ cocycle; UnitLaws on folded
  values Img): **(U)** two split relations satisfying Laws agree on Img; **(E)** some split satisfies
  Laws iff the kernel condition `den t s = den t' s' ⇒ Spl t s = Spl t' s'` holds, and then the split
  is the image of the syntactic splits. Relational analogue of the CK B₊ universal property.
  **Mechanised** in `lines/M4/Unique.lean` (`split_unique`, `exists_iff`), no `sorry`; SP shapes only.
- **Partial result.** The relational and linear kernel conditions differ: multiset logs satisfy the
  linear identity on all posets ≤ 5 but fail the relational condition on 24 of 40 classes.
- **Counterexamples.** The SP term algebra is not initial (violates UnitLaws: `seq nil leaf ≠ leaf`).
  `pcata` is not a morphism out of Cell/Config (they are state spaces, not algebras); `run_fold` is
  catamorphism uniqueness and uses no bialgebra. Config P is **not** the free commutative applicative
  (chain a<b: 3 configurations, not 4; an applicative's state space is Config of an antichain).
  Selective has no P17 counterpart (every theorem fixes the shape before running).
- **What killed it.** Old shadow: the split is already a Boolean relation, so nothing needs
  linearity. Under the new definition it uses split/compose compatibility **in Rel** (∥-multiplicative,
  Loday–Ronco, cocycle), so it is bialgebraic in that sense. Remaining risks: C-trivial (about 20
  lines over `resumable_iff_laws` and `laws_of_resumable`; the author expected death here) and
  C-prior.

### M5 (graded comonad; effects monad)
- **Found (card).** (F) a directed container: shapes (P, A) with A an antichain of minimal positions
  in flight; positions Cell_A(P); residual (P∖done c, active c); ⊕ = union of done with the later
  active set. W X = Σ_{(P,A)} (Cell_A P → X) is a comonad; the presented category is the progress order
  on cells (thin). (H) a dual history container on configurations. (Δ) the index bijection
  Σ_D J(P∖D) ≅ {D ⊆ E} is the witness of coassociativity. (∥) Cell(P∥Q) ≅ Cell P × Cell Q is the
  product container, i.e. W on P∥Q is the Hancock tensor. On chains: Uustalu–Vene's non-empty-list
  dataflow comonads. **Mechanised** at the configuration level: `lines/M5/Future.lean`
  (`futureEquiv`, unit and associativity laws), no `sorry`. Checked n ≤ 5 (`dc_check.py`).
- **Counterexamples.** A zipper comonad with events as positions fails (no canonical focus with 0 or
  ≥ 2 active positions). A comonad graded by the number of active positions has no natural duplicate
  (⊕ keeps only the later active set). M5(b): effectful fill-and-resume as a graded monad yielded only
  a restatement of `resume_effectful` (writer monad over traces): C-trivial. The spec note "directed
  containers cannot express ∥" is true only with events as positions.
- **What killed it.** Old shadow: every law is a one-line set fact about downsets; the Hopf algebra
  on iso classes is a lossy count of the structure (82 of 88 posets have two downsets with isomorphic
  residuals). Under the new definition it uses split/compose compatibility **in Set** (coassociativity
  as the ⊕ bijection; ∥ as product), so it is bialgebraic in that sense. Remaining risk: C-prior
  (configuration level plausibly from Gálvez–Kock–Tonks décalage + Ahman–Uustalu; the in-flight
  indexing and ∥ as Hancock tensor were not found in prior work).

---

## Part 3 — Dead ends

- **S4** (status provenance over semirings): the status polynomial is ζ_x * α_y * ζ_z, an instance of
  Aguiar–Bergeron–Sottile / Schmitt (C-prior); the semiring part is the universal property of
  ℕ[x,y,z] (C-shadow).
- **S5** (antipode as undo): θ = σ∘op∘S is a general commutative-Hopf automorphism; its programming
  content (reversed runs) is set-level (C-prior, C-shadow).
- **S6** (graded dual): the Joni–Rota/Schmitt reduced incidence algebra of distributive lattices;
  Cell/CoCell reciprocity is ABS/Stanley (C-prior); "pre-Lie" refuted by check.
- **S7** (holes as coaction, outward): true parts are set-level or standard Hopf modules
  (Larson–Sweedler) (C-shadow, C-prior); hole-specific claims refuted by checks.
- **S8 Part I / S2S8 Part I** (classification of linear checkpoint semantics by irreducible blocks):
  Loday–Ronco plus textbook algebra (C-prior); the classification survives set level (C-shadow); its
  "SF" was start/finish logs without pointers, not ST-traces.
- **G3** (a ∘ that commutes with checkpointing): half-run chunks exist only as a set-level bijection;
  Δ forgets the cross-checkpoint relations that decide half-runs (chain vs antichain example), so no
  weighting works (C-shadow, refuting check).
- **S3** (build systems): moved to the separate build-systems delta; untouched here.

---

## Part 4 — Prior art (outside review; none read in full)

- M1's pairing (1.4.0) is Malvenuto–Reutenauer's double-poset Hopf pairing: arXiv 0905.3508; JCTA 2011.
- Series-parallel programs are Foissy's N-free posets, the free 2-As algebra: arXiv 1101.5231.
- Quasi-posets (S1-1's δ before collapsing classes): Foissy–Malvenuto–Patras, arXiv 1612.00303.
- The step-rung kernel (R_{1+2}, P-partitions) is Féray's: doi 10.46298/dmtcs.6344.
  (Correction to the request: in 1.4 the Féray kernel sits on the *step* (weak-order) rung; the
  interleaving rung R_{1+1} is the folklore linear-extension relation.)
- Also cited above from outside review: Fahrenberg–Johansen–Struth–Ziemiański 2021
  (doi 10.1017/S0960129521000293) for 1.2(B); Diekert–Rozenberg (doi 10.1142/2563) for 1.7.
- Cited by hunt reviewers from memory, unverified: Fauvet–Foissy–Manchon 2017 (doi 10.5802/aif.3100);
  Scott–Suppes 1958; Fishburn 1970; Aguiar–Bergeron–Sottile (doi 10.1112/S0010437X0500165X);
  Loday–Ronco; Klin 2009 (weighted GSOS); van Glabbeek–Vaandrager (ST); Aguiar–Mahajan.
- Not seen published (as far as the reviews could tell): the semiorder and interval-order
  ext-kernels and the linear "tower of quotients" reading (1.4); the pointer-ST kernel R_{2+2}
  (1.1(B)); the ONLY-IF of 1.7; 1.6(C).
