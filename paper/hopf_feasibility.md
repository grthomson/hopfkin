# Feasibility: is CK / Faà di Bruno the incidence bialgebra of our completion operad?

Labels: MECHANISED (Lean name) · CHECKED-IN-CODE (read from definitions) · HAND-CHECKED
(worked example) · CONJECTURE. Literature statements are from memory and not re-read:
they are marked CONJECTURE (lit).

## Phase 1: is (contexts with holes, plug, transport) an honest operad?

### 0. What `plug` actually is

CHECKED-IN-CODE (`Core/Plug.lean`). `plug F` is the Kleisli extension of the free-term monad of
the `Tm` signature. Its variables are hole occurrences `.hole w i`, and `F : Nat → Option Tm`
is a substitution on names (`none` = leave as is). Two different things are variables of this
*one* function:

- **punctures** (names `≥ base`, instance `∅`, each occurring once: `Canon`). These are the
  inputs of an operation. Cutting and Assemble use these.
- **program holes** `?u` (names `< base`, any instance `i`, any number of occurrences). Uniform
  fill uses these. It is *non-linear* (all instances of `u` receive the same filler) and
  *equivariant* for the action of the monoid `(Inst, ∪, ∅)` by `transport`.

For the incidence structure the operad is the first: **the free planar operad on the `Tm`
signature**. Its inputs are punctures. Program holes, `const`, `var` and `fam` are nullary
operations (constants). The second is a different structure, a substitution monad with a monoid
action (a clone, not an operad). It plays no role in decompositions (see 2b, 4).

### 1. Colours

- Untyped (`Prune`, `Address`, `Plug`): one colour. CHECKED-IN-CODE.
- Typed: `HasType.hole : HasType Δ Γ (.hole u i) (Δ u)`, and `HasType.plug` (MECHANISED,
  `Core/TypedRuns.lean`) needs every filler typed in the **empty** context. So the typed
  coloured operad (colours = types) exists only for decompositions whose pieces are **closed**.
  A piece cut from under a `lam`/`letbox`/`beta` binder that mentions the bound variable is a
  valid untyped pruning, but it is not a typed operadic composite. Contextual holes `u :: A[Γ]`
  (NOTES §Judgements) would fix this, but they are not implemented. CHECKED-IN-CODE.

### 2. Composition

**a. Associativity.**
- *Sequential:* `plug_plug : plug F (plug G t) = plug (plugAfter F G) t`. MECHANISED, no
  hypotheses. One condition on names: `plugAfter F G w = F w` when `G w = none`. So a name
  left unfilled by `G` but defined by `F` is filled at the wrong level. In a full decomposition
  (every puncture of the bottom filled, program holes untouched: `F w = none` for `w < base`)
  this branch only meets program holes, so it is harmless. CHECKED-IN-CODE.
- *Parallel:* built in. One `F` fills all holes at once. Filling two different names in either
  order agrees: `plugAfter_indep` (`Core/ObsEq.lean`; disjoint domains, no filler mentions the
  other's names) and `plugAfter_comm` (`Core/PlugDiamond.lean`; complete fillers). MECHANISED.
- *Equivariance:* `plug_transport`, `transport_transport`, `transport_empty`. MECHANISED. These
  are monoid-action laws for uniform fill. They are not operad axioms.
- *Missing:* composition in the **canonical** (planar, renumbered) presentation. Plugging
  canonical fillers into a canonical bottom must shift filler `j`'s punctures by `Σ_{j'<j} kⱼ'`
  so the composite is again `Canon`. No shift/renumber function on punctures exists, and no
  lemma `Canon` ∘ `Canon` ⇒ `Canon`. CHECKED-IN-CODE (absence; grep for punctures/shift in
  `Hyper/`, `Core/Plug.lean`).

**b. Units.**
- Identity operation = a bare puncture `.hole w ∅`.
- *Left unit* `plug F (.hole w ∅) = d` when `F w = some d`: this is `transport_empty`, used
  inline in `plug_prune_pos` / `plug_pruneA_pos` / `prune_complete`. MECHANISED (as a step, not
  as a named lemma).
- *Right unit* `plug (fun w => some (.hole w ∅)) t = t`: **no lemma**. It is true by
  definition: `transport i (.hole w ∅) = .hole w (∅ ∪ i) = .hole w i`. That is about 5 lines.
  CHECKED-IN-CODE. `plug_none` (empty substitution = id) is the `Option` form of the same
  fact. MECHANISED.
- Naming and transport do not break the units: on punctures the instance is `∅`, so transport
  is the identity. CHECKED-IN-CODE.

**c. Hole labelling.**
- Holes are indexed by names (`Nat`), so `plug` is a species-style (set-indexed) presentation
  and needs no symmetric-group action. CHECKED-IN-CODE.
- But `Canon` fixes the left-to-right numbering. Free planar operads are rigid: each tree's
  leaves have a canonical order and there are no non-trivial automorphisms. So the named
  (species) and canonical (planar) presentations are equivalent. Every linear named
  decomposition is *uniquely* isomorphic to a canonical one. That last statement is
  CONJECTURE (easy, not stated in Lean).
- Consequence: the "groupoid" of decompositions is discrete. There are no symmetry factors, and
  the objective level is just *sets*.
- `number` / `Fresh.lean` rename **binder ids** (sites), never hole names (`numberFrom` leaves
  `.hole` unchanged). They do not interact with puncture labelling. CHECKED-IN-CODE.

### 3. Decompositions of a term = prunings

For a closed program `t` (no punctures) every input of the bottom operation receives a nullary
top operation. So `X₂|_t` = {(R, Ps) : `Canon base base R`, `plug (compMap base Ps) R = t`}.

- **Decomposition → cut (injective):** `prune_complete` / `factorisation_is_pruning`.
  `pruneA (punctAddrs base R) base (plug F R) = (R, Ps)`, so a decomposition is determined by
  its puncture addresses. MECHANISED.
- **Cut → decomposition:** `plug_pruneA` / `assemble_distribute`. Every address list gives a
  factorisation of `t`. MECHANISED.
- **Missing for a bijection with CK cuts:** `pruneA c` is canonical and `punctAddrs` of its
  trunk equals `c` for `c` a set of valid addresses forming an antichain. CHECKED-IN-CODE that
  it is *needed*: `pruneA` silently normalises other inputs. Shallower addresses win
  (`[] ∈ c` is tested first), out-of-range child indices are dropped, and list order and
  duplicates are ignored. So `c ↦ pruneA c t` is injective only on valid antichains, and that
  restriction is not proved.
- **Boundary cases.**
  - `c = []` gives (t, []). This is the term `t ⊗ 1`.
  - `c = [[]]` gives (unit puncture, [t]). This is the term `1 ⊗ t`; the unit operation plays
    the role of `1`.
  - Both are in `X₂|_t`, matching CK's primitive terms. CHECKED-IN-CODE.
- **Mix compatibility at the objective level:** `pruneF_mix` (Δ(F·G) = Δ(F)·Δ(G) per
  pruning) and `leftA_join` (prunings of a juxtaposition are pairs of prunings, bijectively).
  MECHANISED.
- **Ordered pieces:** `Ps` is a list and Mix is concatenation, so the natural target is the
  **planar / noncommutative** version. That is the Foissy–Holtkamp noncommutative CK on planar
  trees, which corresponds to non-symmetric operads and the Brouder–Frabetti–Krattenthaler
  noncommutative FdB. It is not commutative CK. CONJECTURE (lit).

### 4. 2-Segal, concretely

Take the stack `t = plug F₃ (plug F₂ C₁)`, with all three levels linear and canonical.

- **(→) Stack to either grouping.**
  - Grouping (C₁∘F₂) | F₃: the pair (`plug F₂ C₁`, F₃).
  - Grouping C₁ | (F₂∘F₃): the pair (C₁, `plugAfter F₃ F₂`). Each filler `F₂ w` gets its own
    decomposition (`F₂ w`, `F₃` restricted to `holeNames (F₂ w)`).
  - Both compose to `t` by `plug_plug`. MECHANISED.
- **(←) Bottom grouping back to a stack.** Given (D, F₃) and a decomposition D = plug F₂ C₁,
  the stack is (C₁, F₂, F₃). This needs no recovery: the parts are given. CHECKED-IN-CODE.
- **(←) Top grouping back to a stack.** Given (C₁, G) and, for each puncture w of C₁, a
  decomposition `G w = plug F₃ʷ F₂ʷ`, set F₂ w := F₂ʷ (renumbered) and F₃ := ⋃_w F₃ʷ
  (renumbered).
  - This needs **puncture renumbering** (missing, 2a).
  - It also needs **linearity across fillers**: the hole names of different `F₂ w` must be
    disjoint, or `F₃` cannot be split back per `w`.
- **Linearity is essential.** HAND-CHECKED counterexample: `C₁ = pair(?10, ?11)`,
  `F₂ 10 = F₂ 11 = ?20`. In the named (non-canonical) presentation a stack has one `F₃ 20`.
  The per-filler data has two independent choices for hole 20, so the map X₃ → X₂ ×_{X₁} X₂ is
  not surjective. `Canon` (each puncture once) rules this out. Non-linear *uniform fill* of
  program holes is therefore **not** part of the decomposition space.
- **Where `prune_complete` enters.** Not in 2-Segal itself, which follows from the operad laws
  (CONJECTURE (lit): Kock–Weber). It enters in identifying the abstract `X₂|_t` (and `X₃|_t`)
  with concrete **address cuts**, i.e. in saying "the CK cut formula *is* the incidence
  coproduct". For `X₃` the concrete side is *nested* address cuts: a cut of `t`, then a cut of
  its trunk.
  - There is no lemma for this. It is the coassociativity item deferred in round 2.
  - It needs `prune_complete` twice plus an address-composition lemma (a trunk's addresses
    inside `t`'s addresses).

### 5. Verdict, Phase 1

- **Holds, with existing lemmas:** associativity of substitution (`plug_plug`), parallel
  independence (`plugAfter_indep`), left unit (`transport_empty`), decomposition ↔ cut in one
  direction (`prune_complete`) and its section (`plug_pruneA`), and Mix compatibility per
  pruning (`pruneF_mix`, `leftA_join`). MECHANISED.
- **Missing (all small, none conceptual):**
  - (M1) right-unit lemma, about 5 lines;
  - (M2) puncture renumbering `shiftP k` with `plug F (shiftP k d) = plug (F ∘ (·+k)) d` and
    `Canon` closure under composition, about 60–100 lines;
  - (M3) `Canon (pruneA c t).1` and `punctAddrs (pruneA c t).1 = c` for valid antichains, about
    80–150 lines (sorting/antichain bookkeeping);
  - (M4, only for coassociativity) nested-cut ↔ 3-level stack, about 100+ lines.

  Estimates are CONJECTURE.
- **Answer to the question:** yes, the CK-type bialgebra of `Tm` syntax trees with punctures is
  the incidence bialgebra of an honest operad, namely the free planar operad on the `Tm`
  signature.
  - Units hold, associativity holds, the structure is set-level (rigid), and `prune_complete`
    is the objective identification of `X₂|_t` with cuts (one direction).
  - So the 2-Segal / unit structure is real.
  - CONJECTURE (lit) that Kock–Weber applies verbatim to non-symmetric free operads.
- **Adversarial caveat (the main finding).** This operad is **generic**:
  - It is the free operad on *any* term signature, so the bialgebra says nothing specific about
    holes, instances or effects.
  - `transport` is the identity on punctures (instance `∅`), so `transport_transport`,
    `cross_cross` and the instance semiring are **absent** from the operad. They belong to the
    non-linear, Inst-equivariant uniform-fill structure, which is explicitly *not* a
    decomposition space (§4 counterexample).
  - Our correctness theorems (`distribute_sound`, `distribute_copies`) are statements about
    **individual elements of X₂** (one decomposition at a time, under `IndepPruning`). In that
    weak sense they are "objective-level". They use no coalgebra structure: no sum over X₂, no
    coassociativity, no counit, no antipode.
- **Status: GO (organising structure), weak form.** The operad and the decomposition space
  are honest and nearly mechanised (missing M1–M3). The Hopf algebra is the standard planar CK
  for this signature and carries no project-specific content. Any project-specific mathematics
  must come from Phase 2: whether `IndepPruning`-restricted decompositions form a sub-object
  that is still 2-Segal, with a partially commutative product.
- **Uncommitted structure (proposal).** Lean `CompletionOperad` with fields
  `plug_assoc := plug_plug`, `unit_left := transport_empty` (one-line wrapper),
  `unit_right := M1`, `canon_comp := M2`. Not written: you asked me to report before proving.
  M1 is now `plug_unit_right` (Phase 1b). M2 and M3 are deferred.

## Phase 1b: the instance operad

Lean: `Hyper/Incidence.lean`, about 110 lines. Checked once with
`lake env lean Hopfkin/Hyper/Incidence.lean`: clean, no `sorry`.

**Setup.**
- *Operations*: terms or partial results. The inputs of `t` are its hole copies
  `inputs t : List (Nat × Inst)`, i.e. its `.hole u i` occurrences.
- *Composition*: `plugI Φ`. Copy `(u, i)` receives `Φ u i`, written with names relative to its
  placement and transported to `i`.
- *Existing code is half of this.* `fillFamily` (`Core/Fill.lean`) places `F i` **without**
  transport. It is used only with `Complete` fillers, where transport is the identity. The
  in-place `evalG` does transport (`.fam u i ↦ transport i (Φ u i)`, `Core/Eval.lean`).
  `famOf` is single-hole and lazy. So no term-level per-copy composition with transport existed
  before this file. CHECKED-IN-CODE.

### 1. When the inputs form a set

"Inputs of t form a set" means `(inputs t).Nodup`.
- **Source program** (every hole at `∅`): a set iff each hole name occurs once (H1).
  CHECKED-IN-CODE.
- **Partial result `r` of a run of source `t`.** Copies are tagged at `letbox` (occurrence
  index) and `rep` (iteration), but **not** at β/`app` (`lsite`). Hypotheses:
  - (H1) each hole name occurs once in `t`;
  - (H2) `t` numbered (distinct binder ids);
  - (H3) affine λ/β (or tagging at β).

  Without H3 the claim is false: the round-5 counterexample gives
  `[{(0,0)}, {(0,0)}]`, CHECKED-IN-CODE by `#guard` in a scratch file. Conditionals need no
  extra hypothesis under H1 (each hole lies in one branch). CONJECTURE that H1–H3 suffice,
  including suspended copies (in boxes, λ bodies, stuck `letbox`).
- **Composite `plugI Φ r`.** `inputs` is a set if all of the following hold:
  - (a) `inputs r` Nodup.
  - (b) Each filler `Φ u i` has Nodup inputs.
  - (c) *Hole-name separation*: unfilled holes of `r`, and the holes inside fillers for
    **different** hole names `u ≠ u'`, use disjoint hole names.
  - (d) *Site separation*: sites in `r`'s names come only from program binders, sites in the
    fillers' relative names only from filler binders, and the two id sets are disjoint
    (`binders_disjoint_numbered`, MECHANISED).

  Then `(v, i ∪ j) = (v, i' ∪ j')` forces `i = i'` and `j = j'` (`union_inj`, MECHANISED).
  Two remaining pieces are unproved:
  - the bridge `sites_sub_binders` (runtime names use only source binder sites), needed for
    (d);
  - the composite lemma itself, about 80–120 lines.

  Both CONJECTURE. Without (c) the claim is false: `#guard` in `Incidence.lean` gives
  `[(20,∅),(20,∅)]`. CHECKED-IN-CODE.
- **When (d) matters.** If fillers are source terms (all relative names `∅`), (d) is vacuous.
  It matters when fillers are themselves partial results, and after the composite is
  evaluated (filler binders add sites).

### 2. Associativity

- `plugI_transport` (**key shift**): `plugI Φ (transport i d) = transport i (plugI (shiftI Φ i) d)`,
  with `shiftI Φ i w j = Φ w (j ∪ i)`. MECHANISED, 9 lines. Its only non-trivial case (a hole)
  is exactly `transport_transport`.
- `plugI_plugI`: `plugI Φ (plugI Ψ t) = plugI (afterI Φ Ψ) t`, with
  `afterI Φ Ψ w i = plugI (shiftI Φ i) (Ψ w i)` when defined, else `Φ w i`. MECHANISED,
  7 lines.
- So associativity of the instance operad is `transport_transport` plus the `plug_plug`
  pattern at the level of families. This was the missing lemma 5a (family key shift). It turned
  out much smaller than expected.
- The level-separation caveat of Phase 1 (2a) carries over: the `else Φ w i` branch.
- Still open: item 5c. `plugI` followed by `eval` must agree with lazy `evalG` (eval_tag on
  `fam`). CONJECTURE.

### 3. Units

- `plugI_unit_left`: `Φ w ∅ = some d → plugI Φ (.hole w ∅) = d`. MECHANISED.
- `plugI_unit_right`: `plugI (fun w _ => some (.hole w ∅)) t = t`. MECHANISED.
- Both hold exactly. The unit is the bare hole at the **relative** name `∅`; placed at copy
  `(u, i)` it becomes `?u` at `i` (`∅ ∪ i = i`).
- Also `plugI_const : plugI (fun w _ => F w) = plug F` (uniform fill = constant family) and
  M1 `plug_unit_right`. MECHANISED.

### 4. Symmetry

- Composition is keyed by names (`Φ : Nat → Inst → Option Tm`). There are no lists or
  positions, so this is a species-style (set-indexed) operad, and the top level of a
  decomposition is a family over a set. That gives a **commutative** product of fillers.
  CHECKED-IN-CODE.
  - Order is used elsewhere: only by Distribute's punctures (`comps`/`compMap`, the planar
    Phase 1 operad) and by effect logs (commit order, Phase 2).
  - `inputs` lists copies in occurrence order for convenience only.
- But operations are still rigid trees, not arities. So the bialgebra is a commutative CK-type
  bialgebra on labelled terms. **Labelled FdB** would be its image under the map to the
  terminal operad (keep only the input set). CONJECTURE (lit: Kock–Weber functoriality).

### 5. The Phase 1 counterexample, with labelled copies

- **Case A: different holes sharing a filler hole name** (`?10`, `?11` both filled by `?20`).
  The collision **does not** disappear. Both copies are `(20, ∅)` (`#guard`). This is excluded
  by hole-name separation (1c), the analogue of `Canon` for names. CHECKED-IN-CODE.
- **Case B: copies of one hole** (`?0` at `{(0,0)}` and `{(0,1)}`, uniform filler `?1`). The
  composite has distinct copies `(1,{(0,0)})` and `(1,{(0,1)})` (`#guard`). The top-level data
  of the two groupings now correspond:
  - stack → per-copy: `F₃ʷ := shiftI F₃ i_w`;
  - per-copy → stack: `F₃ (v, k) := F₃ʷ (v, j)` for the unique `(w, j)` with `k = i_w ∪ j`.

  Uniqueness is `union_inj` under (1d). In this example `j = ∅`, so it reduces to
  `i_w ≠ i_w'`. HAND-CHECKED. The non-surjectivity of Phase 1 disappears, because different
  copies may now receive different top-level fillers.
- General 2-Segal under 1(a–d): CONJECTURE. `union_inj` is exactly the surjectivity of
  X₃ → X₂ ×_{X₁} X₂.

### 6. Verdict, Phase 1b

- **Project-specific content: yes.**
  - associativity *is* `transport_transport` (via `plugI_transport`);
  - uniform fill *is* the constant family (`plugI_const`);
  - well-definedness (inputs form a set) *is* instance-name distinctness, which needs H3
    (affine λ) and `union_inj` plus Fresh numbering;
  - 2-Segal's surjectivity *is* `union_inj`.

  None of this is visible in the Phase 1 operad, where transport was trivial.
- **(a) Per-instance nested composition (PL target): GO.** Assoc and units are MECHANISED.
  Remaining: the composite-Nodup lemma (1), `sites_sub_binders`, runtime Nodup under H1–H3,
  and the `plugI`/`evalG` agreement (5c).
- **(b) The Hopf question: conditional, and something breaks without restriction.** The
  incidence *coalgebra* of the full instance operad is **not locally finite**. Two
  HAND-CHECKED reasons:
  - *Hole-free fillers ignore their label*: `transport i (const 0) = const 0` for every `i`.
    So `pair(const 0, …)` decomposes as `(pair(?u at i, …), Φ u i = const 0)` for every `i`.
    The fibre is infinite.
  - *Relative names are not unique without site separation*: with `i = {(0,0)}`, both
    `j = ∅` and `j = {(0,0)}` give `i ∪ j = {(0,0)}`.

  Restricting to one program's finite site universe and imposing (1d) makes relative names
  canonical and fibres finite. Even then, the labels of hole-free inputs must be fixed by the
  run. In practice: cut only at a partial result's existing copies, the analytic fragment of
  NOTES. Whether this restricted class is closed under regrouping (2-Segal) is CONJECTURE.
- **So:** the objective-level structure (sets of decompositions, the operad laws) is real and
  project-specific. Counting (the numerical bialgebra, and hence the antipode) needs the
  restriction above before it is even defined.

## Item 1 (next round): per-instance nested composition

Checks run:
- full `lake build` (845 jobs, success);
- `#print axioms` on `plugI_transport`, `plugI_plugI`, `plugI_unit_left`, `plugI_unit_right`,
  `plugI_const`, `plug_unit_right`: only `propext`, `Classical.choice`, `Quot.sound`;
- after this round's additions, `lake env lean Hopfkin/Hyper/Incidence.lean`: clean, all
  `#guard`s pass.

### (a) 5c: does "plugI, then eval" agree with the in-place reference? **No, in general.**

- `tag_eq_transport : tag p d = transport {p} d`. MECHANISED.
- `plugI_tag : plugI Φ (tag p d) = tag p (plugI (shiftI Φ {p}) d)`. MECHANISED. Fill-then-copy
  reads `Φ` at the old key `i`. Copy-then-fill (what a rerun does) reads it at `i ∪ {p}`.
- **Witness** (`#guard`, `Incidence.lean`). `tB = (λ_. letbox[1] y = box ?u in (y, y)) ?v`,
  where `?v` may fire, so the β is residual and the let-box has not run. The family keys copy
  `{(1,0)}` ↦ 10, `{(1,1)}` ↦ 11, other ↦ 99.
  - Eager (`plugI` on the partial result, then `eval`) gives `(99, 99)`.
  - The rerun reference `evalG famU (defer 0 (plug fillV tB))` gives `(10, 11)`.
  - The lazy resume `evalG famU (defer 0 (plug fillV r))` gives `(10, 11)`.

  CHECKED-IN-CODE.
- **Correct reading.** Per-instance composition is **lazy**: a copy's key is fixed when the copy
  is made (`defer`/`evalG`, as in `resume_family`). `plugI` is its static shadow on copies
  already made.
- Eager equals lazy (a) for shift-invariant families (uniform: `plugI_const`, then
  `resume_plug`), or (b) when no filled copy is copied again (e.g. every copy of `u` in `r` is
  at a position evaluated exactly once, cf. `Active`). (b) is CONJECTURE, by an `eval`
  induction of about 300–500 lines.
- In the lazy semantics the operad law is used at each force. `evalG` runs
  `.fam v (j ∪ i) ↦ transport (j ∪ i) (Ψ v (j ∪ i))`, which equals
  `transport i (transport j (shiftI Ψ i v j))` by `transport_transport`. That is `afterI`'s key
  shift. CHECKED-IN-CODE.

### (b) Composition lemma for families: **not proved; restated.**

- `resumeOK_fill_nested` is glued by `plug_plug` because uniform fill commutes with evaluation
  (`resume_plug`). The per-instance analogue cannot be glued by `plugI_plugI`. On a source, all
  copies sit at `∅`, so `plugI Φ t` is just uniform fill with `Φ · ∅`. On a partial result,
  eager `plugI` is wrong by (a). So `plugI_plugI` is not the gluing law; it is the law the lazy
  semantics realises at each force.
- **Precise target** (CONJECTURE):
  - *Setup.* Hole `u` has family `Φ`, whose fillers are closed, within bound, and may contain
    placeholders `.fam v j` of a second name `v ≠ u`. `Ψ` is a family for `v` with complete
    fillers. `J = Φ ⊔ Ψ` is the joint family.
  - *Staged run.* (1) `eval t = (r, lp)`; (2) `evalG Φ (defer u r) = (r', l₁)`, a partial run in
    which the `v` copies are `fam v (i ∪ j)`; (3) `evalG J r' = (v, l₂)`.
  - *Reference.* `evalG J (defer u t) = (v, lf)`.
  - *Claim.* The staged run ends at the same `v`, with `lp ++ l₁ ++ l₂ ≡ lf` (TraceEq).
- **Needs** a generalisation of `resume_family` (470 lines, single hole, complete fillers) in
  two directions:
  - partial runs under `evalG` with a family (residual placeholders);
  - joint families, i.e. a version of `eval_shape`/`evalG_done` for several names with nested
    placeholders.

  Estimate 600–900 lines. Not moderate, so not started. The ObsEq and diamond versions would
  follow from it as for uniform fills. CONJECTURE.

## Item 1, attempted: the lazy composition lemma (MECHANISED)

Files `Core/NestedFamDefs` (350 lines), `Core/NestedFamShape` (151), `Core/NestedFamThm` (385)
and `Core/NestedFamComp` (99). No `sorry`. Full `lake build`: 849 jobs, success.
`#print axioms` on all new theorems: `propext`, `Classical.choice`, `Quot.sound`.

- **`resume_family_gen`** (Thm G). Generalises `resume_family`:
  - the partial run is `evalG Ψ` (a family whose fillers may contain the effectful hole `k`);
  - the reference family `J` agrees with `Ψ` on its names (with `k` deferred) and may have
    nested fillers (placeholders of further names).

  It is the old proof plus one new case (a placeholder), which uses `defer_transport`. New
  support lemmas: `evalG_shape`, `evalG_holeFam`, `evalG_famIn_done`. MECHANISED.
- **`resume_family_nested`** (the composition lemma):
  - *Setup.* Effectful holes `u ≠ v`; `Φ i` has only hole `v` and lies within `u`'s bound;
    `Ψ i` is complete and within `v`'s bound.
  - *Staged run.* (1) `eval t = (r, lp)`; (2) `evalG (famOf u Φ) (defer u r) = (r', l₁)`;
    (3) `evalG J (defer v r') = (val, l₂)`, with the joint family
    `J = jointFam u v Φ Ψ` (`u ↦ defer v (Φ i)`, `v ↦ Ψ k`).
  - *Claim.* The staged run ends at the same value as `evalG J (defer u t) = (val, lf)`, with
    `lp ++ l₁ ++ l₂ ≡ lf`.
  - *Proof.* Thm G twice (stage A with `Ψ = ∅`; stages B and C with `Ψ = famOf u Φ`), glued by
    trace transitivity. MECHANISED. A `#guard` example gives values
    `((0,10),(0,11))` on both sides; the logs `[5,5,6,6]` and `[5,6,5,6]` differ by
    independent swaps.
- **Where the instance operad enters.** It enters at each force, not as a gluing law. A
  placeholder `.fam v j` inside the filler of copy `i` becomes `.fam v (j ∪ i)` by transport,
  which is `afterI`'s key shift. `plugI_plugI` is not used. CHECKED-IN-CODE.
- **Not done.**
  - per-instance diamond and ObsEq (CONJECTURE: they follow from Thm G as for uniform fills);
  - more than two levels: iterating Thm G should work, since the joint family is again of
    Thm G's form. CONJECTURE.
  - `NestedFamDefs` and `NestedFamThm` exceed the ~300-line file guideline. `NestedFamThm` is
    one induction, like `PerInstanceThm` at 470.

## Next round: N13, diamond, n levels, and what the operad does in proofs

- **N13** (`N13_eager_per_copy_fill`, kernel `decide`, `Hyper/Incidence.lean`). MECHANISED.
  - *Classification:* principled. Copies inside suspended code, and their names, do not exist
    until evaluation makes them (the let-box's `tag`). So an eager per-copy fill sees one
    occurrence keyed `∅`, and the later copying duplicates that filler.
  - `plugI_tag` is the general statement: fill commutes with copying only up to a key shift.
  - Lesson: per-instance fills must be lazy.
- **Thm G over a set of holes.** `resume_family_gen` now takes a hole predicate
  `K : Nat → Bool` and defers with `deferB K`. That required:
  - new lemmas `deferB_tag`, `deferB_substG`, `deferB_copies`, `deferB_transport`,
    `done_deferB`, `pend_deferB`;
  - a shape lemma stated with `HasHoleP`.

  MECHANISED.
- **`resume_family_nested`, generalised.** `t` may contain both `u` and `v`, and `u`'s fillers
  may contain `v`. MECHANISED.
- **`resume_family_diamond`.** Two independent holes with hole-free families: both orders reach
  the rerun's value, with logs trace-equivalent to the rerun's. Proof: `resume_family_nested`
  in each order; the two joint families coincide for complete fillers. MECHANISED.
- **Per-instance ObsEq on partial states: not done.** A partial state after a per-instance fill
  carries unforced placeholders of the families already chosen. So "observationally
  equivalent" must quantify over completing families that *extend* those already chosen. That
  definition is a design choice; I'd rather agree it with you than guess. The diamond already
  gives the completed-state content.
- **n-level nesting** (statement only, CONJECTURE).
  - *Setup.* Distinct effectful holes `u₀, …, uₙ`. Families `Φₖ` (k < n) have fillers whose
    only holes are `uₖ₊₁`, within `uₖ`'s bound; `Φₙ` is complete. `t` has only hole `u₀`.
  - *Joint family.* `J uₖ i = defer uₖ₊₁ (Φₖ i)` (k < n), and `J uₙ = Φₙ`.
  - *Stage-k partial family* `Jₖ`, for `1 ≤ k ≤ n`:
    `Jₖ uⱼ = J uⱼ` for `j < k − 1`; `Jₖ uₖ₋₁ = Φₖ₋₁`; undefined elsewhere.
  - *Staged run.*
    - `eval t = (r₀, l₀)`;
    - for `k = 1 … n`: `evalG Jₖ (defer uₖ₋₁ rₖ₋₁) = (rₖ, lₖ)`;
    - finally `evalG J (defer uₙ rₙ) = (val, lₙ₊₁)`.
  - *Claim.* The staged run reaches the rerun's value: if `evalG J (defer u₀ t) = (val, lf)`,
    then `l₀ ++ … ++ lₙ₊₁ ≡ lf`.
  - *Proof plan.* Stage k is `resume_family_gen` with `K = {uₖ}`, `D = {u₀, …, uₖ₋₁}`,
    `Ψ = Jₖ`. Its hypotheses hold: `J uⱼ = deferB {uₖ} (Jₖ uⱼ)`, since `defer uⱼ₊₁ (Φⱼ i)` has
    no `uₖ` holes for `j < k − 1`.
  - *Effort.* List-indexed families and an induction over k, about 150–250 lines. Not proved.
- **What the operad does in proofs** (records updated in `claims.md` §3.2 and §3.6).
  - Neither the composition proof nor the diamond cites `plugI_plugI` or any instance-operad
    law.
  - The key shift is computed by `evalG`: a forced filler is transported to its copy.
  - The proofs use the generalised Thm 2a plus deferral commuting with transport, copying and
    substitution.
  - The instance operad specifies runtime naming and lives on runtime states.

  CHECKED-IN-CODE.
