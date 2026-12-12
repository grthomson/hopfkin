# P17 headline results (Hopfkin/Dissect)

Read off the code and `specs/P17-dissection.md`; no new claims. Status: **mechanised** (Lean, no
`sorry`), **checked** (`decide` or exhaustive enumeration, range stated), **conjectured**.
Namespace `Hopfkin.Dissect` unless noted. Every name below was confirmed with `#check` after a
full `lake build`.

Notation: P a finite strict order; Config P = down-closed sets (done positions); Cell P = maps to
{done, active, pending} with everything below a started position done; SP types `K, I, p+q, p;q,
p∥q, rule r p`, with shapes and a position order (`SP.lean`).

## 0. Presentation: three rules for states
Every state of a program is given by three rules (p pending, a active, d done):

| program | states |
|---|---|
| one event | p, a, d |
| P ∥ Q | pairs (s, t), s a state of P, t a state of Q |
| P ; Q | (s, Q all pending) with s a state of P, or (P all done, t) with t a state of Q |

The two cases of the ; rule overlap in one state, (P all done, Q all pending). These states are the
cells, and by the reachability theorem (`reach_iff_cell`) they are exactly the states the machine
can reach. Everything in §1 is a specialisation:
- **checkpoints:** states with no active event (configurations). Counting gives σ(p∥q) = σp·σq and
  σ(p;q) = σp + σq − 1.
- **dissections:** states with exactly one active event. ∥ gives the Leibniz rule, and ; gives
  ∂(p;q) = ∂p·(q pending) + (p done)·∂q. On chains this is McBride's dissection, with left/right
  replaced by done/pending. Which side is which is fixed by the dependency order, not by syntactic
  position.
- **B₊:** the ; rule with a single event on top (`rule r p`): σ(rule r p) = σp + p(c).
- **bialgebra laws:** counting checkpoints splits P into P|D ⊗ P|Dᶜ. Multiplicativity comes from the
  ∥ rule. The minus signs (σ(p;q) above, Loday–Ronco, the antipode) are the ; rule's overlap state,
  which would otherwise be counted twice.

## 1. Core laws (sum, ∥, ;, B₊, ∘)
| result | Lean | file | status |
|---|---|---|---|
| σ(p+q) ≃ σp + σq | `configSum` | SP.lean | mechanised |
| σ(p∥q) ≃ σp · σq (bialgebra) | `configParT` | SP.lean | mechanised |
| σ(p;q) ≃ σp·q(j) + p(c)·(σq − q(j)) | `configSeqT` | SP.lean | mechanised |
| Loday–Ronco: σ(p;q) + p(c)q(j) ≃ σp·q(j) + p(c)·σq | `configSeqLRT` | SP.lean | mechanised |
| B₊ cocycle: σ(rule r p) ≃ σp + p(c) | `configRule` | SP.lean | mechanised |
| ∂(p+q), ∂(p∥q), ∂(p;q) (dissections) | `dissSum`, `dissParT`, `dissSeqT` | SP.lean | mechanised |
| cells: Cell(p∥q) ≃ Cell p × Cell q; Cell(p;q) ≃ CellND p · q + p · Cell q | `cellParT`, `cellSeqT` | CellLaws.lean | mechanised |
| cell sum law as a natural isomorphism | `cellSumL` | CellLaws.lean | mechanised |
| the 2+2 square: for an induced 2+2 (a<b, c<d), Cell P = Cell P[a<d] ∪ Cell P[c<b], the intersection is Cell P[a<d, c<b], and each run lies wholly in one side (cf. Fahrenberg–Johansen–Struth–Ziemiański 2021) | `isCell_add`, `square_union`, `square_inter`, `square_run`, `run_in_square` | Square.lean | mechanised |
| ∥ commutes with face maps | `cellPar_face` | CellLaws.lean | mechanised |
| the laws as natural isos of polynomial functors in the done/active/pending types | `configParL`, `configSeqL`, `configRuleL`, `dissParL`, `dissSeqL` | Natural.lean | mechanised |
| composition ∘ (lexicographic sum, nonempty blocks): Cell(p∘q) ≃ cells of p with block cells of the matching class | `compCell` | Comp.lean | mechanised |
| composition for configurations | `compConfig` | Comp.lean | mechanised |
| nested states (`rule r (p ∥ q)`): outer cell with children's cells | `nested` | Nested.lean | mechanised |
| the machine: reachable from a cell = cells ahead of it (no holes); reachable quiescent states = configurations | `reach_iff_cell`, `reach_config` | Machine.lean | mechanised |
| undo: start/unstart and terminate/undo are inverse bijections | `startEquiv`, `terminateEquiv` | Undo.lean | mechanised |
| Möbius function of J(P) is (−1)^|F| on steps, 0 otherwise | `mobius_chain3`, `mobius_wedge`, `mobius_twoTwo`, `mobius_N`, `mobius_anti4` | Mobius.lean | proved in general (standard: Hall's theorem + Möbius function of distributive lattices, cited; paper Prop "antipode and Möbius"); Lean checks 5 small posets incl. N, 2+2 |
| one execution class: runs are connected by adjacent incomparable swaps, each crossing a filled 2-cell | `runs_connected`, `swap_run`, `swap_square` | Swaps.lean | mechanised |
| Cell P is a precubical set (unstart / terminate faces) | `cellCub` | Precubical.lean | mechanised |
| no run of 2+2 passes through both crossing maximal cells | `two_two_runs` | Precubical.lean | mechanised |
| Cell P is the track object of one execution iff P is an interval order | — | — | checked (all labelled orders ≤ 5; `haskell/explore/Tracks.hs`), conjectured in general |

## 2. Substitution theorem
| result | Lean | file | status |
|---|---|---|---|
| Diss P ≃ Σ focus f, Config(concurrent region of f) (any finite strict order) | `subst` | Subst.lean | mechanised |
| the same over SP shapes, and as a natural isomorphism | `substT`, `substTL` | Three.lean | mechanised |
| diagonal laws with the derivative functor ∂F | `causal_diag`, `parFree_diag` | Diagonal.lean | mechanised |

## 3. Resumability
| result | Lean | file | status |
|---|---|---|---|
| fold theorem: if the split laws hold on folded values, splits of ⟦t⟧ are the folds of (restriction to D, to Dᶜ) | `fold_split` | Fold.lean | mechanised |
| resumable ⇔ laws (given the unit laws on folded values) | `resumable_iff_laws` | FoldConverse.lean | mechanised |
| the unit hypothesis cannot be dropped | `flag_resumable`, `flag_counterexample` | FoldInst.lean | mechanised |
| pomsets satisfy the laws; fold = dependence order | `pom_laws`, `fold_pom`, `pom_fold_split` | PomLaws.lean | mechanised |
| algebras with `OrderLaws` factor through the pomset (isomorphic orders ⇒ equal folds) | `resumable_factors_pom`, `resumable_factors_pom'` | Factor.lean | mechanised |
| split laws alone do not suffice (CK forests) | `Hopfkin.Bridges.ck_not_factor` | Bridges/CK.lean | checked (decide, one pair) |
| scheduler independence: every complete run of the value machine yields the fold | `VT.run_fold`, `VT.complete_run` | Sched.lean | mechanised |
| value-machine runs = linear extensions of the position order | — (`runsAreLinExts`) | haskell/test/ResumableLaws.hs | checked (all terms ≤ 6 nodes) |
| interleaving logs are not resumable (autoconcurrency: a∥(a;b) vs a;(a∥b)) | `logs_not_resumable` | LogsFail.lean | mechanised |
| counted interleaving traces are not resumable: a;(a∥a) and (a∥a);a both have Φ_ℕ = 2·aaa, but after one a their residuals differ (a∥a vs a;a) | — | research/hunt/lines/M2/derivations.md | proved on paper (hunt M2, by enumeration) |
| step logs are not resumable ((a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a))) | `steps_not_resumable` | StepLogs.lean | checked (decide, the one pair) |
| keyed logs: linear extensions determine the order; the split read off keyed logs is configuration + restricted logs | `lin_determines`, `keyed_split`, `keyed_split_sp` | KeyedLogs.lean | mechanised |
| Core traces (Mazurkiewicz, independence I) vs checkpoints: for I-consistent orders (incomparable events have independent or equal labels; not implied by keyed), the log map Config → trace coalgebra is a coalgebra morphism iff the order is keyed (incomparable events have distinct labels; the order is generated by pairs with dependent or equal labels); collision lemma for (i), cover lemma for (ii) | `keyed_iff`, `log_factor`, `oneOne_label`, `onto_gen` | KeyedTrace.lean, KeyedTraceIff.lean | mechanised (support + multiplicity one; the "if" support half is classical) |
| ST-traces (Aceto 1991) separate SP pomsets; step logs merge exactly the Δ8b pair | — | haskell/explore/Aceto.hs | checked (≤ 6 events one label, ≤ 5 two labels); conjectured in general (cited) |

## 4. Antichain division
| result | Lean | file | status |
|---|---|---|---|
| p X ≃ p 0 ⊕ Σ_{k≥1} X^k × ◁ₖp X | `division` | Division.lean | mechanised |
| canonical form (minimal positions as the active cell) | `divisionMin`, `cellMin` | Division.lean | mechanised |
| chain rule min(p∘q) ≃ Σ_{e ∈ min p} min q_e (nonempty blocks) | `minB_lex`, `minLex` | Division.lean | mechanised |
| fails without nonempty blocks | `Lattice.min_comp` | Lattice.lean | checked (decide) |

## 5. Status classifiers and matrix laws
| result | Lean | file | status |
|---|---|---|---|
| Config P ≃ Hom((P,<), Σ₂); Cell P ≃ Hom((P,<), Σ); with payloads, natural | `configHom`, `cellHom`, `lcellEquiv`, `lcell_natural`, `lconfigEquiv` | Classifier.lean | mechanised |
| disjoint union gives the product (any allowed-pairs relation) | `hom_par` | Classifier.lean | mechanised |
| ordinal sum glues iff (latest, earliest) is allowed | `glue_iff`, `hom_seq` | Classifier.lean | mechanised |
| lexicographic sum gives the composition law | `hom_lex` | Classifier.lean | mechanised |
| M_{P;Q} = M_P · R · M_Q, graded by x^#active over any commutative semiring | `Mx_seq` | StatusMatrix.lean | mechanised |
| M_{P∥Q} = min–max convolution | `Mx_par` | StatusMatrix.lean | mechanised |
| good status relations (R ⊆ ≤, closed under enlarging intervals) are exactly those that glue by (latest, earliest) | `glue_good`, `good_of_glue` | StatusGood.lean | mechanised (pointwise) |
| good status relations are exactly the allowed-pairs relations of proper (FIFO) window families with pairwise distinct instants; their common kernel is R_{2+2}+R_{3+1} (semiorder rung) | — | research/hunt/RESULTS.md 1.5, lines/G2 | characterisation classical (Scott–Suppes; not reproved); kernel proved (written), checked n ≤ 5 |
| matrix law holds iff R is good; Catalan(m+1) good relations per order | — | haskell/explore/Status.hs | checked (all R on 2, 3 statuses; posets ≤ 3) |
| J(p;q) is the gluing of J(p), J(q); gluing = P∗C₃∗Q; Ehrenborg–Readdy Leibniz split | `GlueCheck.J_seq_glue`, `GlueCheck.glue_eq_star`, `GlueCheck.leibniz` | GlueCheck.lean | checked (decide, 9 pairs of I, I;I, I∥I) |

## 6. Containers
| result | Lean | file | status |
|---|---|---|---|
| SP descriptions denote ordered finitary containers | `OCont.ofSP_seq`, `OCont.ofSP_par`, `OCont.ofSP_rule`, `OCont.ofSP_sum_inl` | Containers.lean | mechanised (sum shapewise; no recursion) |
| Config / Cell are sub-containers of F(D+P) / F(D+A+P) | `OCont.configSub`, `OCont.cellSub` | Containers.lean | mechanised |
| Config functorial for weakly order-preserving morphisms | `OCont.configMap`, `OCont.configMap_comp` | Containers.lean | mechanised |
| Cell needs no comparable positions collapsed; counterexample | `OCont.cellMap`, `OCont.cell_needs_strict` | Containers.lean | mechanised |

## 7. Distributed checkpoints
| result | Lean | file | status |
|---|---|---|---|
| Config P ≃ {(D_S, D_T) local configurations, D_S ∪ D_T down-closed} | `configSplit` | Distributed.lean | mechanised |
| every pair consistent iff the sites are incomparable | `all_consistent_iff` | Distributed.lean | mechanised |
| par law as the special case | `configPar'` | Distributed.lean | mechanised |

## 8. Growth law
| result | Lean | file | status |
|---|---|---|---|
| Config(grow S P) ≃ Config P ⊕ {D : D(S) ⊆ D}, naturally | `configGrow` | Growth.lean | mechanised |
| S = ∅ is ∥ with a point; S = all is the cocycle law | `grow_empty`, `grow_all`, `configGrow_all` | Growth.lean | mechanised |
| every finite order is a growth term | `growth_complete`, `growth_term` | GrowthTerms.lean | mechanised |
| incomparable growth steps commute | `grow_swap` | Growth.lean | mechanised |
| SP laws as special cases | `seq_grow`, `par_grow` | Growth.lean | mechanised |
| the N order: 8 = 5 + 3 configurations | `n_growth` | GrowthTerms.lean | checked (decide) |
| the "iff" for abstract (non-positional) interpretations | — | — | not stated (ill-posed; spec Δ9 A2) |

## 9. A7 (substitution of terms, cointeraction)
| result | Lean | file | status |
|---|---|---|---|
| Cell(σ t) ≃ cells of t whose active actions carry proper cells (nonempty replacements) | `cellSub`, `cellSub'` | Replace.lean | mechanised |
| fold respects substitution, any interpretation | `fold_sub` | Replace.lean | mechanised |
| in-flight checkpoints: splits of ⟦σ t⟧ at in-flight cells | `inflight_split` | Replace.lean | mechanised |
| empty replacement breaks it (3 vs 1) | `sub_needs_nonempty` | Replace.lean | checked (decide) |
| cointeraction (Δ⊗id)δ = m^{1,3}(δ⊗δ)Δ with module/subterm contraction | — | haskell/explore/Cointeract.hs | refuted (a;(b;c), (a<b)∥c) |
| the same with connected convex classes, order quotient (admissible groupings δ); through the cointeraction, the antipode of the checkpoint coproduct Δ (not of δ) is S(P) = Σ_∼ (−1)^{#classes} P\|∼ | — | haskell/explore/Cointeract.hs; research/hunt/lines/S1 | **proved** (hunt S1(A), (B); instance of Fauvet–Foissy–Manchon 2017, doi 10.5802/aif.3100, via the collapse map quasi-poset ↦ class poset); checked ≤ 5; not mechanised |
| no-go for ∘: no grouping family that cointeracts and lets in the one-block grouping of the 2-chain keeps class statuses cells; so module inlining ∘ never cointeracts | — | research/hunt/lines/S1 (§5) | proved (hunt S1(C), set-level); module groupings fail on 69/88 posets ≤ 5 |
| **composition dichotomy**: chunking δ (connected convex classes) cointeracts with checkpoints (S1-1(A)) and on chains is the commutative Faà di Bruno coproduct, δ(C_n) = Σ_k C_k ⊗ Σ_{n₁+…+n_k=n} C_{n₁}∥…∥C_{n_k} (cf. Figueroa–Gracia-Bondía–Várilly, arXiv math/0508337; Calaque–Ebrahimi-Fard–Manchon); module inlining ∘ satisfies the in-flight cell formula Cell(P) ≅ Σ_{c̄ ∈ Cell(P/∼)} Π_{K active} (Cell(P\|K) − {all pending, all done}) exactly when the classes are modules, but does not cointeract (S1(C)). Neither has both in general; every grouping where the cell formula fails already fails at a checkpoint | — | research/hunt/lines/S1; research/d13/fdb.py | S1(C) proved (set-level); FdB on chains checked n ≤ 6; cell formula ⇔ modules checked on all 1041 (P, ∼), \|P\| ≤ 5 (fails on 737; smallest: fork a<b, a<c with {a,b}, {c}: 11 cells vs 7) |

**Remark (antipodes on chains; known).** On chains the checkpoint antipode is multiplicative inversion, Σ S(C_n) xⁿ = 1/(1 + Σ C_n xⁿ), and δ's antipode (after C₁ = 1; C₁ is group-like) is compositional (Lagrange) inversion of x + Σ_{n≥2} C_n xⁿ, e.g. S(C₃) = 2C₂² − C₃, S(C₄) = −5C₂³ + 5C₂C₃ − C₄. Checked n ≤ 6 (`research/d13/fdb.py`).

## 10. The observation ladder (Δ11; hunt M1, S2S8, G2)
V = Q{posets} with ∥ and the checkpoint coproduct Δ. ⟨P, Q⟩ = ext(P, Q) (order-preserving bijections) pairs (V, ∥, Δ) with (V′, ;, Δ_res); this is Malvenuto–Reutenauer's double-poset pairing. For a class C of target shapes, K_C = ∩_{Q ∈ C} ker ext(·, Q).

| result | Lean | file | status |
|---|---|---|---|
| V = span C ⊕ K_C; K_C is a ∥-ideal ⇔ C hereditary, a Δ-coideal ⇔ C ;-closed; then V/K_C is a bialgebra with basis C (product ∥ then straightening) | — | research/hunt/lines/M1 | proved (written); checked n ≤ 5; not mechanised |
| ladder (shape axis) chains ⊂ weak ⊂ semiorders ⊂ interval orders: kernels R_{1+1} (interleavings) ⊇ R_{1+2} (steps; Féray) ⊇ R_{2+2}+R_{3+1} (start/finish logs with FIFO completions = FIFO windows) ⊇ R_{2+2} (pointer ST) | — | research/hunt/lines/M1, G2; research/d11/ladder.py | proved (written); kernels spanned by the generators, checked n ≤ 5; FIFO start/finish kernel = R_{2+2}+R_{3+1} checked n ≤ 5 |
| start/finish logs **without pointers and without FIFO** (SF) are off the ladder: ker SF is a bi-ideal (∥-ideal: logs of P∥Q are shuffles; coideal: a cut at a balanced point is a checkpoint) with dim ker SF = dim(R_{2+2}+R_{3+1}) (2, 21 at n = 4, 5), but it is not K_C for any class C: the subspaces differ (intersection 1, 12). R_{2+2} ⊆ ker SF | — | research/d11/ladder.py | checked n ≤ 5 (n = 6 over a minute, not run) |
| II(A), bridge lemma: runs of the Cell machine ↔ (pointer word w, order-preserving bijection P → I_w), so Φ(P) = Σ_w ext(P, I_w) w and Φ is a bialgebra morphism | — | research/hunt (S2S8, reproof.md) | proved (paper); not mechanised |
| II(B), ext form: for an induced 2+2 relation ρ and an interval order K, ext(ρ, K) = 0 (ii′); every strict order straightens into strict interval orders (iii); ext(P, Q) ≠ 0 ⇒ comps P ≤ comps Q, with equality only for P ≅ Q, and ext(Q, Q) = \|Aut Q\| > 0 (iv); hence a combination is killed by every ext(·, K), K interval, iff its straightening has all isomorphism-class sums zero, i.e. on isomorphism classes the common kernel is spanned by the 2+2 relations | `ext_rel22`, `ext_rel12`, `straight_exists`, `straight_ext`, `comps_le_of_ext`, `iso_of_ext`, `extE_self`, `classSums_zero`, `kernel_iff` | Ladder.lean, LadderBasis.lean | mechanised; with the bridge lemma II(A), ker Φ = R_{2+2} (paper) |

**The worker axis.** C_k = interval orders of width ≤ k (= Forb(2+2, A_{k+1})) is hereditary and ;-closed, so K_{C_k} is a bi-ideal; it equals the kernel of pointer-ST logs of runs with at most k events active at once (k workers). Checked n ≤ 5 (`research/d11/ladder.py`: M1 criteria, direct ∥-ideal and Δ-coideal tests, kernel equality).

| k | dim K_{C_k}, n = 1..5 | generators (span K_{C_k}, n ≤ 5) |
|---|---|---|
| 1 | 0, 1, 4, 15, 62 | Milner: P = P[x<y] + P[y<x] for incomparable x, y (a∥b = a;b + b;a); these alone span, the 2+2 relations follow |
| 2 | 0, 0, 1, 7, 42 | 2+2 relations, and for each 3-antichain {x, y, z}: P = Σ_{6 ordered pairs} P[u<v] − Σ_{3 bottoms} P[u<v, u<w] − Σ_{3 tops} P[v<u, w<u] (i.e. A₃ = 6·(C₂+1) − 3·V − 3·Λ); neither family spans alone |
| 3 | 0, 0, 0, 2, 18 | 2+2 relations, and for each 4-antichain: A₄ = 12·(C₂+1+1) − 12·(V₂+1) − 12·(Λ₂+1) + 4·V₃ + 4·Λ₃ + 6·K₂,₂ (coefficients over isomorphism classes; spread evenly over the labelled copies on the antichain); neither family spans alone |

Here V = one element below two, Λ = two below one, V₃/Λ₃ = one below/above three, K₂,₂ = two below two, and "+1" adds an isolated element. A_{k+1}'s expansion is its normal form in V/K_{C_k}, computed exactly.

**The family.** k = 1: Milner's expansion law alone. 2 ≤ k < ∞: the 2+2 relations plus the expansion law of A_{k+1}. k = ∞ (no worker bound; pointer ST): the 2+2 relations alone (II(B)). Status: checked k ≤ 3, n ≤ 5; k = ∞ mechanised in ext form (`kernel_iff`).

**Limit of the ladder.** Start/finish logs without pointers have a kernel that is a bi-ideal but not a shape-class kernel K_C (row above, Δ11b 2b). With FIFO completions they equal the semiorder rung (Δ11b 2c, checked n ≤ 5). **Open problem:** classify the compositional observations (log maps whose kernel is a bi-ideal) beyond shape classes.
| straightening as an ST-equivalence checker: `straighten :: [Pattern] -> Program -> NormalForm`; [2+2] normal forms 1,1,2,5,15,53; [2+2, 3+1] Catalan 1,1,2,5,14,42; preserves pointer-ST logs; decides their equality | — | haskell/src/Dissect/Straighten.hs, test/StraightenLaws.hs | checked (≤ 5; equality on all pairs ≤ 4) |
| S2(C): Φ is injective on series-parallel posets (span SP ∩ R_{2+2} = 0) | — | — | **conjectured** (full rank on SP, unlabelled n ≤ 5, labelled n ≤ 4) |

**Remark (M3, Turi–Plotkin).** With ∥ annotated by start order, the Cell machine is a positive GSOS specification whose run series is Φ. The Turi–Plotkin congruence theorem then gives the *ideal* half of II(B) (compatibility with ∥ and ;). The *coideal* half (resumability) comes from checkpoints instead: states after a balanced prefix are quiescent and are fresh programs on P|Dᶜ (`cellConfig`, `reach_config`). Over the plain syntax {atoms, ∥, ;} there is no pointer-labelled transition system on terms. Not mechanised.

**Remark (M4, negatives).** The SP term algebra is not initial for the fold laws (`seq nil leaf ≠ leaf`). Cell and Config are state spaces, not algebras, so a catamorphism is not a morphism out of them. Config P is not the free commutative applicative: a chain a<b has 3 configurations, not 4, and an applicative's state space is Config of an antichain. Selective functors have no P17 counterpart. Relational and linear kernel conditions differ: multiset logs pass the linear one on all posets ≤ 5 but fail the relational one on 24 of 40 classes.

**Remark (M5, containers).** On chains the cell comonad is Uustalu–Vene's non-empty-list dataflow comonad. In general it is a directed container whose positions are cells, not events: shapes (P, A) with A the active antichain, and ∥ is the Hancock tensor (Cell(P∥Q) ≅ Cell P × Cell Q). With events as positions no zipper comonad exists (no canonical focus when 0 or ≥ 2 positions are active). Mechanised at the configuration level in the hunt scratch (`futureEquiv`), not in Hopfkin.

## 11. Dynamic execution: updates, discovery, build systems (Δ12)
A change P → P′ of the order on keyed events is *admissible at* a state c if c is a cell of P′.

| result | Lean | file | status |
|---|---|---|---|
| A1: on the same events, Cell P ⊆ Cell P′ ⇔ <_{P′} ⊆ <_P; with added (pending) events, ⇔ no new dependency among old events and no old event above a new one | `cell_subset_iff`, `cell_subset_add_iff` | Migration.lean | mechanised |
| A2: admissible at c ⇔ c reachable in P′ | `admissible_iff_reach` | Migration.lean | mechanised |
| A3: Cell(grow S P) ≃ Cell P ⊕ {d,a} × {cells of P with ↓S done}; every growth step is admissible; at a discovery the new event is enabled | `cellGrow`, `grow_admissible`, `discovery_enabled` | Migration.lean | mechanised (the form Cell(P∖↓S) is not stated) |
| A4: replaying the log of a dynamic execution (keyed machine steps + change markers) reconstructs order, undiscovered set and state; the state is reachable in the current order; continuations stay cells; the run can complete | `dyn_resume`, `exec_replay`, `exec_inv` | DynExec.lean | mechanised (strict orders, finite pre-allocated keys; nothing about computed values; does not use `resumable_iff_laws`) |
| A5: admissibility is checked per ∥-component; at a consistent cut D, admissible ⇔ no pending event becomes a predecessor of a done one | `admissible_par`, `admissible_checkpoint` | Migration.lean | mechanised; the coproduct-term form (P\|D ⊗ P′\|Dᶜ) is not mechanised (`migrate_term` only restates its hypotheses) |
| B: BSalC Def 3.1 holds for builds resumed from every reachable state (static deps; dynamic deps by a restarting scheduler recording order changes); an eager scheduler fails | — | haskell/explore/Dynamic.hs | checked n ≤ 5 |
| C1: with one label, interleaving, step, start/finish and pointer-ST logs fail to determine the crashed state on the same posets (1/5, 8/16, 47/63 for n = 3, 4, 5); keyed logs never fail; smallest witness • ∥ (•<•) | — | Dynamic.hs | checked n ≤ 5 |
| C2: A1, A2 exhaustively; of admissible (P, P′, c), 14231/31735 have a history that fails naive replay under P′ (a change marker is needed) | — | Dynamic.hs | checked n ≤ 4 (A1, A2 also n = 5) |
| C3: bits per event (log₂ #logs / n): interleaving 0, step 0.54, start/finish 0.70, pointer-ST 1.14, keyed 1.57 | — | Dynamic.hs | checked n = 5 |
| C4: `straighten` time per poset 0.0005 s (n = 5), 0.011 s (n = 6), 0.34 s (n = 7, sample); grows ≈ ×20–30 per element (canonicalisation) | — | Dynamic.hs | measured |
| C5: this repo's 129-module import graph, 4 workers, 100 crashes: resumed builds correct; a migration (drop one import, add a module on top) admissible at every crash | — | Dynamic.hs | checked (sampled) |

**Prior art (cited, not read in full).** Malvenuto–Reutenauer, arXiv 0905.3508 (double-poset pairing); Foissy, arXiv 1101.5231; Foissy–Malvenuto–Patras, arXiv 1612.00303 (quasi-posets); Féray, doi 10.46298/dmtcs.6344 (step kernel); Fahrenberg–Johansen–Struth–Ziemiański, doi 10.1017/S0960129521000293 (interval orders, ST and the square); Fauvet–Foissy–Manchon, doi 10.5802/aif.3100. Hunt G1's cell growth law is deferred to Δ12.
