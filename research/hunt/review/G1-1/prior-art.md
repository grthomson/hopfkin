# G1-1 review: prior-art

**Verdict: weakened.** The card's central lemma GL is not new. The project already has it: `glue_iff` states it in hi/lo form, `glue_good` (StatusGood.lean) proves it for any good relation, and it is the cross-block step inside `isCell_lex_iff`. Four of the six derived laws (;, B₊, ∘, subst) and ∥ are already mechanised, and most of them come from one gluing argument. The only new instance is the cell-level growth law. It holds (checked below), but it follows directly from `configGrow`. It is also the cell (Boolean-interval) form of a standard lattice construction, Day's doubling of J(P) along the filter [↓S, P]. So the card is weakened to: **an expository restatement of mechanised lemmas, plus one unmechanised corollary (cell growth) that is easy and whose content is known.** It is not a new result. Status: the GL restatement is PROVED (a 3-case argument on top of `glue_iff`, see below). Cell growth is BOUNDED-EVIDENCE plus a paper proof, and is not mechanised.

## 1. Prior art inside the project

| card item | already present | where |
|---|---|---|
| GL, hi/lo form: all cross pairs allowed iff `okN (hi g) (lo h)` | `glue_iff` | Hopfkin/Dissect/Classifier.lean:161-166; paper/P17-theorems.md:72; specs/P17-dissection.md:202, 475 |
| GL for every "good" relation R, plus the converse (gluing forces R to be good) | `glue_good`, `good_of_glue` | Hopfkin/Dissect/StatusGood.lean:45-80; specs/P17-exploration.md:33 |
| GL, cls form (`ok3 (cls g) (cls h)`) | in the proof of `isCell_lex_iff`. The forward direction uses `cls_ne_pending` then `cls_eq_done` on a cross pair; the backward direction is the converse. Both run over the pairs `lp i j` | Hopfkin/Dissect/Comp.lean:48-63 |
| ; (`cellSeqT`), B₊ (`configRule`), ∘ (`hom_lex`, `compCell`, `compConfig`) | mechanised. `hom_seq` is proved by `rw [← glue_iff]` | Classifier.lean:170-188; Comp.lean:68-97; CellLaws.lean:115; SP.lean:194 |
| "Σ is forced: classes of Σ₂-blocks are Σ with ok3" | this is what `compConfig`'s type says: configurations of a lex sum = block configs whose `cls ∘ statB` form a **cell** of p | Comp.lean:86-97 |
| subst | `subst` is proved directly | Subst.lean:34 |
| growth, configuration level | `configGrow` | Growth.lean:56 |
| Cell = Boolean intervals of J(P); J(p;q) = gluing of J(p), J(q) | `Lattice.lean` counts; `GlueCheck.J_seq_glue` | Lattice.lean:4, 34, 39; specs/P17-dissection.md:162, 369, 509-515 |
| growth, cell level | **absent.** Neither `Growth.lean` nor `GrowthTerms.lean` has a `Cell` statement | grep `growR`/`downC` hits only Growth*, Containers, Comp, Classifier |

The cls form follows from `glue_iff` in three cases. With d=0, a=1, p=2, `okN s t` means s<t or s=t≠1.
- hi g = 0: the pair is allowed.
- lo h = 2: the pair is allowed.
- Otherwise hi g ≥ 1 and lo h ≤ 1, so neither s<t nor s=t≠1 can hold, and the pair is not allowed.

So `okN (hi g) (lo h)` iff cls g = d or cls h = p, which is `ok3 (cls g) (cls h)` (PROVED here, by paper argument). When X is empty, GL still holds under Lean's `cls` convention (empty → d). When Y is empty, `cls h = d` and GL fails unless cls g = d, so the card's "Y nonempty" hypothesis is needed and is enough.

The card's own C-prior row admits that "`isCell_lex_iff` already contains it in proof". The search confirms this, and adds that `glue_iff` and `glue_good` state it as named theorems.

## 2. Prior art in the literature

No web access. For each item I say whether I am confident of the exact statement or only of its general content. No theorem numbers are claimed.

- **Down-sets of disjoint and ordinal sums.** Stanley, *Enumerative Combinatorics* vol. 1, ch. 3: J(P+Q) ≅ J(P)×J(Q), and J(P⊕Q) is J(P) stacked on J(Q) with the top of one identified with the bottom of the other. *Confident of the content; section number not given.* With Cell P = Boolean intervals of J(P) (already recorded in the project), the ; law reduces to this fact plus one observation: in a glued lattice, a Boolean interval cannot have the glue point in its interior, because that point is comparable to everything. So `cellSeqT` (CellND P + Cell Q) is a corollary. The project already makes this connection (GlueCheck; Ehrenborg–Readdy 1998, which the project cites). *Ehrenborg–Readdy: general content only, as cited in the project.*
- **Cells as cubes of J(P).** A cell of P is a pair (D, A): D is a down-set and A is a set of minimal elements of P∖D. This is the cube [D, D∪A] of the cube complex of the distributive lattice J(P). Ardila–Owen–Sullivant, "Geodesics in CAT(0) cubical complexes" (Adv. Appl. Math., 2012), describe rooted CAT(0) cube complexes as posets with inconsistent pairs. When there are no inconsistent pairs, the cubes are (ideal, subset of its maximal elements), the order-dual of the cell convention used here. *General content confident; exact formulation and numbering not asserted.* The grading x^{|A|} is cube dimension. So Cell(P) = Σ_{D∈J(P)} (1+x)^{|min(P∖D)|}, which gives chain_n: (n+1)+nx and antichain_n: (2+x)^n, matching C-lin and C-anti.
- **Growth = Day doubling.** J(grow S P) = J(P) ⊔ {I∪{n} : I ⊇ ↓S}. This is A. Day's doubling L[C] = (L∖C) ∪ C×2 of L = J(P) along the convex set (a filter) C = [↓S, P] ≅ J(P∖↓S). *Confident that the construction is Day's (lattice-theory doubling, c. 1970–1992); exact paper and statement numbering not asserted.* Taking cubes of a doubled filter gives cubes of L (n pending), plus cubes of C (n done), plus cubes of C × an edge (n active). That is exactly Cell P ⊕ {d,a} × Cell(P∖↓S). The cell growth law is therefore the cube count of a Day doubling. In project terms, it follows from `configGrow` and the bijection {D ⊇ ↓S} ≅ Config(P∖↓S).
- **Lexicographic sums / substitution decomposition.** Möhring–Radermacher, "Substitution decomposition for discrete structures and connections with combinatorial optimization" (Ann. Discrete Math., 1984), and Möhring, "Computationally tractable classes of ordered sets" (in Rival (ed.), *Algorithms and Order*, 1989). Both treat parameters that are computable from the quotient and the factors of a substitution decomposition. Counting ideals of a lexicographic sum from the quotient and the blocks is a standard example. *General content only; I cannot confirm from memory that either text states the ideal-counting rule, or its 3-class quotient form, as a named result.* GL with `cls` as the summary map is exactly what makes Cell compositional in this sense. The 3-valued quotient (all-in, all-out, partial) used for ideals of a lex sum is the standard device.
- **The GL mechanism itself.** Take a relation R on a chain that is closed under widening intervals. Then ∀x∈X ∀y∈Y R(g x, h y) reduces to R(max g, min h). This is folklore and I know no single citable statement. The project's `glue_good`/`good_of_glue` is a sharp form of it (it is both necessary and sufficient), and is better than anything I could cite.
- **BRIEF C-prior list.** None of these supplies GL as a theorem: Joni–Rota, Schmitt, Takeuchi, ABS, Kock 2017, Abbott et al., McBride, Bird et al., Cartier–Foata, Lodaya–Weil. McBride's dissection is the chain case (C-lin), as the card says. I agree with the card's "not an instance" for each of these.

## 3. What was computed (research/hunt/lib/posets.py; script in the session scratchpad, not committed)

- GL in cls form, compared against the brute-force cross-pair test, over all labellings g ∈ Σ^m, h ∈ Σ^k with 0 ≤ m ≤ 4 and 1 ≤ k ≤ 4: 14520 pairs, no failure.
- Cell growth law as an x-graded polynomial identity, Cell(grow S P) = Cell P + (1+x)·Cell(P∖↓S). Checked for every unlabelled poset P with |P| ≤ 4 (so |grow S P| ≤ 5) and every subset S ⊆ P: 307 (P, S) pairs, no failure. BOUNDED-EVIDENCE. The paper proof in §2 (Day doubling, or directly: n not pending forces ↓S to be done) covers all finite P.

## 4. Net assessment for the card

- GL: already in the project, mechanised as `glue_iff` and `glue_good`, and in cls form inside `isCell_lex_iff`. **Dies as a claim.**
- Unification of ;, B₊, ∘, ∥, subst: true, but it reorganises existing proofs, and `hom_seq`/`hom_lex` already go through `glue_iff`. Expository value only.
- Cell-level growth law: new to the project and correct. It is an easy corollary of `configGrow`, and a known lattice construction (Day doubling + cubes of J(P)). It is a borderline exercise; it does not meet the "independent interest" bar on its own.
- The reading ("a module seen across a complete dependence is one task whose state is its class") is the standard summary-map view of substitution decomposition, specialised to Σ.
