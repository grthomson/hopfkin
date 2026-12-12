# G1-1 shadow review: block gluing lemma

**Verdict: dies as a bialgebra claim, because it is not bialgebraic.** The set-level shadow keeps
every claimed consequence unchanged. None of the card uses linearity, coassociativity or the
antipode. Its own C-shadow row already concedes this, and this review confirms it. The set-level
content stands, with 0 failures in range. Whether that content is worth keeping as a set-level
unification is for the prior-art and relevance reviews to decide, not this one.

## The shadow

The shadow keeps the same operations, but on finite sets with no linear structure:
- finite strict orders with `par` (disjoint union), `seq` (ordinal sum), lexicographic sum,
  `grow S`, and restriction to `conc e`;
- the functor `Cell(P) = Hom(P, (Σ, ok3))`, which is a finite set, graded by the number of `a`s;
- `cls` on nonempty labellings.

No vector space, no collected tensors, no Δ, and no S. Each law on the card is then a bijection of
finite sets. I tested each one pointwise, meaning the explicit forward map, its image and
injectivity, and not only the counts.

## GL needs no structure at all (PROVED, one line)

`ok3(u,v) ⇔ u = d ∨ v = p` (it holds for dd, da, dp, ap, pp and fails for ad, aa, pd, pa). So:

"all cross pairs allowed" ⇔ ∀x∀y (g x = d ∨ h y = p) ⇔ (∀x g x = d) ∨ (∀y h y = p) ⇔ cls g = d ∨ cls h = p ⇔ ok3(cls g, cls h).

The third step uses Y ≠ ∅: if Y is empty, cls h = d and the equivalence fails (this is R3). E is
the same fact read off the table. GL is a statement about the 3-element relation Σ alone, a
propositional tautology about ∀∀ over a disjunction. It does not depend on P or on any algebra.

## What was checked (CODE-CHECKED, BOUNDED-EVIDENCE)

Script: `research/hunt/review/G1-1/shadow_check.py`, which imports `research/hunt/lib/posets.py`.
One run takes about 10 s. Universe: all unlabelled posets with at most 5 elements
(1, 1, 2, 5, 16, 63), plus the controls.

| claim | shadow test | instances | result |
|---|---|---|---|
| GL | all g ∈ Σ^{≤4}, h ∈ Σ^{1..4} | 14520 pairs | holds. With Y = ∅ it fails (R3 confirmed) |
| Σ forced | nonempty {d,p}-blocks of size ≤3 under ok2: cross-behaviour has exactly 3 classes = cls, and the induced table = ok3 | 14 blocks | holds |
| ; (`cellSeqT`) | pointwise map Cell(P;Q) → CellND P ⊔ Cell Q; if cls(c\|P) ≠ d, then c\|Q is all p | P,Q ≠ ∅, \|P\|+\|Q\| ≤ 5: 71 | bijection |
| B₊ (`configRule`) | Cell(P;pt) = Cell P + 1 + x (count +2, the C-root claim) | \|P\| ≤ 4: 24 | holds |
| ∥ (`hom_par`) | Cell(P∥Q) = Cell P · Cell Q | 71 | holds |
| ∘ (`isCell_lex_iff`) | iff checked on **every** Σ-labelling of every lex sum, blocks nonempty, total ≤ 5 | 606 lex sums | holds. An empty top block breaks it (R3) |
| growth (new cell law) | pointwise map Cell(grow S P) → Cell P ⊔ {d,a} × Cell(P∖↓S); if c(new) ≠ p, then ↓S is all done | all P ≤ 4, all S ⊆ P: 307 | bijection |
| subst (`subst`) | one-`a` cells → Σ_e Config(conc e); ↓e is all d, ↑e is all p | all 87 nonempty posets ≤ 5 | bijection |
| controls | chain3 4+3x; anti3 8+12x+6x²+x³; N 8+10x+3x², both directly and via the growth law from the wedge; C-auto 27+54x+36x²+8x³ vs 21+38x+22x²+4x³ | | all match the card |

Total failures: 0. Every growth instance at size ≤5 is covered, since every poset arises as
`grow (↓m∖m) (P∖m)` for a maximal element m. So the growth law also recursively determines Cell on
the whole range.

## Does any part need the bialgebra?

No. I looked for the only places where the P17 bialgebra could carry weight. Neither is on the card.

1. **Δ² reading.** A cell is the same thing as a pair of nested downsets D ⊆ D′ (D = d-set,
   D′ = d∪a-set) with D′∖D an antichain. So `Cell_x(P) = (ζ ⋆ α_x ⋆ ζ)(P)` with
   `α_x(Q) = x^{|Q|}[Q antichain]`, a sum over the terms of Δ². I checked this with `ps.delta`
   under both bracketings, (Δ⊗id)Δ and (id⊗Δ)Δ, on all 87 posets: they agree with each other and
   with the direct count. Coassociativity enters only as the set bijection "nested downset pairs,
   counted from either end", which is its own shadow. This reading explains ∥ (a convolution of
   characters is a character), but `hom_par` is already the set-level proof.
2. **Antipode.** Cell(P)(−1) = 1 for every P, which is equivalent to α₋₁ = ζ∘S. I checked
   ζ(S(P)) = (−1)^{|P|}[P antichain] with `ps.antipode` on all 87 posets. This is the only place
   the antipode appears. It is classical: it is the Möbius function of the distributive lattice
   J(P) (Rota). Its set-level proof is the sign-reversing involution that toggles one maximal
   element of D′. The card does not claim it, and adding it would not rescue the card as a
   bialgebra result.

So the bialgebra appears only as an index set: Config(P) indexes the terms of Δ(P), and Cell(P)
indexes the Δ² terms with an antichain middle. No consequence on the card changes when the linear
structure is removed.

## Range and status

- GL and E: PROVED above in one line. The script check is redundant confirmation.
- ;, ∥, ∘, growth, subst, B₊, Σ-forced: CODE-CHECKED as pointwise set bijections on all
  unlabelled posets with ≤5 elements (blocks nonempty, total ≤5). That is BOUNDED-EVIDENCE for the
  growth law, which has no Lean proof (Growth.lean has `configGrow` only). The rest are
  already MECHANIZED in Lean (`cellSeqT`, `hom_par`, `isCell_lex_iff`/`compCell`, `subst`,
  `configRule`): SOURCE-PRESENT, NOT RECHECKED. I did not run Lean.
- Not checked: posets with more than 5 elements, labelled posets, and the shape-indexed (`…T`)
  program-level versions beyond their poset content.
