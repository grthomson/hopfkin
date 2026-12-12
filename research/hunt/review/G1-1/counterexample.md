# G1-1 counterexample review

**Verdict: stands**, as a set-level statement, with three precision notes (none of them a counterexample):
(i) the middle term of the `;` chain, Σ_{(u,v) allowed} Cell_u P × Cell_v Q, is false for Q = ∅ (P = point: 3 vs 1). The card's "Y nonempty" excludes this case, but the chain is written without that condition. The outer equality Cell(P;Q) ≅ CellND P + Cell Q (`cellSeq`) holds for all Q.
(ii) `configRule` is the a = 0 grade of the B₊ case, not the cell law Cell(B₊P) = Cell P + 2. The cell version is not in Lean.
(iii) GL in its `cls` form, and the cell growth law, have no Lean lemma (status below).

No counterexample was found in the range checked.

## 1. Unbacked steps, attacked first

**GL (cls form).** Lean has `glue_iff`, which uses the hi/lo form `okN (hi g) (lo h)` and needs *both* sides nonempty. The `cls` form appears only inside the proof of `isCell_lex_iff`. A paper proof is short. `ok3` (Classifier.lean:24) is exactly u = d ∨ v = p. So ∀x∀y (g x = d ∨ h y = p) ⟺ (∀x g x = d) ∨ (∀y h y = p) ⟺ cls g = d ∨ cls h = p. The last step uses `cls` (Comp.lean:27): an empty block counts as done. Y must be nonempty for "all p ⟹ cls = p". X may be empty, because cls ∅ = d and ok3(d, ·) holds. The hypothesis is sharp: with Y = ∅ and g = (a), the cross pairs hold vacuously but ok3(a, d) is false. Status: PROVED (paper), CODE-CHECKED (below).

**Cell growth law.** Cell(grow S P) ≅ Cell P ⊕ {d,a} × Cell(P ∖ ↓S). Grep confirms there is no Lean counterpart: Growth.lean has only `configGrow`, and there are no hits for `Cell (growR` or `cellGrow`. Paper proof: the new element t is maximal, and its only relations are ↓S < t.
- t = p: every pair (·, p) is allowed (E), so this case is Cell P.
- t ∈ {d, a}: ok3(x, d) and ok3(x, a) both force x = d on ↓S. Since ↓S is a downset, no element of P ∖ ↓S lies below it, and pairs (d, ·) are always allowed (E). So the rest is a free cell of P ∖ ↓S.

The a = 0 grade is `configGrow` (with {D ⊇ ↓S} ≅ Config(P ∖ ↓S)). Status: PROVED (paper), CODE-CHECKED as an explicit bijection (below). It is not MECHANIZED.

**Other derivations.**
- `;`: true for nonempty Q; precision note (i) covers Q = ∅.
- `∘`: this is `isCell_lex_iff`. The empty-block failure (R3) was reproduced. Take the skeleton chain3 with an empty middle block and label (a, ∅, p): the composite is a cell, but the classes (a, d, p) are not.
- subst: the past is forced done and the future pending. The concurrent part is a configuration, by E.
- `∥`: trivial.

## 2. Controls, computed directly from the definitions

- **C-N.** Cell(N) = 8+10x+3x², Cell(wedge) = 5+5x+x², Cell(chain2) = 3+2x. The formula gives (5+5x+x²) + (1+x)(3+2x) = 8+10x+3x², which matches. Further checks:
  - N equals grow {2}(wedge 0<1>2).
  - N has 8 configurations (Lean `n_growth`: 8 = 5 + 3).
  - N has no nontrivial module, so it is lex-prime.
  - The subst remark is correct: the pair (past {2}, concurrent {0,1}) is not complete.
- **C-auto.** A = 27+54x+36x²+8x³ and B = 21+38x+22x²+4x³, both as stated, so the two are separated.
- **Also checked:**
  - C-lin: chain3 = 4+3x.
  - C-anti: anti3 = 8+12x+6x²+x³.
  - C-root: Cell(P;•) = Cell P + 2 for every P with |P| ≤ 4.

## 3. Exhaustive range: all unlabelled posets with at most 5 elements (1, 1, 2, 5, 16, 63)

Script: `research/hunt/review/G1-1/counterexample_check.py`, built on `lib/posets.py`. It runs once, in about 27 s, and reports **0 failures**.

| check | instances |
|---|---|
| GL: every complete pair X, Y (disjoint subsets, X possibly empty) in every poset, every Σ-labelling (not only cells) | 191,329 |
| Growth: every (Q, maximal t). This covers every grow S P of size ≤ 5. Checks: graded count, the explicit bijection (↓S forced done), and the a = 0 grade | 181 |
| `;` (graded, CellND P + Cell Q, all P and Q including empty) and the GL-sum for Q ≠ ∅; `∥` product | 246 pairs |
| `∘`: every skeleton with nonempty blocks, total size ≤ 5, every labelling; isCell ⟺ blocks are cells and their classes form a cell | 127,614 |
| subst: one-active cells = Σ_e Config(conc e); past done and future pending | 87 posets |
| "Σ forced": nonempty configurations on complete pairs induce a well-defined relation on classes equal to ok3. The class of the flattened labelling equals the class of the block classes | blocks ≤ 3 |

One caveat for "Σ forced": class a is realised only by blocks of size ≥ 2, so a single point gives only d or p.

## 4. C-code (Grep)

All named declarations exist:
- `cellHom` and `configHom` (Classifier.lean:46, 42)
- `hom_par`:108, `glue_iff`:162, `hom_seq`:170, `hom_lex`:185
- `Comp.cls`, `cls_eq_done`, `cls_ne_pending`, `isCell_lex_iff`, `compCell`, `compConfig` (Comp.lean)
- `cellSeqT` and `cellSumL` (CellLaws.lean)
- `configSum`, `configParT`, `configSeqT`, `configSeqLRT`, `configRule` (SP.lean)
- `configGrow` (Growth.lean:56), `n_growth` (GrowthTerms.lean:91), `subst` (Subst.lean:35)
- `Mx_seq` and `Mx_par` (StatusMatrix.lean)

Where the code differs from the card's wording:
- `cellSeq` / `cellSeqT` are proved directly, not through GL. Only `hom_seq` goes through `glue_iff`, in hi/lo form.
- `configRule` is a Config law (note ii).
- `subst` is stated for `Diss` (configuration plus enabled focus), which is the same as a cell with exactly one a. This was checked numerically above.

"Unifies" therefore describes how the laws read, not how they are proved in the code.

## Status

- GL and the cell growth law: PROVED (paper), CODE-CHECKED / BOUNDED-EVIDENCE for |P| ≤ 5. They are not MECHANIZED.
- The other laws are already MECHANIZED as named (SOURCE-PRESENT, Lean not rerun).
