dies — not bialgebraic: (U) and (E) are already the set-level shadow and survive it unchanged; no part uses linearity, coassociativity or the antipode.

# M4-1 shadow review

## The shadow
The set-level shadow keeps the same operations `unit, leaf, seqM, parM, rootM` with Boolean
coefficients: the split is a relation `M -> M -> M -> Prop` (a `Set (M x M)`-valued map), with no
sums, no multiplicities, no coassociativity and no antipode. That is exactly the card's setting.
`ResAlg.split : M -> M -> M -> Prop` (Fold.lean:50) and `Laws` (Fold.lean:107-113) are stated
relationally. "Bialgebra law" (`BialgLaw`, Fold.lean:95) only says that the split of `parM x y` is
the pointwise product of the splits of x and y, as relations. That is a homomorphism into
(relations, pointwise product), not a Hopf structure. Coassociativity is never assumed or used,
and nothing in the card mentions an antipode. So the shadow is the claim itself.

## Each part, tested
- **(U)**: survives as stated. Proof on the shadow: `fold_split` (Laws => Resumable, used in
  `resumable_iff_laws`, FoldConverse.lean:101) gives `S (den t s) = Spl t s` for any law-satisfying
  S, and `img_den` (FoldConverse.lean:69) covers every m in Img. Structural recursion forces the
  split. No sums are involved.
- **(E)**: survives as stated. (=>) is immediate from (U). (<=): under KerCond, `canon` is
  `Resumable` by construction, and `laws_of_resumable` (FoldConverse.lean:81) gives `Laws`. This is
  the relational "factors through the quotient iff kernel inclusion" argument.
- **What linearity would change**: only the *linear* analogue (Δ = Σ_D, ker ⟦·⟧ ⊆ ker (⟦·⟧⊗⟦·⟧)Δ)
  has a different kernel condition. The card's C-shadow row already says the linear and
  relational KerCond disagree on multiset logs. The card states and uses only the relational one.
  The title's "ker ⟦·⟧ ⊆ ker Spl" is linear phrasing, but the body (E) is the pairwise relational
  condition. Nothing in the card needs the linear version.

## Bounded evidence (`shadow_check.py`, BOUNDED-EVIDENCE)
I enumerated all 72 unlabelled SP posets with at most 5 elements: 6 chains (C-lin) and 6
antichains (C-anti). The 16 non-SP posets (C-N) are excluded, as the card says. I added the C-auto
pair. Each target is a value-level `seqM/parM` algebra. I compared KerCond with whether the
canonical relational split satisfies unit, leaf, bialgebra and LR laws on Img (pairs with
|P|+|Q| ≤ 5).

| target | classes | KerCond violations | law failures of canon | C-auto (fold eq, Spl eq) |
|---|---|---|---|---|
| iso class (free) | 72 | 0 | 0 | (F, F) |
| size | 6 | 0 | 0 | (T, T) |
| multiset log (n, #ext) | 32 | 18 | 82 | (F, F) |
| (size, height) | 16 | 6 | 102 | (T, T) |

In every target, KerCond holds exactly when the canonical split satisfies the laws, as (E)
predicts, entirely at the Boolean level. On the C-auto pair the unlabelled multiset log separates
the two values (90 vs 60), and so does the free target. `size` and `(size, height)` merge the pair
and give it equal Spl. So C-auto produces no KerCond violation in any of these targets.
`(size, height)` still fails KerCond on 6 other classes. C-root (the `rootM`/cocycle law) was not
enumerated, because the poset library has no rule nodes. The cocycle step in the proof is the same
relational recursion (`spl_rule`).

## Other findings
- The statement cites `M4.split_unique` and `M4.exists_iff`, but Grep over Hopfkin/ finds neither
  name. The existing Lean lemmas imply both in a few lines, but as cited they are **not
  MECHANIZED**. The correct status is PROVED (on paper, from `fold_split`, `laws_of_resumable` and
  `img_den`).
- The analogy to CK (Δ forced by multiplicativity plus the B₊ cocycle) holds only in the shape of
  the argument: an initial-algebra uniqueness. It carries no Hopf content in this card.

Range checked: controls C-lin, C-anti and C-auto, plus all unlabelled SP posets with at most 5
elements, for 4 targets. C-N and C-root were not enumerated.
