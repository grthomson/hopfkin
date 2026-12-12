# M4 card 1: the checkpoint split is determined by the operations (CK-style uniqueness), and exists iff ker ⟦·⟧ ⊆ ker Spl

## Statement
Setting (`Fold.lean`). A *ResAlg* on a type M is operations `unit, leaf, seqM, parM, rootM r`
plus a relation `split m d p`. `den t s` = fold of the SP shape `(t,s)`; `Img` = folded values;
`Spl t s d p` ⇔ ∃ configuration (down-set) D of `(t,s)` with `d = ⟦t|D⟧`, `p = ⟦t|Dᶜ⟧`. `Laws` =
unit, leaf, bialgebra (∥ multiplicative), infinitesimal (Loday–Ronco on ;), cocycle (B₊ on rule)
split laws, on Img. Fix the operations and assume `UnitLaws` on Img (seqM unit is a two-sided unit
on Img, parM unit unit = unit). "Bialgebra" below is the Hopf-algebraic sense (product +
split/coproduct), never Turi–Plotkin.

**(U) Uniqueness.** If two split relations S₁, S₂ both satisfy `Laws`, then S₁ m = S₂ m for every
m ∈ Img. (Lean: `M4.split_unique`.)

**(E) Existence.** Some split relation satisfies `Laws` iff the *kernel condition* holds:
`den t s = den t' s'  ⇒  Spl t s = Spl t' s'` (as relations on M). The split is then
`canon m d p :⇔ ∃ t s, m = den t s ∧ Spl t s d p`. (Lean: `M4.exists_iff`.)

So resumability is a *property* of the operations, not extra structure: as in Connes–Kreimer,
where Δ on H_R is forced by multiplicativity + the B₊ cocycle, the laws force the split. Unlike CK
(H_R free, existence automatic) an arbitrary target needs (E): the fold may not identify two terms
whose checkpoint sets differ.

## Kind
(d) Abstraction (the split is canonical, not chosen), with (a) unification: (E ⇒) is the argument
used ad hoc in `logs_not_resumable` and `steps_not_resumable`; (E ⇐) with `fold_split` gives
`resumable_iff_laws` without assuming a split.

## Structure used
Product (∥, bialgebra law), Loday–Ronco infinitesimal law (;), B₊ cocycle (rule), units. No
antipode (no "Hopf"). Set-level (relational) split; see C-shadow for the linear version.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain | Only `;`: the split of a word-like value is forced to be deconcatenation-like (LR law = McBride/Joni–Rota interval splitting of a chain); unique. |
| C-anti | antichain | Only ∥: split forced multiplicative from leaves = CK primitive-forest Δ restricted to the core image (Kock 2017); (U) is CK's uniqueness of Δ on the polynomial algebra. |
| C-N | N poset | Not an SP shape, so outside (U)/(E) as mechanised (Lean is over SP terms). Meaningful only via `growth_term` encodings — not done. |
| C-auto | (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)) | (E) turns "folds equal, Spl differ" into "no split at all" — the `steps_not_resumable` proof is an instance. For multiset logs the pair is separated (90 vs 60 words), relational KerCond holds on the pair (kercheck.py). |
| C-root | rooted order | rule = B₊; (U) is the cocycle uniqueness of CK on rooted trees. Directed containers (Ahman–Uustalu) have no split, nothing to compare. |
| C-shadow | set-level shadow | **The claim is set-level.** Linear analogue (Δ linear, sum over D) has the same proof shape, but the kernel conditions differ: multiset logs (lin. extensions with multiplicity, shuffle/deconcatenation) satisfy the linear identity on all unlabelled posets ≤ 5 and both controls, yet fail the relational KerCond on 24/40 classes; set logs fail relationally on a∥(a;b) vs a;(a∥b). So the relational/linear distinction is real, but this card does not use linearity — risk: "not bialgebraic". |
| C-prior | known | (U) is the relational, LR+cocycle version of CK's universal property (Connes–Kreimer 1998, Thm on B₊) and of initial-algebra uniqueness; (E) is a standard "map factors through a quotient iff kernel inclusion" argument. Linear identity for multiset logs = classical (Malvenuto–Reutenauer / ABS): poset → shuffle algebra is a coalgebra map. Not new as mathematics; new as a statement about P17's split. |
| C-code | existing | Unifies/uses `fold_split`, `laws_of_resumable`, `resumable_iff_laws`, `img_den`; characterises when `logs_not_resumable`, `steps_not_resumable`, `keyed_split`, `pom_laws` can hold. |
| C-trivial | generalisation | New instance: none of independent interest beyond reproving the two negative results; the multiset-log linear fact is classical. Proof is ~20 lines from existing lemmas. **Likely dies here.** |
| C-reading | programmer | "You never design a checkpoint function: if your semantics can resume at all, its checkpoints are exactly the folds of done/pending restrictions; and it can resume iff it never identifies two programs with different checkpoint sets." Improves on resumable_iff_laws, which presupposes a candidate split. |

## Status
(U), (E): mechanised (scratch `research/hunt/lines/M4/Unique.lean`, `lake env lean` exit 0, no
sorry, no warnings). SP shapes only (non-SP orders such as N not covered).
Linear/multiset-log facts: checked (`kercheck.py`, unlabelled posets ≤ 5 + controls).

## Kill test
A ResAlg with UnitLaws, KerCond true, where `canon` fails a law — impossible if Unique.lean
compiles. Card dies on C-trivial if the reviewer judges (E) a routine corollary (it is short).

## Why a PL person would care
It answers "is the checkpoint/resume API part of the semantics or a choice?": it is forced, and
the only obstruction to having one is the fold's kernel (autoconcurrency in the log examples).
