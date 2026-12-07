# Hypersequent layer: design note (keep aligned with the λ-core)

Purpose: Thm 6 (cut elimination for the graded hypersequent calculus with holes) must be able
to start without redesign. Update this note whenever a core design choice affects it.

## Judgements

A hypersequent is a multiset of components Γᵢ ⊢ Δᵢ, each a graded sequent; holes appear as
graded hypotheses u :: τ[Γ] @ r with an effect bound (footprint). A concurrent completion
state is a trunk (shared multi-hole context) plus a hypersequent of open components.

## Rules

- **Internal graded rules**: the graded modal λ-core (Granule), one component at a time.
- **External structural rules on components**: external weakening (no correlated resource
  created), external contraction (only for copyable / group-like components), Split (grades
  conserved across the parts: Γ = Γ₁ + … + Γₖ).
- **Mix**: juxtapose independent components (internalises the meta-level forest product;
  they correspond but are not identified).
- **Communication** (logic track only): for components with overlapping effect footprints.
- **Gen**: the only way to create linked resources across two instances.
- **Distribute** = prune (Δ): send an antichain of sub-tasks out as components.
  **Assemble** = Cut + Mix: plug results back in (GL / grafting).

## Cut-reduction cases that are new because of grades and holes

- box vs contraction: Lemma 1 (binomial / divided-power split of the grade; Vandermonde).
- box vs box: Lemma 2 (nest δ; residue (2^r + 1)^s − 2^{sr}).
- linear steps: Lemma 4 (input preserved plus residue).
- **Cut against a hole = fill.** Uniform fill is parallel substitution (Tait–Martin-Löf);
  per-instance fill its indexed form, keyed by site. Fillers are transported to the instance
  (`transport` in `Core/Fill.lean`: the instance's sites extend every name inside the filler).

## Instance splits across components

Distributing one hole's copies across components is the instance-side split of I(u):
I(u) = I₁ ⊔ … ⊔ Iₖ, each part keyed by site sets. Per-instance families restrict along the
split. Disjoint splits commute (species split Δ); nesting is associative (`cross_cross`).

## Effects

Events carry labels; independence is a symmetric relation on labels (`Core/Trace.lean`,
Mazurkiewicz traces). Components with independent footprints commute (Mix). Overlapping
footprints need the communication rule. In the λ-core this is the running-ahead rule of
`eval` (`pend`, `mayRunAhead`).

## Two tracks

- **PL track: Mix only** (no communication). Deadlock freedom trivial; Cuts never cross
  components, so cut elimination reduces to the single-component fragment (T0) plus Mix
  commuting conversions.
- **Logic track: communication.** Full cut elimination (Thm 6), starting from
  Kokke–Montesi–Peressotti's proof for HCP and Marshall–Orchard graded sessions.

## Strategy and measure (intended)

Lexicographic: (multiset of Cut degrees, grade-weighted size, number of pending holes). Grades
are exact naturals or size polynomials evaluated at a fixed assignment, so box-vs-box and
box-vs-contraction reductions decrease the first component after Taylor expansion (finite).
Cut against a hole is not reduced until filled (holes are postponed Cuts); after filling it is
an ordinary Cut. To check: interaction of the measure with external contraction of copyable
components.

## Residual forms (from the λ-core; T0 types exactly these)

Values: `const`, `pair`, `box t`, `lam x t`, holes, `fam`. Residuals: `letbox b x r u`
(indeterminate scrutinee with nonempty footprint), `opn r`, `pair ra b` (blocked), `app rf ra`,
`app rf a`, `beta x s ra`. In the hypersequent reading a blocked or residual subterm is an open
component whose pending footprint is its interface; a stuck let-box is a Cut whose left premise
is an open hole (a postponed Cut).

## Functions

Linear λ (no copy, no site) plus graded functions as λs over boxes. Copies arise only at boxes
and `rep`, i.e. only at promotion / external contraction of copyable components. Known vs
unknown callees affects static name prediction (Thm 1) but not counts (types) and not the
runtime naming that Thm 6's instance splits use.

## Open design points

- Typing of `rep` (size-indexed promotion) and of residual / blocked terms (T0 first).
- Whether the communication rule needs grades on channels (Marshall–Orchard) or only on
  footprints.
- Representation of the trunk/forest pruning in Lean (decorated trees vs `Tm` with holes).
