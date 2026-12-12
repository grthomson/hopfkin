# M5 refuted / unsupported conjectures

1. **Cell with its active positions as foci is a zipper-style comonad (positions = events, focus =
   one active position).** Refuted, because extract needs one canonical position. A cell with
   ≥ 2 active positions (e.g. I∥I with both active) has no canonical one, and with 0 active
   positions there is no focus at all. The fix that survives is card-1: positions = states.

2. **Graded comonad graded by the number of active positions (W_k with δ: W_{k+l} → W_k W_l).**
   Unsupported, because no natural δ exists. ⊕ does not add active counts: c⊕c' has active(c'),
   not active(c) ∪ active(c'). The A-indexed (indexed, not graded) container is the structure
   that holds.

3. **M5(b): effectful fill-and-resume is a graded monad, and resumption is a monad morphism
   compatible with Δ.** Not established. The only content found is that resume_effectful
   factors the filled run as partial run then resume, in the writer monad over Mazurkiewicz
   traces (lp ++ lr ~ lf). That is a restatement of `resume_effectful`, so it dies on C-trivial.
   The step "lp is a downset of the pomset of lf, so (lp, lr) is a term of Δ" is only in the
   docstring. There is no Lean lemma for it. Not pursued.

4. **resumable ⇔ the residual-value field D ↦ ⟦P∖D⟧ is a coKleisli map / coalgebra of the (F)
   comonad.** Unsupported. No proof step connects split(⟦P⟧) to the comonad structure. The
   coalgebras of (F) are copresheaves on the progress order, and nothing forces split to factor
   through them. Not tested.

5. **Directed containers cannot express ∥ (spec Containers.lean (d), as a general claim).**
   Refuted in scope. It holds for positions = events, but with positions = configurations or
   cells, (F) is a directed container and ∥ is the product (dc_check, 0 failures on n ≤ 5).
