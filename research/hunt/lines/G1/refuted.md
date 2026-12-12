# G1 refuted

R1. "All of sum, ∥, ;, B₊, ∘, subst, growth follow from the classifier plus GL alone."
  - Sum law: no proof step. σ(p+q) is a coproduct over shapes (positions depend on the shape),
    not Hom out of a glued order; the classifier gives it only trivially, shape by shape.
  - subst: GL handles (↓e,{e}) and ({e},↑e) but the cross pairs between conc(e) and ↓e / ↑e are not
    complete pairs (e.g. C-N: 0<1, 2<1, 2<3, focus 3: ↓3={2}, conc={0,1}; 2<1 is a non-complete
    cross pair). Needs the absorbing-ends fact E as a second ingredient.

R2. "The class-graded vector N_P(cls, #active) determines the status matrix M_P (lo, hi, #active)."
  Refuted: `python research/hunt/lines/G1/r2.py` -> 5 of 16 class-vectors (posets n<=4) occur with
  more than one M. (The class vector is still closed under ;, ∥, ∘ by GL; M is finer.)

R3. "GL holds for empty blocks."
  Refuted: Y = ∅ makes the left side vacuous, but cls of the empty block is d, so for X all pending
  ok3(p, d) = false. This is the same failure as `sub_needs_nonempty` / `Lattice.min_comp`.
