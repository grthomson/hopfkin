# Card 04 — The user's hunch: dissection types as a cellular cosheaf on the state complex

## Imported theorems
- Cellular (co)sheaves on regular cell complexes (Shepard 1985; Curry 2014).
- Algebraic discrete Morse theory (Sköldberg 2006; Jöllenbeck–Welker 2009; Kozlov 2005).

## Statement (definitions inline)
The cells of the state complex X_P are the pauses c = (D,I). A face of c is (D′,I′) with
D ⊆ D′ ⊆ I′ ⊆ I. Positions in D′∖D go from active to finished, and positions in I∖I′ go from active to
pending. Given types A, Z, B with maps fin: Z → B and rb: Z → A (finish, and roll back to the input),
put 𝔽(D,I) = B^D × Z^{I∖D} × A^{E∖I}, with face maps fin on D′∖D and rb on I∖I′. In a fold, fin at e may use
the results of e's predecessors, which lie in D. This is a cellular cosheaf of sets on X_P. Its total
space T_P is the cube complex whose k-cells are the elements of the k-hole part of F_P(A,Z,B). These
are the "k-cells beyond heaps" of the user's hunch. The bialgebra acts by the coaction ρ (cutting a cell
at a further cut). Positional types (α_e, ζ_e, β_e) give the labelled version verbatim.

**Claim (PROVED).** If rb is a bijection, H_*(X_P; ℚ[𝔽]) = ℚ[B^E] concentrated in degree 0. The toggle
matching of prop:toggle is an algebraic Morse matching: each matched incidence is rb_e^{-1}, an
isomorphism. The induced map from a vertex stalk B^D × A^{E∖D} to the critical cell B^E follows the gradient
path, i.e. it *runs the computation with the selector ν as scheduler*. Independence of the result from
ν is the statement that this projection is the canonical map to H_0.

## Programming side
A k-hole dissection value is a k-cell, and finishing or rolling back a hole is taking a face. When
rollback is lossless, the space of all partial computations splits into one acyclic piece per final
result. Running any scheduler is the Morse retraction onto that result.

## Why this would go beyond an identification, and why it does not
The hoped-for gain was homology detecting something about computations. But T_P with lossless rollback
is a cube complex over a set-level cosheaf. The toggle lifts to T_P directly and gives the same
contraction with no linear structure. When rb is lossy (Z = A × Progress), H_1 just counts parallel work
states with the same input and output: graph cycles, again set-level, with Künneth for ∥.

## Controls
- **C-lin.** X_{C_n} is a path, and T is a union of paths, one per result.
- **C-anti.** A product of single-task graphs, by Künneth.
- **C-N.** Same as the general case; nothing N-specific appears.
- **Shadow.** Fails: the content survives with no linear structure.

## Status
KILLED on the shadow test (see refuted.md). It still answers the hunch: the cells are the dissection
values, the complex is the total space of a cosheaf over X_P, and the algebra acting is the H-comodule
structure ρ. No imported theorem does work here.

## Kill test
Already applied: lift the toggle to T_P set-theoretically. It works, so the card dies.

## Prior art
Not searched (killed before Phase 4).
