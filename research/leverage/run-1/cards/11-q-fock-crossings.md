# Card 11 — What q measures: q-Fock functors and McBride's left-to-right order

## Imported theorems
- **Aguiar–Mahajan 2010**, q-deformed Fock functors K_q (bilax monoidal for every q), applied to the Hopf
  monoid of posets in species. Down-set coproduct: Δ_{S,T}(p) = p|_S ⊗ p|_T if S is a down-set.

## Statement (definitions inline)
Labels are the positions of a container in its left-to-right order L (McBride's spatial order). K_q
weights the decomposition E = S ⊔ T by q^{inv_L(S,T)}, where inv_L(S,T) counts pairs s ∈ S, t ∈ T with t
left of s. For a pause (D, I∖D, E∖I), the iterated version is q^{inv(D,act)+inv(D,pend)+inv(act,pend)}: q counts
**crossings**, i.e. finished-or-active positions lying to the right of active-or-pending ones.
- At q = 0 only pauses with D and I both L-prefixes survive. This is McBride's "clowns left, jokers right",
  with a block of consecutive holes.
- At q = 1 it is the paper's concurrent dissection.

**Claim tested.** A q-remainder identity f^L_P(q; a,−a,b) = b^n.

**Result (PROVED by computation by hand).** It fails. For A_2 with L = (1,2):
f = b² + (1+q)bz + (1+q)ab + z² + (1+q)az + a², and at z = −a this gives b² + (1−q)a².
The toggle does not preserve crossings. Making z q-commute with a so that the q-binomial theorem
applies is inconsistent with z = −a unless q = 1.

## Programming side
q measures how far a concurrent pause is from a McBride left-to-right dissection. q = 0 recovers
McBride's dissection exactly, for any causal order compatible with L. The bilax property of K_q only
says crossings add under concatenation of containers: the pending part of the left container crosses
the finished part of the right container. That is a set-level count.

## Controls
- **C-lin** (L = P): every pause has 0 crossings, so the q-deformation is trivial on McBride's case.
- **C-anti.** q-multinomials Σ [n; k_1,k_2,k_3]_q b^{k_1}z^{k_2}a^{k_3}; the remainder fails for n ≥ 2.
- **C-N.** Depends on L; not computed.
- **Shadow.** Crossings are additive; set-level.

## Status
**KILLED** (remainder fails; bilaxity set-level). It answers the brief's question: q counts clown/joker
crossings relative to the container order, and q = 0 is McBride. This is consistent with hunt card M2-1:
keyed vs autoconcurrent is not full vs bosonic.

## Kill test
Applied (A_2).

## Prior art
Not searched (killed).
