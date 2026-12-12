# G2-1 review: prior art

Mode: prior-art. Sources: `statement.md`, and the S2S8 `statement.md` and `reproof.md`. Project files
were read only at grep-selected lines: `Hopfkin/Dissect/Status.lean`, `StatusGood.lean`,
`Classifier.lean` and `StatusMatrix.lean` (headers and declarations), `specs/P17-dissection.md`,
`specs/P17-exploration.md` (C1, C2) and `paper/P17-theorems.md`. Nothing under `research/hunt/lines/`
and no other review was read. There was no web access, so every citation below is from memory and is
marked **[exact]** (sure of the result as stated) or **[general]** (sure of the general content only).
No theorem numbers are given.

## Verdict

**Weakened.** Items 1 to 3 are known or routine. Item 4's semiorder rung is the only content that may
be new: it follows from the S2S8 Part II(B) proof with Scott–Suppes put in place of Fishburn.

| part | verdict | prior-art status |
|---|---|---|
| 1 Good = FIFO | stands after one fix (see below) | Easy corollary of the classical "proper = unit = semiorder" representation, restricted to relations on a chain. Equivalent to the Hessenberg-function / natural-unit-interval-order correspondence. The Catalan(m+1) count is a standard Catalan family and is already in the project. Only the name "FIFO" is new. |
| 2 Convolution = ordinal sum of targets | stands | Folklore. It is the coproduct compatibility of hom-count / P-partition characters, e.g. ζ^{*m} = the order polynomial. |
| 3 One matrix law | stands | Routine. It is the existing `glue_good` / `Mx_seq` / `Mx_par` argument, indexed by (min start, max finish) instead of (earliest, latest) status. I know no literature source, and none is needed. |
| 4a common good kernel = R_{2+2}+R_{3+1}, basis = semiorders | stands (BOUNDED-EVIDENCE for the rank, written argument below) | The ingredients are classical, and the method is S2S8(B). I do not know the quotient bialgebra on semiorders from the literature. Its novelty is **unverified**, not refuted. |
| 4b common window kernel = R_{2+2} | stands | This is S2S8 Part II(B) restated: Fishburn plus the coefficient formula ext(P, I_w). Nothing new. |
| 4c "Φ = squarefree part of χ_{Int_{2n}}" | **wrong as worded**. Weakened to "Φ = the part supported on monomials whose 2n endpoints are pairwise distinct" | After the fix it is S2S8 (A)(i). |
| 4d "ST words need pointers exactly when completion is not FIFO" | stands as a reading | Split traces vs ST traces is classical concurrency theory. I know no source for the semiorder/FIFO specialisation. |

## Item 1: Good = FIFO

**Mathematics.** Good R (R ⊆ ≤ and an up-set of intervals) is given by a threshold
φ(s) = min{t : R(s,t)}. Here φ is nondecreasing, φ(s) ≥ s, and R(s,t) ⟺ t ≥ φ(s). Every good R is:
- *Ferrers*: aRb and cRd ⇒ aRd or cRb;
- *semitransitive*: aRb and bRc ⇒ aRd or dRc, for every d;
- transitive.

These are exactly the axioms of a semiorder. They are also the properties used in the 4a argument
below. The new feature is that R may be reflexive at a point s, exactly when φ(s) = s (an "instant").
- **Proper-interval representation.** A semiorder is realised by a family of intervals in which none
  properly contains another, i.e. FIFO. Such a family can be chosen with unit length.
- **Root-poset reading.** Up-sets of the intervals [s,t] of an m-chain under containment are the upper
  order ideals of the type-A_m positive root poset.
- **Count.** Such φ are Hessenberg-type functions, and there are Catalan(m+1) of them. Dropping the
  instants (φ(s) > s) leaves exactly the natural unit interval orders on m points, Catalan(m) of them.

**Literature.**
- Luce 1956, *Econometrica*: semiorders introduced. **[exact]**
- Scott & Suppes 1958, *J. Symbolic Logic*, "Foundational aspects of theories of measurement": every
  finite semiorder has a unit-interval (threshold) representation. **[exact]**
- Roberts 1969, "Indifference graphs": proper interval graphs = unit interval graphs. Bogart & West
  1999, *Discrete Math.*, "A short proof that 'proper = unit'". Fishburn 1985, *Interval Orders and
  Interval Graphs* (Wiley), monograph treatment. **[general]**
- Wiener 1914, "A contribution to the theory of relative position": the window reading itself, i.e.
  events as time intervals with "s wholly precedes t". This is the historical origin of interval
  orders, as discussed in Fishburn & Monjardet 1992, *J. Math. Psych.*, "Norbert Wiener on the theory of
  measurement". **[general]**
- Allen 1983, *CACM*: R(s,t) = "s before-or-meets t" in the interval algebra. **[general]**
- Ferrers relations / biorders, and the trace characterisation of semiorders (compatible left and
  right traces), which is what "indexed in a common chain order" encodes: Doignon–Ducamp–Falmagne
  1984; Monjardet. **[general]**
- Shareshian & Wachs 2016, *Adv. Math.*, "Chromatic quasisymmetric functions": natural unit interval
  orders on [n] are indexed by Hessenberg-type sequences; every unit interval order is isomorphic to a
  natural one; there are C_n of them. **[general]**, sure of the content but not of the attribution
  inside the paper. Guay-Paquet 2013 (arXiv) uses the same Dyck-path indexing. **[general]**
- Upper ideals of the type-A root poset are Catalan many: Cellini–Papi 2000 (ad-nilpotent ideals),
  Stanley's *Catalan Numbers* (2015). **[general]**

**Correction needed.** The "iff" is false when two statuses carry the same instant. For s < t with
windows [p,p) and [p,p), R(t,s) holds, which violates R ⊆ ≤.

CODE-CHECKED for m ≤ 4, using integer endpoints in [0, 2m] and families indexed in (l, r) order:
- the R's of proper families that satisfy R ⊆ ≤ are exactly the good R (2, 5, 14, 42 of them);
- 5 / 161 / 5079 proper families (m = 2, 3, 4) violate R ⊆ ≤, and every violation comes from a
  coincident instant;
- with distinct instants required, there are 0 violations and equality holds.

The fix is to require distinct instants, i.e. the chain order is a linear extension of the (l, r)
order with no tied instants. Instances (configurations R = ≤ as m distinct instants, strict steps
R = <, cells) are unaffected.

**Project.** `Good`, `glue_good` and `good_of_glue` (StatusGood.lean), the Catalan(m+1) count
(`haskell/explore/Status.hs`; P17-exploration C2; P17-theorems row "matrix law holds iff R is good")
and the interval-containment up-set description are all present. A grep for semiorder / FIFO /
unit interval / proper interval / 3+1 over the repository matched only under `research/hunt/lines/`
(not read) and other reviews (not read). So the window/FIFO reading is **not** already in Hopfkin,
specs or paper. "At most one active is not a status structure" is already in P17-exploration C2.
Item 1 explains that note in window terms; it is not new information.

## Item 2: convolution = running one schedule after another

The states of P in W₁·W₂ correspond to triples (down-set D = f⁻¹(W₁), state of P|D, state of P|Dᶜ).
This is the standard proof of the following facts:
- Ω(P, m+n) = Σ_D Ω(P|D, m)·Ω(P|Dᶜ, n) for the order polynomial Ω (Stanley 1972 Memoir; *EC1*
  chapter on P-partitions); **[general]**
- the weak/strict P-partition generating functions (Gessel 1984) are compatible with the down-set
  coproduct; **[general]**
- in the ABS framework (Aguiar–Bergeron–Sottile 2006, *Compositio*), ζ^{*m} is the principal
  specialisation of the canonical map to QSym. **[general]**

"Convolution of hom-count characters = hom-count into the ordinal sum of the targets" is folklore. The
card's C-prior row says the same, and I agree.

The y-weighted version adds nothing. For W = m distinct instants, χ_W(P) is the weak P-partition
generating function in m variables. For m non-self-allowed windows in a chain, it is the strict one.
The identifications |Config| = ζ*ζ, cells = ζ*α_x*ζ and the McBride grade-1 link are project-internal
(Config/Cell already mechanised as `configHom` / `cellHom`). They are not new mathematics.

## Item 3: one matrix law

Indexing by (min l, max r) makes the gluing condition "max r of P ≤ min l of Q" exact, and the glued
indices are (L_P, U_Q), because l ≤ r within each window. This is the existing `glue_good` / `hom_seq`
/ `glue_iff` argument with endpoint coordinates in place of statuses. For proper families the two
indexings coincide, which is why `good_of_glue` forces FIFO. Disjoint union gives the min–max
convolution for every R, already noted in P17-exploration C2(ii) and `Mx_par`. This is a
transfer-matrix construction. I know no specific source, and it is not a candidate for novelty.

## Item 4: kernels

**4a.** The written argument checks out:
- **Kernel contains the relations.** Good R is transitive, so f is a state of P[a<d] iff f is a state
  of P and R(fa, fd). Inclusion–exclusion then kills:
  - a 2+2 generator, by the Ferrers property;
  - a 3+1 generator P − P[a<d] − P[d<c] + P[a<d, d<c] (a<b<c, d isolated from them), by
    semitransitivity.
- **Kernel is no larger.** By Scott–Suppes, every semiorder S is realised by a proper family with
  distinct non-degenerate endpoints. The squarefree coefficient of Π y_w in χ_W(P) is then ext(P, S),
  and S2S8's triangularity argument applies.
- **Bi-ideal.** The coideal half follows because proper·proper is proper.

BOUNDED-EVIDENCE: rank [ext(P, S)] over all unlabelled P of size n, with S ranging over (2+2, 3+1)-free
posets, equals #semiorders = 1, 1, 2, 5, 14, 42 for n = 0..5. This is the Wine–Freund Catalan count.

Prior art for the pieces:
- Semiorders = (2+2)- and (3+1)-free: Scott–Suppes 1958. **[exact]**
- Unlabelled semiorders on n points are counted by C_n: Wine & Freund 1957, *Ann. Math. Statist.*;
  Dean & Keller 1968. **[general]**, sure of the count.
- (3+1)-free posets in the Stanley–Stembridge context: Stanley & Stembridge 1993, *JCTA*; Gasharov 1996.
  Guay-Paquet 2013 reduces (3+1)-free posets to unit interval orders by a *modular relation*.
  **[general]**
- Abreu–Nigro 2021: functions satisfying the modular law. **[general]**

This is the nearest known "linear relations with unit-interval-order basis" result. It is **not** an
instance of the card:
- it acts on chromatic symmetric functions of incomparability graphs (colour classes are chains,
  whereas here a window's fibre is an antichain);
- its relation is a three-term relation among Dyck paths, not 2+2 / 3+1 straightening in the
  (∥, down-set) bialgebra;
- it is restricted to (3+1)-free inputs.

Skandera 2001 and Skandera–Reed 2003 (total nonnegativity and (3+1)-free posets) use matrices indexed
by poset elements, not by time. They are not the matrix law. **[general]**

Féray 2015, *SIAM J. Discrete Math.*, "Cyclic inclusion–exclusion": the kernel of the P-partition map
to QSym is described by cyclic inclusion–exclusion relations. **[general]** This is the step/QSym rung
(R_{1+2} in S2S8's ladder for unlabelled posets). I did not verify whether R_{1+2} is literally a
special case of Féray's relations. The card's rung sits strictly between that rung and the ST rung:
R_{1+1} ⊇ R_{1+2} ⊇ R_{2+2}+R_{3+1} ⊇ R_{2+2}, matching linear ⊂ weak ⊂ semi ⊂ interval orders.

**Not found:** a bialgebra or Hopf algebra on semiorders with product ∥ + 3+1/2+2 straightening and
the configuration coproduct. Its graded dimension is Catalan. I know commutative and noncommutative
Catalan-dimension Hopf algebras (e.g. Loday–Ronco on binary trees, and Dyck-path structures in the
chromatic literature), but none that I can identify with this quotient. Novelty is **not checked
(no web)**. A literature search should cover "Hopf algebra of semiorders / unit interval orders /
natural unit interval orders" and the Fishburn/ascent-sequence Hopf algebra papers.

**4b.** This is S2S8 Part II(B) verbatim, with the window reading being Wiener's / Fishburn's interval
representation. Fishburn 1970, *J. Math. Psych.*, "Intransitive indifference with unequal
indifference intervals": interval orders = 2+2-free = interval-representable. **[exact]** Nothing new
beyond S2S8.

**4c.** As worded, it is false. For P = one point and Int₂, Φ(•) is one word, but the squarefree part
of χ_{Int₂}(•) = Σ_s y_s has one term for every window, instants included. More generally, squarefree
monomials include windows that share endpoints. The correct statement restricts to monomials whose n
windows have 2n pairwise distinct endpoints, i.e. that tile {0, …, 2n−1}. That is S2S8 (A)(i),
coefficient = ext(P, I_w).

**4d.** ST vs split semantics (van Glabbeek & Vaandrager 1987, ST-bisimulation; "The difference between
splitting in n and n+1", 1997) and the identification of ST-traces with interval orders (Vogler's
interval semiwords; Janicki–Koutny) are known. **[general]** Under FIFO completion, the k-th
termination closes the earliest open slot, so pointer-free split words determine the run, and the
observed orders are semiorders. I know no source for this specialisation. It is an easy consequence
of item 1.

## Range checked

- Project: the grep and targeted reads listed above.
- Computation (one script, scratch only, using `research/hunt/lib/posets.py` plus brute force over
  window families):
  - item 1 equivalence for m ≤ 4, endpoints in [0, 2m];
  - semiorder counts and ext-rank for n ≤ 5.
- No Lean, Lake or Haskell was run.
