# Card 03 — Resumption is Koszul: pauses are the syzygies of the reachability algebra

## Imported theorems
- **Beilinson–Ginzburg–Soergel 1996** (JAMS 9), Koszul duality: for a Koszul algebra A, Ext_A(A_0, A_0) ≅ A^!,
  H_A(t)·H_{A^!}(−t) = 1, and D^b(A-gr) ≃ D^b(A^!-gr) under finiteness.
- **Woodcock 1998 / Polo 1995 / Reiner–Stamate 2010**: the incidence algebra of a graded poset is Koszul
  iff every open interval is Cohen–Macaulay. Distributive lattices are shellable, hence CM.
  Citations from memory; verify which paper states the criterion.
- For incidence algebras: Ext^k(S_x, S_y) ≅ H̃^{k−2}((x,y)) (order complex of the open interval).

## Statement (definitions inline)
Let R_P be the **reachability algebra**: the ℚ-algebra with basis the nested pairs of cuts D ⊆ I
(read "I is reachable from D") and product (D,I)(I,K) = (D,K), with all other products 0. It is the
incidence algebra of J(P), and the paper's cor:quiet says its ζ-matrix inverts with support on pauses.
Grade it by |I∖D| (number of moves).

**Claim 1 (PROVED, modulo citation).** R_P is a quadratic Koszul algebra. Its generators are the single
moves (D, D∪e) with e ∈ N_D. Its relations are the commutation squares of two independent moves.
Its Koszul dual R_P^! has a ℚ-basis indexed by the **pauses** (D,I), in degree |I∖D|, with product
(D,I)·(I,K) = ±(D,K) when K∖D is an antichain and 0 otherwise. Signs: independent moves anticommute.

**Claim 2 (PROVED).** dim Ext^k_{R_P}(S_D, S_I) = 1 if (D,I) is a pause with k active positions, and 0
otherwise. Hence gl.dim R_P = width(P), the maximum number of positions that can be active at once.

**Claim 3 (PROVED).** The Koszul complex gives the minimal projective resolution of the "saved state"
module S_D:
0 → ⊕_{A⊆N_D,|A|=w_D} R(D∪A) → … → ⊕_{e∈N_D} R(D∪e) → R(D) → S_D → 0,
where R(X) is the span of the states reachable from X, and w_D = |N_D|. Its Euler characteristic
is prop:res-inv: Pref(h)·L(−h) = 1.

## Programming side
Moves generate resumption, and the only relations among moves are the independence squares. The only
relations among those relations are the cubes of pairwise independent moves, and so on: the k-th
syzygies are exactly the k-hole pauses. The homological dimension of "resuming a saved state" is the
program's width, i.e. its maximum parallelism. The Koszul dual algebra is the **algebra of synchronous
rounds**: two consecutive rounds multiply to a single round exactly when their union is still a set of
independent positions, with the fermionic sign that the paper's uniqueness theorem gives an active position
(z = −a). Claim 1 thus explains the "active = minus pending" weight as a Koszul sign rather than as a
choice.

## Why this goes beyond an identification
The numerical identities (cor:quiet, prop:res-inv) are in the paper. Koszulity adds:
- (a) *linearity* of the resolution: every syzygy is generated in the degree of its number of moves,
  so no "hidden" relations among moves exist (Claim 1);
- (b) the identification Ext = rounds algebra, an associative algebra structure on pauses that the
  paper lacks;
- (c) gl.dim = width (Claim 2);
- (d) under BGS, a derived equivalence between modules over the reachability algebra (monotone
  state-indexed data, i.e. persistence modules over the cut lattice) and graded modules over the
  rounds algebra. Whether (d) says anything programmers use is OPEN.

## Controls
- **C-lin.** J(C_n) is a chain. R is the path algebra of a linear quiver, gl.dim 1 = width. R^! has
  only degrees 0 and 1: McBride's one-hole dissections are the Ext^1 classes, and there are no higher syzygies.
- **C-anti.** J(A_n) is Boolean. R is the incidence algebra of the cube, and R^! at each vertex is an exterior
  algebra. gl.dim = n.
- **C-N.** J(N) has 8 cuts. The pauses of N have at most 2 active positions (width 2), so gl.dim R_N = 2.
  The non-pause intervals are J(C_2) = [∅,{b,d}] and others. Check: the open interval of [∅,{a,b,c}] =
  J(V^op) has μ = 0, so it is contractible and gives no Ext^3. Checked by hand via Möbius values (cor:quiet).
- **Shadow.** The Koszul property (exactness of the linear complex) is a linear statement; the set of
  pauses is its set-level shadow. Claims 1(b) and 3 survive the shadow test; Claim 2 is a set-level
  count once Claim 1 is known.

## Status
- Claim 2: PROVED. A distributive-lattice interval J(Q) has open interval contractible unless Q is an
  antichain, in which case it is a sphere S^{|Q|−2}. Contractibility follows from shellability plus
  Möbius = 0, or from the paper's toggle matching applied to the proper part.
- Claim 1: PROVED given the CM ⇒ Koszul criterion for incidence algebras. The quadratic presentation is
  checked by hand on C-lin, C-anti and C-N.
- Claim 3: PROVED (direct: for each K ⊋ D, the complex restricted to K is the Koszul complex of the
  Boolean lattice on N_D ∩ K ≠ ∅, hence exact).
- The use of (d): OPEN.
- Lean: Claim 3's exactness is elementary and mechanisable. Koszulity in general needs CM machinery,
  which is not in Mathlib.

## Kill test
- An order P whose reachability algebra has a minimal relation that is not a square (would refute
  Claim 1's quadratic presentation).
- Or Ext^k(S_D,S_I) ≠ 0 for a non-pause (D,I).

## Prior art (Phase 4; 2 standard searches)
Searched:
- incidence algebra of a distributive lattice ∧ Koszul dual / Boolean intervals / global dimension / width;
- Reiner–Stamate "Koszul incidence algebras".

Found:
- **Claim 2 is known.** Iyama–Marczinzik, "Distributive lattices and Auslander regular algebras"
  (arXiv 2009.07170, Thm 3.9): for a distributive lattice, gl.dim of the incidence algebra = order dimension
  = width of the poset of join-irreducibles. They also prove **KL is Auslander regular iff L is distributive**.
  That is a homological test for "no conflicts and no OR-dependencies", and worth a remark next to card 02.
- **The Koszul criterion** (each open interval CM) is Polo / Woodcock in the graded case and Reiner–Stamate
  (arXiv 0904.1683) in general. Polishchuk is also cited for it.
- No source computing the Koszul dual of the incidence algebra of J(P) as "the algebra of Boolean
  intervals" surfaced, but it is a routine consequence.

**Verdict: known mathematics; the programming reading is new as far as found.** Moves, squares and cubes as
syzygies; the rounds algebra; z = −a as a Koszul sign. Downgrade to a remark for the paper.
