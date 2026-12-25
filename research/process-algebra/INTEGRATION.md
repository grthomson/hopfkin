# Integration on finite orders (2026-12-24)

Not in the paper. No Lean, no independent review, novelty unknown.
Convention: down-sets on the left of Δ; x = [o]; D = L^op deletes one maximal event (a derivation for ∥);
B(P) = P ; [o].

## What the literature says
- McBride 2001 (diff.pdf, conclusions): "Neither can I offer at present any sense in which 'integration' might mean more than
  just 'differentiation backwards'."
- Clowns/Jokers (CJ.pdf): no occurrence of "integra(l/tion)"; it has division and remainder.
- ∂ for Data (2005, conclusions): quotient containers left to further work; bags are their own derivative; hopes for Taylor.
- Species: Gao, Guo, Rosenkranz, Zhang, Zhang, arXiv 2501.05540: integro-differential rings on virtual set species and
  linear species (integral with fundamental theorem and by parts). Abstract and introduction read only. No coproduct found there.

## 1. Cocycle implies fundamental theorem. PROVED
If I raises degree by 1, I(1) = x and ΔI = I⊗1 + (id⊗I)Δ, then DI = id: apply id⊗δ, δ = indicator of x; δ(I(Q)) ≠ 0 only for Q = 1.
B is such an I.

## 2. By parts: I(P)∥I(Q) = I(P∥I(Q)) + I(I(P)∥Q)
- B satisfies it after passing to counted logs (right-recursive shuffle), not on H: P = Q = 1 gives A2 − 2C2 ≠ 0. The defect is always
  in ker D.
- Any I with I(1) = x and by parts has I(x) = ½A2. So no operation with coefficients in ℕ satisfies it. PROVED.
- Over ℚ an I with cocycle + by parts + I(1) = x EXISTS. Proof from cited theorems: (Δ, ;) is a connected unital infinitesimal
  bialgebra (cuts of P;Q meet in one cut), so H is cofree (Loday–Ronco). Its graded dual is U(g), free as an algebra, so g is a free Lie
  algebra (char 0) and H ≅ shuffle algebra on a space V of primitives, with x ∈ V. Let I append x.
  CODE-CHECKED: check_integral.py solves the linear system for I on orders with ≤ 3 events; 0, 2, 21 free parameters.
  So I is not unique: a choice, unlike B. One solution has I(C2) = ½ x;A2.

## 3. Typed version. PROVED (easy)
Let ∂_last sum over holes at a MAXIMAL position. Then ∂_last X^{P;1} ≅ X^P with a canonical iso, for every container with ordered shapes.
For McBride's ∂, X itself has no antiderivative among polynomial functors: the coefficient of X in ∂G is 2g_2. Order removes the
symmetry that causes the factor 2; the alternative is a quotient X²/2.

## 4. Use: recursive processes are integral equations. PROVED
Prefix [a];− is the mirror integral, for L_a = perform one a. A BPP X = Σ c [a];α solves the system L_a X = p_a(X) with
constant term 0; unfolding is Picard iteration. On logs every solution is this one. On H, solutions are not unique (constants of
integration, i.e. ker of all L_a), and the choice of [a];− picks the causal forests.

## 5. Whole-number version: causal logs
A causal log is (P, l): a finite order with a chosen linear extension; equivalently a sequence of events, each with the down-set A of
its predecessors. Product: all shuffles. Coproduct: cut the log at each prefix. u_A appends an event with predecessors A; D removes the
last event. Then, with coefficients in ℕ,
- D u_A = id, D is a derivation, and each log is u_{A_n}…u_{A_1}(1) in exactly one way;
- u_A(l) · u_B(m) = u_A(l · u_B(m)) + u_B(u_A(l) · m);
- Δ u_A(l) = u_A(l) ⊗ 1 + Σ_{l = k k'} k ⊗ u_{A∖k}(k').
P ↦ Σ_l (P,l) is an injective map of bialgebras H → causal logs. It sends L^op to D. Forgetting the A's gives plain logs.
PROOFS: by hand, short (the last event of a shuffle comes from one side; a prefix cut contains the last event or not). CODE-CHECKED for
all causal logs with ≤ 4 events: check_causal_logs.py. Typed form of u_A: Proposition 6.3 (prop:grow).
The algebra should be the Hadamard product P × L* of Aguiar–Mahajan passed to a Fock functor (not checked against the book).
Related, to read before any claim: Foissy–Unterberger arXiv 1004.5208 (ordered forests, iterated integrals), Malvenuto–Reutenauer
special posets, arXiv 2310.17547 (poset growth models).

## Moving holes: an integral for McBride's own derivative

Status: PROVED by hand; no Lean. `check_moving_hole.py` checks small cases
(BOUNDED-EVIDENCE). No novelty claim. Not in the paper.

**Recovering F.** Plugging X x dF -> F hits every nonconstant element of F
once for each choice of focus. So the nonconstant part of F is (X x dF)
modulo moving the hole.

**Integrating H = Sum_s X^(Q_s)** (finite Q_s). Suppose the hole can be moved
to any position, moves compose, and moves can be undone. That is a groupoid
whose objects are the shapes s, with the arrows out of s in bijection with
Q_s + {hole}, the hole itself being the identity. Then

    G = Sum over components of X^(arrows out of s) / Aut(s)

has dG = H. Reason: Aut(s) acts freely on arrows out of s; its orbits are the
objects of the component, and the positions left at each object t are the
non-identity arrows out of t, i.e. Q_t.
If no nontrivial move returns to its own shape, G is an ordinary container.
Otherwise it is a quotient container.

Examples: 2X -> X^2; X -> unordered pairs; X^n -> necklaces X^(n+1)/C_(n+1);
lists -> cycles. The last two exist for every finitary H, by rotating the hole.
The choice of moves is not unique, so neither is the integral.

**Orders.** Take a finite order with a marked event, and let I forget the mark.
A down-set has the mark either in the past or in the future, so

    Delta I = (I x id) (cuts with mark in past) + (id x I) (cuts with mark in future).

If the marked event is last, the mark is in the past only for the full
down-set, and this is the cocycle law Delta B+ = B+ x 1 + (id x B+) Delta.
So B+ is the case where the hole is fixed in last place. I is defined on
marked orders; it is not an operator on H.

**Known.** Antiderivatives of containers: Gylterud, reported in Altenkirch's
Lyon 2014 slides (every analytic container has one, using higher inductive
types; X^n and List have none among ordinary containers; List integrates to
cycles; Sattler: the n-cycle has one iff a field of size n+1 exists).
Moving the focus as a comonad: Ahman, Chapman, Uustalu, section 4.5.
Joram and Veltri (2512.17484) raise antiderivatives and treat bags.

**Update, 24 December 2026.** Now in the paper as Section 4.4 (`sections/moving.tex`), with two definitions
of our own: a *placement* (where the hole may go in each order, stable under cuts) and a *movable hole*
(a groupoid on shapes). MECHANIZED: d(int H) = H and naturality, `Hopfkin/Dissect/MovingHole.lean`.
Paper proofs only: Prop 4.5 and the converse in Prop 4.7. The antipode is not used.
Typed version for sequent calculi, where the rules restrict the placement: CONJECTURED.

After review the type half was cut to one paragraph of Section 4.4: it is mostly known (Gylterud; Ahman and Uustalu 2016)
and does not use cuts. Prop 4.5 above is now Prop 4.4 (`prop:moving`).

**Update, later on 24 December 2026.** Section 4.4 was rewritten. Placements and the general integral over a placement are no longer in
the paper; they are kept in `CLAVIER-VARGAS.md`, Part 2, for the proof theory paper. The proposition is now Prop 4.3 (`prop:moving`):
B+ is undone by deleting a maximal event, and by parts forces I(x) = ½A2.
