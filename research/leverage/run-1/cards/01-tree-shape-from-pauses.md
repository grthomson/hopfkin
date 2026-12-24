# Card 01 — The pause polynomial determines a tree-shaped computation

## Imported theorems
- **Gordon–McMahon 1989** (Proc. AMS 107(2), 287–298; verified by search): the greedoid Tutte polynomial of the branching greedoid
  of a rooted arborescence determines the arborescence up to isomorphism.
- **Aguiar–Bergeron–Sottile 2006** (universality of QSym), used for the reverse direction.
- Target of the reverse direction: **Hasebe–Tsujie 2017** (J. Algebraic Combin.), "order quasisymmetric
  functions distinguish rooted trees".

## Statement (definitions inline)
For a finite order P on E (n = |E|) the **pause polynomial** is
f_P(a,z,b) = Σ_{pauses (D,I)} b^{|D|} z^{|I∖D|} a^{|E∖I|} = Σ_{D∈J(P)} b^{|D|}(a+z)^{|N_D|}a^{n−|D|−|N_D|},
with N_D = min(P∖D) the enabled positions. It is the paper's (χ_b ⋆ p_z ⋆ χ_a)(P) and equals
a^n G_P(b/a, 1+z/b) for Haiman's G_P(q,x) = Σ_{I∈J(P)} q^{|I|}x^{|max I|}.

A **rooted tree computation** is a finite rooted tree t read as an order with the root maximal
(each node needs its children's results): the image of the Connes–Kreimer tree under the paper's
universal map H_CK → H.

**Claim A (PROVED modulo the cited theorem).** If t, t′ are rooted trees with f_t = f_{t′}, then t ≅ t′.

**Claim B (PROVED).** f_P is obtained from Gessel's P-partition function K_P (weak, natural labelling)
by a fixed linear functional on QSym. Hence Claim A implies Hasebe–Tsujie: K_t distinguishes rooted trees.

**Claim C (CONJECTURED; BOUNDED-EVIDENCE n ≤ 5).** f_P is injective on series-parallel orders
(this would cover every fold order K_t, which is series-parallel).

## Programming side
Fix a tree-shaped reduction, such as a fold over a rose tree in which every node is one task. Count its
concurrent dissections by how many positions are finished, active and pending. That table of counts,
or equivalently the polynomial functor F_t(A,Z,B) up to natural isomorphism, already determines the
tree. Two different tree shapes always have different concurrent dissection types, even though they
can have the same number of runs, the same order polynomial or the same one-hole counts. Off trees this fails
(control C-N): the N-shaped program has exactly the same concurrent dissection counts as a
three-step pipeline running beside an independent task.

## Why this goes beyond an identification
Step zero is "f_P is the greedoid Tutte polynomial of the order antimatroid". Proof: for the branching
greedoid of t, feasible sets are the root-containing subtrees, i.e. pending sets E∖D with D ∌ root; the
kernel of a set X is unique because the family is union-closed; X = F ∪ Y with Y avoiding F and its
feasible extensions Γ(F) = max(D). Hence
Σ_X s^{r(E)−r(X)} w^{|X|−r(X)} = Σ_{D∈J(t), root∉D} s^{|D|}(1+w)^{|D|−|max D|},
which is G_t with its top term b^n removed. The work is done by Gordon–McMahon's injectivity
theorem, which no direct argument in the project gives. The bialgebra then turns it into a statement
about K_P (Claim B): f is the convolution χ_b ⋆ (χ_{−z}∘S) ⋆ χ_a. Since the ABS morphism Ψ: H → QSym
is a Hopf map with ζ_Q∘Ψ = ζ, each factor is φ′∘Ψ for a character φ′ of QSym, and convolution commutes with Ψ.
So K_P determines f_P. The antipode and convolution are used essentially in Claim B.

## Controls
- **C-lin.** Chains are paths. f_{C_n} = Σ_k b^k a^{n−k} + z Σ_k b^k a^{n−1−k}; the z-linear part is McBride's
  one-hole dissection count. Distinct n give distinct f (trivial).
- **C-anti.** f_{A_n} = (a+z+b)^n. The antichain is a forest of n roots; f is multiplicative under ∥.
- **C-N.** Checked: f_N = f_{C_3 ∥ C_1}. This is the only collision among the 16 orders of size 4, so the
  tree (or series-parallel) restriction is necessary. At n = 5 there are 9 collision classes. Each
  contains exactly one series-parallel order, and one class pairs a tree with a non-series-parallel order.
  So f distinguishes trees among trees, not trees among all orders.
- **Shadow.** Claim A is a statement about a counting invariant. It is imported, and the import is a
  genuine injectivity theorem. Claim B uses the antipode and convolution, which are linear structure.

## Status
- Identification f_t ↔ greedoid polynomial: PROVED (above, by hand).
- Claim A: PROVED given Gordon–McMahon's theorem. The exact statement must be checked against the PDF:
  in particular the variables, and whether it is for arborescences counted by edges.
- Claim B: PROVED (ABS universality and the antipode commuting with Ψ).
- Claim C: CONJECTURED. CODE-CHECKED for all orders with n ≤ 5 (`checks/check_f.py`: all collisions
  pair a series-parallel order with non-series-parallel ones). A proof would induct on the series-parallel
  decomposition using f_{P∥Q} = f_P f_Q and f_{P;Q} = a^{|Q|}f_P + b^{|P|}f_Q − b^{|P|}a^{|Q|} (proved by
  hand: no pause of P;Q has active positions on both sides).
- Lean: the identification and Claim B's "K determines f" are mechanisable. Claim A needs GM.

## Kill test
- Two non-isomorphic rooted trees with equal f (refutes A, or shows GM was misread).
- Two non-isomorphic series-parallel orders with equal f (refutes C). The first place to look is n = 6,
  outside this run's size limit.

## Prior art (Phase 4; 7 standard searches)
Searched:
- GM's title;
- "Hasebe Tsujie order quasisymmetric";
- greedoid Tutte ∧ order quasisymmetric/P-partition;
- McNamara "distinguishing trees" ∧ greedoid;
- Misanantenaina–Wagner;
- "Haiman down-set polynomial distinguishes";
- the megagreedoid Hopf monoid.

Found:
- **GM 1989 verified**: Proc. AMS 107(2) 287–298. Rooted arborescences with equal greedoid polynomial are
  isomorphic. The result is restated in arXiv 2309.04537.
- **Hasebe–Tsujie 2017** (J. Algebraic Combin. 46, 499–515) verified: weak and strict order QSym functions
  distinguish rooted trees. They also prove it for {N, ⋊⋉}-free posets.
- **Liu–Weselcouch** (FPSAC 2018, in project refs): the P-partition generating function distinguishes
  series-parallel posets. Claim C would be the corresponding statement for the much weaker invariant f.
- **Related tree-distinguishing polynomials**: Liu's bivariate cutset polynomial and
  Misanantenaina–Wagner's trivariate extension (arXiv 1803.09623, Trans. Comb. 2022), which is a sum over
  maximal antichains. These are different from f: they count cutsets, f counts down-sets by (size, enabled).
- **White**, Hopf monoid of megagreedoids (arXiv 1802.04386): a quasisymmetric invariant of greedoids
  generalising Gessel's K_P, with the poset greedoid r(S) = max ideal in S. Not seen to mention the Tutte
  specialisation.

Not found: any statement that the greedoid polynomial of the order antimatroid is Haiman's down-set
polynomial (i.e. the pause polynomial), or that GM implies Hasebe–Tsujie.

**Verdict: partly known.** Claim A is GM's theorem, restated. The identification f = greedoid polynomial,
Claim B (GM ⇒ HT via ABS) and Claim C (f distinguishes series-parallel orders) were not found.
*Caveat:* White's megagreedoid paper should be read before claiming Claim B.

## Follow-up checks (2026-12-23; the user authorised sizes beyond the brief's n ≤ 5)
Scripts: `checks/check_psi.py`, with output in `checks/check_psi_output.txt` and `checks/check_31free_output.txt`.
Arithmetic is exact. The enumeration reproduces the poset counts 1, 1, 2, 5, 16, 63, 318, 2045.

**Classes**
- **Claim C, series-parallel (N-free).** No f-collision among SP orders for n ≤ 10 (33958 orders at
  n = 10). The orders were generated from series/parallel terms using the product and ordinal-sum laws,
  and cross-checked against the full enumeration for n ≤ 7. CODE-CHECKED; still CONJECTURED.
- **Claim D (new), semiorders ({2+2, 3+1}-free).** No f-collision among semiorders for n ≤ 9 (4862
  orders). They were generated as natural unit interval orders, one per Dyck path, which matches the
  enumeration for n ≤ 7. CODE-CHECKED; CONJECTURED.
  - The 4-element collision pairs N, which is a semiorder but not SP, with 3+1, which is SP but not a
    semiorder.
  - Excluding 3+1 alone is not enough: there is a collision at n = 6, between two orders that contain 2+2.
  - Interval orders (2+2-free) are not enough either: N and 3+1 are both interval orders, and there
    are 227 collision classes at n = 7.
- **All orders.** 498 f-collision classes at n = 7, and 210 of them contain no SP order. So "every
  pause table is the table of some fork–join program" is false.
- **Forests.** No collisions for n ≤ 7, which is consistent with Gordon–McMahon.

**The compositional lift Psi_f** (f on every layer of every chain of cuts; it determines f and K_P)
- It is not complete. There is exactly one collision for n ≤ 7, at n = 7:
  {0<2,1<3,1<4,0<5,1<5,2<5,0<6,1<6,3<6,4<6} vs {0<2,1<3,1<4,0<5,1<5,3<5,0<6,1<6,2<6,4<6}.
  These have 8 and 7 cover relations respectively.
- This pair is also the only K_P-collision for n ≤ 7. For n ≤ 7, the classes of the two-factor term
  (f ⊗ f)Δ, of K_P and of Psi_f all coincide.
- So as a test of orders, the lift adds nothing over K_P in this range.
- No K_P-collision occurs within SP orders or within forests, consistent with Liu–Weselcouch and
  Hasebe–Tsujie.

**Proof attempt for Claim C:** see `../sp-injectivity.md`.
- PROVED: Claim C reduces to one irreducibility lemma, and the lemma holds for parallel branches with a
  single entry or a single exit (Eisenstein). That class includes rooted forests, so Claim A gets a
  short proof of its own.
- The lemma is certified exactly for all connected SP orders with n ≤ 10.
- The lemma in general is OPEN.
