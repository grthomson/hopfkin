# S2 derivations: run series of the Cell machine, and its kernel

## Definitions
- Posets: finite strict orders, one label, up to iso unless "labelled". V = Q{posets}.
- Bialgebra on V (P17): product P·Q = P∥Q (disjoint union); coproduct
  Δ P = Σ_{D ∈ Config P} P|D ⊗ P|Dᶜ (down-set, complementary up-set). Connected graded by |P|.
- Cell machine (Machine.lean, Cell P): states = Cell P; moves = start a pending x whose
  predecessors are all done, terminate an active x. Complete run: from all-pending to all-done.
- Pointer ST word of a run: '+' for a start, k for terminating the k-th started slot (k ≥ 0).
  W = Q{pointer words}; product = shuffle with renumbering of the second factor's slots
  (slot numbers re-assigned in start order); coproduct = deconcatenation at *balanced* prefixes
  (every slot started in the prefix is terminated in it), suffix renumbered from 0.
- Run series Φ(P) = Σ_{complete runs r of P} word(r) ∈ W.
- I_w: the interval order on slots of w: i <_w j iff slot i terminates before slot j starts.
- R_{2+2} = span of P − P[a<d] − P[c<b] + P[a<d,c<b] over induced 2+2's (a<b, c<d, no other
  relations among a,b,c,d) in a poset P; P[..] = transitive closure of P plus the new pairs.

## Lemma 1 (coefficients). coeff_w Φ(P) = ext(P, I_w) = #{bijections φ: P → slots(w), x<y ⇒ φx <_w φy}.
Proof. A run with word w is the same as the choice φ(x) = "slot in which x is started". The
start of y is legal iff every predecessor x is done, i.e. slot φx terminated before slot φy
starts, i.e. φx <_w φy. Terminations are dictated by w. Bijection runs-with-word-w ↔ such φ. □
Check runs.py (1): 24 posets n≤4, mismatches 0.

## Theorem A (bialgebra morphism). Φ: V → W preserves ∥ ↦ shuffle and Δ ↦ balanced deconcatenation.
- ∥: a run of P∥Q is an interleaving of a run of P and a run of Q (cellParT: Cell(P∥Q) ≃ Cell P × Cell Q,
  moves componentwise); slots renumbered by start order. □
- Δ: pairs (run r of P, balanced cut of word(r)) ↔ triples (D ∈ Config P, run of P|D, run of P|Dᶜ).
  At a balanced cut nothing is active, the done set D is down-closed (Cell condition), so the run
  splits; conversely a run of P|D followed by a run of P|Dᶜ is a run of P (predecessors of x ∈ Dᶜ
  lie in D, done, or in Dᶜ, handled by the second run). Empty cut ↔ D = ∅. □
- Also Φ(P;Q) = Φ(P)·shift(Φ(Q)) (concatenation): every element of P is below every element of Q.
Checks runs.py (2) coalgebra: 24 posets n≤4, failures 0; (3) shuffle: 19 pairs |P|+|Q|≤4, failures 0.

## Lemma 2 (straightening identity). For any finite set S of maps α→β, K with the interval axiom
K x y ∧ K z w → K x w ∨ K z y, and P a b, P c d:
#Pres(P) + #Pres(P+ad+cb) = #Pres(P+ad) + #Pres(P+cb)   (inclusion–exclusion on the two disjuncts).
MECHANISED: `S2.straighten22` in Straighten.lean (also `straighten12` for the weak-order axiom
K x y → K x z ∨ K z y). Remaining step (written, not in Lean): with S = bijections onto an
interval order I_w, preserving a relation into a transitive K = preserving its transitive closure,
so the identity is ext(P,I_w) − ext(P[a<d],I_w) − ext(P[c<b],I_w) + ext(P[a<d,c<b],I_w) = 0.
P[a<d], P[c<b], P[a<d,c<b] are acyclic: a cycle would need d ≤_P a, b ≤_P c, d ≤_P c or b ≤_P a,
each contradicting a<b, c<d incomparable pairs. Hence R_{2+2} ⊆ ker Φ.

## Theorem B (kernel). ker Φ = R_{2+2}; {Φ(K) : K interval order} is a basis of Φ(V).
Proof. (i) R ⊆ ker: Lemma 2. (ii) Straightening: if P has an induced 2+2, then
P ≡ P[a<d] + P[c<b] − P[a<d,c<b] mod R, each with strictly more comparable pairs; induction on
the number of incomparable pairs ends at 2+2-free orders = interval orders (Fishburn). So
V = span(interval orders) + R. (iii) Triangularity: every interval order K is I_w for some w
(interval representation with distinct endpoints, read left to right). ext(K, K') ≠ 0 forces K
isomorphic to a subrelation of K' on the same ground set, so |<_K| ≤ |<_K'| with equality only if
K ≅ K'; ext(K,K) = |Aut K| > 0. So (Φ(K))_K, read on columns w_{K'}, is triangular with nonzero
diagonal: injective on span(interval orders). With (ii), ker Φ ⊆ R. □  Same proof, labelled.
Corollaries. R_{2+2} is a bi-ideal (ideal: (rel)∥X is a 2+2 relation; coideal: kernel of the
coalgebra map Φ). Quotient bialgebra V/R has basis the interval orders; its coproduct is the
P17 configuration coproduct itself (down/up restrictions of an interval order are interval);
its product is ∥ followed by 2+2 straightening. Φ embeds V/R in W.
Analogues (same proof): steps observation (weak-order columns) has kernel R_{1+2}, basis weak
orders (Lemma straighten12); letters (chains) has kernel R_{1+1}, image 1-dimensional per n.
Checks observe.py: n=4 ker dim 1 = 16 − 15 interval; n=5 ker dim 10 = 63 − 53; runs2.py (7):
n=5 28 instances of 2+2 relations, all in kernel, span dim 10 = ker dim. weak rank 8 (n=4),
16 (n=5) = #weak orders; chain rank 1. 

## Conjecture C (SP). Φ is injective on span(SP posets), i.e. span(SP) ∩ R_{2+2} = 0.
Checked: observe.py unlabelled n≤5 (SP 48 rows, rank 48); labelled4.py labelled n≤4 (195/195);
runs2.py two labels n≤4 (176/176); forests ⊂ SP n≤5 (20/20). No proof. Possible route:
Heyneman–Radford (a coalgebra map from a connected coalgebra is injective iff injective on
primitives); prims.py: Prim(span SP_n) dims 1,2,6,18 (n=2..5), ST rank on them full. Not proved.

## Controls data
C-auto (runs2.py 5): ST multisets differ (478 words only in the first); also 90 vs 60 linear
extensions, so letters already separate by total count; step-type *sets* equal.
n=4 kernel vector: (2+2) − 2·N + (bowtie {0<1,0<2,3<1,3<2}); 2+2 and bowtie SP, N not.

## Lean
Straighten.lean: `lake env lean` result recorded in working.md.
