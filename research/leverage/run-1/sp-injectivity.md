# The pause polynomial on series-parallel orders: proof attempt (2026-12-23)

Follows card 01, Claim C. Results:
- **Proved:** the reduction to one lemma; the lemma for parallel branches with a single entry or a single exit; and the injectivity theorem that follows, which gives a short proof of Gordon–McMahon.
- **Certified exactly by computer:** the lemma for every connected series-parallel order with n ≤ 10.
- **Open:** the lemma in general.

## Setup

P is a finite order on E with n = |E|. J(P) is the set of down-sets (cuts), and N_D = min(E∖D) is the set of positions enabled at D. Define

    g_P(q,t) = Σ_{D ∈ J(P)} q^{|D|} t^{|N_D|}  ∈ ℤ[q,t].

The pause polynomial is f_P(a,z,b) = a^n g_P(b/a, (a+z)/a), so f_P = f_{P'} if and only if g_P = g_{P'}.

- **(P1) Leading and lowest terms.** g_P is monic of degree n in q. The only cut of size n is E, and N_E = ∅. Every other term has t-degree at least 1, because D ≠ E implies N_D ≠ ∅. The coefficient of q^0 is t^{|min P|}. The total degree is n.
- **(P2) Parallel composition.** g_{P∥Q} = g_P · g_Q, since J(P∥Q) = J(P) × J(Q) and sizes and enabled sets add.
- **(P3) Sequential composition.** g_{P;Q} = g_P − q^{|P|} + q^{|P|} g_Q.
  - A cut of P;Q is either a proper cut D of P, or E_P ∪ D′ with D′ ∈ J(Q).
  - In the first case no element of Q is enabled, so N_D is the same as in P.
  - In the second case the enabled set is N_{D′}, computed in Q.

## Lemma 1: series cuts are visible in g

A **series cut** is a cut D with 0 < |D| < n such that every element of D lies below every element of E∖D.

**Claim.** For 0 < k < n, P has a series cut of size k if and only if J(P) has exactly one cut of size k, i.e. the coefficient of q^k in g_P(q,1) is 1.

**Proof.**
- *(⇒)* Suppose D is a series cut and D″ ≠ D is another cut of the same size. Then D″ contains some y ∉ D. Every element of D is below y, so D ⊆ D″, which gives |D″| > |D|. Contradiction.
- *(⇐)* Let D be the only cut of size k. Take x maximal in D and y minimal in E∖D, and suppose x ≮ y.
  - (D∖x) ∪ y is then a cut: all predecessors of y lie in D, and x is not one of them.
  - It has size k and differs from D. Contradiction.
  - So every maximal element of D is below every minimal element of E∖D, and by transitivity D is a series cut. ∎

## Lemma 2: g recovers the sequential blocks

**Series cuts are nested.**
- Let D and D′ be series cuts with |D| < |D′|, and suppose x ∈ D∖D′.
- Since |D′| > |D|, there is some y ∈ D′∖D.
- From x ∈ D and y ∉ D we get x < y. From y ∈ D′ and x ∉ D′ we get y < x. Contradiction.
- So the series cuts form a chain D_1 ⊂ … ⊂ D_{m−1}, of sizes σ_1 < … < σ_{m−1}. Set σ_0 = 0 and σ_m = n.

**The blocks.** With D_0 = ∅ and D_m = E, set S_i = D_i ∖ D_{i−1} and s_i = |S_i|.
- P = S_1;…;S_m.
- No S_i has a series cut: a series cut D″ of S_i would make D_{i−1} ∪ D″ a series cut of P of intermediate size.

**Recovering each block's polynomial.** Iterating (P3) gives

    g_P − q^n = Σ_i q^{σ_{i−1}} (g_{S_i} − q^{s_i}),

and each g_{S_i} − q^{s_i} has q-degree below s_i. So g_{S_i} is read off from the terms of g_P − q^n whose q-degree lies in [σ_{i−1}, σ_i − 1]. ∎

**For series-parallel orders.** If P is series-parallel and n ≥ 2, then P either has series cuts (it is connected, and each block is a point or disconnected) or it has none (it is disconnected).

## Lemma 3: irreducibility when a branch has a single entry or exit

**Claim.** If P has a unique minimal element or a unique maximal element, g_P is irreducible in ℚ[q,t].

**Proof, unique minimum.** Apply Eisenstein's criterion at the prime t of ℤ[t] to g_P ∈ ℤ[t][q]:
- g_P is monic;
- every lower coefficient is divisible by t, by (P1);
- the constant coefficient is t^1, which is not divisible by t².

So g_P is irreducible in ℚ(t)[q], and since it is monic, in ℚ[t][q] = ℚ[q,t].

**Proof, unique maximum.** Pass to the opposite order.
- f_{P^op}(a,z,b) = f_P(b,z,a).
- After the invertible substitution u = a + z, f_P is the homogenisation of g_P in degree n.
- a does not divide f_P, because f_P contains the term b^n.
- So g_P is irreducible exactly when f_P is, which holds exactly when g_{P^op} is.
- P^op has a unique minimum, so the first case applies. ∎

## Theorem 4: injectivity, given irreducibility of the branches

A **parallel branch** of a series-parallel order is a connected component of a disconnected sub-order in its series-parallel decomposition. These are the components of P, and recursively the branches of its blocks and components.

**Theorem.** Let 𝒞 be a class of connected series-parallel orders such that g_C is irreducible for every C ∈ 𝒞. Then g, and hence the pause polynomial, is injective up to isomorphism on the series-parallel orders whose parallel branches all lie in 𝒞.

**Proof.** By induction on n. Let P and P′ be two such orders with g_P = g_{P′}. Then n = n′, and n = 1 is trivial.
- **If g_P has series-cut sizes** (Lemma 1):
  - P and P′ have the same series-cut sizes, so the same block sizes.
  - By Lemma 2 they have the same block polynomials.
  - Each block is smaller, and its branches are branches of P. By induction the blocks agree, so P ≅ P′.
- **Otherwise** both are disconnected:
  - g_P = Π_j g_{C_j} and g_{P′} = Π_j g_{C′_j}, products of irreducible polynomials that are monic in q, by (P2) and the hypothesis.
  - ℚ[q,t] is a unique factorisation domain, so after reordering g_{C_j} = g_{C′_j}.
  - By induction C_j ≅ C′_j, so P ≅ P′. ∎

**Corollary 5 (PROVED).**
- **The statement.** g is injective on series-parallel orders in which every parallel branch has a single entry task or a single exit task. This uses 𝒞 = Lemma 3.
- **Rooted forests.** Every branch of a rooted forest is a tree, so rooted forests are included. Card 01 identifies f with the greedoid Tutte polynomial, so this is a short proof of **Gordon–McMahon 1989**. Their own method has not been checked, and may be the same.
- **Hasebe–Tsujie.** With card 01's Claim B, K_P also distinguishes this class. That is believed to be known for all series-parallel orders (attributed to Liu–Weselcouch; the attribution has not been rechecked). What is new is that the much coarser f suffices.

**Corollary 6 (PROVED, with the lemma certified by computer).** g is injective on series-parallel orders of any size in which every parallel branch has at most 10 elements, or a single entry, or a single exit.

## The lemma that remains

**Conjecture 7.** If P has a series cut, then g_P is irreducible.

**Evidence** (`checks/check_irreducible.py`, output in `check_irreducible_output.txt`). The certificate is exact:
- specialise t = t₀ and reduce modulo primes p;
- intersect the possible factor degrees given by distinct-degree factorisations;
- if no degree from 1 to n−1 survives, g is irreducible.

It certified:
- all connected series-parallel orders with n ≤ 10 (21,073 at n = 10);
- all 694 orders with a series cut at n = 7, including 319 that are not series-parallel.

It correctly fails to certify N and 3+1, both of which have the reducible polynomial g_{3-chain} · g_{point}.

Conjecture 7 implies Claim C: g is injective on all series-parallel orders.

**Without a series cut the lemma fails:** N is connected but g_N is reducible. So any proof must use the series cut.

**Why valuations alone do not suffice.** The t-adic Newton polygon proves the unique-minimum case. For the bowtie (2;2), the polygon has two segments, so valuations allow a factor of degree 1 in q. A direct check rules that factor out. A general proof needs more than one valuation, or a different idea.
