# Counted process algebra against Aceto's column

Notation: · concatenation, ⧢ shuffle, + sum. For a commutative semiring S, an S-weighted language is a map A* → S, and shuffle counts interleavings. **(E)** means that ℕ → S is injective (ℕ, ℚ, ℝ≥0; not Boolean, not tropical). T10.1 is Theorem 10.1 of the draft. No novelty is claimed.

| Column item | What the structure says | Status | Survives shadow? |
|---|---|---|---|
| Result 12, Problem 17 | Weighted Tschantz theorem, finite axioms, two letters suffice | PROVED from T10.1; CHECKED n ≤ 4 | Yes, for sums. The sum-free part is Tschantz |
| same, one letter | The only new law is commutativity of · | PROVED; CHECKED n ≤ 4 | Yes. On sets, a^m ⧢ a^n = a^m·a^n |
| Problem 17, cost | Exchange law holds iff 1+1=1, so in cost semirings but not in counting ones | PROVED | It locates the boundary |
| Problem 8, Result 3 | For counted traces, ∥ is finitely axiomatised without left merge, open terms included | PROVED; CHECKED on a sample | Closed terms: set-level. Open terms: proof is linear |
| Result 7 | Cancellation holds; unique decomposition fails once choice is allowed | PROVED | Failure needs no counting |
| Problems 8–10 (bisimulation) | No answer | – | – |

## 1. Weighted Tschantz theorem

**Theorem 1.** Let |A| ≥ 2 and let S satisfy (E). An equation over +, ·, ⧢, 0, 1 holds for all S-weighted languages over A iff it follows from: (+,0) is a commutative monoid; · is a monoid and ⧢ a commutative monoid, both with unit 1, distributing over + and annihilated by 0. If (E) fails, these laws are incomplete.

*Proof.* Soundness is routine. By the laws, every term is an ℕ-combination Σ c_P P of series-parallel orders P with events labelled by variables (isomorphic ones are equal by the laws). If two terms always agree in S, then by (E) they agree in ℕ for ℕ-weighted substitutions. Subtracting gives Σ d_P P = 0, d_P ∈ ℤ, for all such substitutions.

*Naming events.* Substitute x ↦ Σ_i t_i y_{x,i} with t_i ∈ ℕ. Both sides are polynomials in t, so coefficients agree. A squarefree monomial in t gives the relation Σ_Q d_{P(Q)} |Aut P(Q)| Q = 0. Here Q ranges over orders on a fixed set E of n named events, each used once, and P(Q) is Q with indices forgotten. (Two index choices on P give the same Q iff they differ by an automorphism.) So it suffices that distinct named series-parallel orders on E satisfy no linear relation.

*Gap encoding.* Let σ be a sequence of the 2n starts and finishes, each start before its finish. Let i_e < j_e be the positions of the start and finish of e. Substitute the single word y_e = a^{i_e} b a^{j_e} b and read the coefficient of
w = a¹b a²b … a^{2n}b.
**Claim: in the value of Q it is 1 if σ is a run of Q, and 0 otherwise.** Take an interleaving that gives w, and let z_1,…,z_{2n} be the lengths of the a-blocks in the order in which their b's appear. When the k-th b appears, all a's of those k blocks have appeared, so z_1+…+z_k ≤ 1+…+k. The z's are distinct positive integers, so equality holds for every k and z_k = k. Hence the b's come in the order σ, and before the k-th b no a of a later block has appeared. The interleaving is thus unique, and it is allowed by Q exactly when σ is a run of Q.

So Σ_Q q_Q [σ is a run of Q] = 0 for all σ. These are the counted ST-observations of orders with distinct labels, so T10.1 gives q_Q = 0. As |Aut P| ≠ 0 in ℚ, d_P = 0.

If (E) fails, m = m′ in S for some m ≠ m′ in ℕ. Then m·x = m′·x (repeated sums) holds in S but not in ℕ, so it is not derivable. ∎

**The crux.** For single letters x⧢y = xy+yx always holds, so T10.1 does not transfer letter by letter. Longer words simulate durations.

**Corollary (star).** Add star to the signature, applied only to expressions without constant term. Two expressions agree for all S-weighted languages without constant term iff they denote the same ℕ-weighted series of labelled series-parallel orders. *Proof.* Only orders with |P| ≤ |w| affect the coefficient of w. Scaling x ↦ t·x separates sizes, and Theorem 1 applies to each size. ∎ No axioms for star are claimed.

**Exchange.** For |A| ≥ 2 and any commutative S, xy + x⧢y = x⧢y holds iff 1+1=1. For x=a, y=b the coefficient of ab gives 1+1=1. Conversely each term x_u y_v of (xy)_{uv} already occurs in (x⧢y)_{uv}. So optimal cost, (min,+), obeys an idempotent theory, on which T10.1 is silent.

**Contrast.** With union as sum, the variety is reported to have no finite axiomatisation (Ésik–Bertol, KNOWN-UNREAD).

**Theorem 2 (one letter).** Let |A| = 1 and S satisfy (E). The valid equations are those of Theorem 1 together with xy = yx.

*Proof.* Modulo the laws, orders become cotrees: alternating trees with unordered children, inner nodes · or ⧢ with at least two children, leaves the events. Name events as before. Put y_e = a^{p_e}, and p(X) = Σ_{e∈X} p_e. The value of a cotree T is F_T(p)·a^{p(E)}, with F_T the product over ⧢-nodes of p(node)! / Π p(child)!. So F_T = Π_X (p(X)!)^{e_X}. Here e_X = +1 at ⧢-nodes, −1 at non-root ·-nodes and at leaves below a ⧢-node, and 0 elsewhere. For n ≥ 2 these exponents determine T: they give all non-root inner nodes and their types, and the root is ⧢ iff e_E = 1.

Distinct exponent vectors give linearly independent functions. Let d ≠ 0 be the difference of two of them. By Stirling, along p = Nv the logarithm of the ratio is αN log N + βN + O(log N), where α = Σ d_X v(X) and β = Σ d_X v(X) log v(X) − α. If α = β = 0 then g(v) = Σ d_X v(X) log v(X) = 0. But g is not identically zero: continued analytically around the hyperplane v(X)=0 for one X with d_X ≠ 0, it changes by ±2πi·d_X·v(X), since the hyperplanes are distinct. So its zero set is nowhere dense. Choose a rational v > 0 avoiding it for all pairs, and let N run through multiples of a common denominator. The F_T then grow at pairwise different rates, so in a relation the largest has coefficient 0. ∎

## 2. Counted traces need no left merge

Take prefix a.x (a ∈ A), +, ∥ (= ⧢), 0 and 1. Here 1 is the terminated process and 0 is "no run"; CCS nil plays both roles.

**Theorem 3.** Let A be finite and nonempty, and S satisfy (E). The equations valid for all S-weighted languages, open terms included, are axiomatised by the finite set: (+,∥,0,1) is a commutative semiring; a.(x+y) = a.x + a.y; a.0 = 0; and for a, b ∈ A
 a.x ∥ b.y = a.(x ∥ b.y) + b.(a.x ∥ y).

*Proof.* The last law splits by the first letter. Left to right, with distributivity, the axioms rewrite any term to an ℕ-combination of normal forms m₀ ∥ a₁.(m₁ ∥ a₂.(… a_k.m_k)), with m_i monomials in the variables. (Each use lowers the total number of prefixes in the two arguments.) We show that normal forms are independent over ℚ. As in Theorem 1, a valid equation holds over ℕ. Each output coefficient is a polynomial in finitely many input coefficients, so the equation also holds over ℂ.

Choose power series h_a, f_x ∈ ℂ[[t]] whose coefficients are all algebraically independent over ℚ. Then the h_a, f_x and all their derivatives are algebraically independent over ℚ (evaluate at t=0). Let φ send a word a₁…a_k to ∫₀h_{a₁}∫₀h_{a₂}…∫₀h_{a_k}. By integration by parts φ turns ⧢ into the product, and φ(a.u) = ∫₀ h_a φ(u). As h_b(0) ≠ 0, H = ∫₀h_b is a coordinate, so f_x = Σ c_n Hⁿ/n! = φ(Σ c_n bⁿ). Substituting this for x sends the normal form to m₀(f)·I_w, the iterated integral of the forms u_i = h_{a_i} m_i(f).

Let K be the differential field generated over ℚ by all h_a, f_x. If g ∈ K∖ℚ has order r, then g′ has order r+1 ≥ 1. So the constants of K are ℚ, and no nontrivial ℚ-combination of the u's, which have order 0, is a derivative from K. (∗)
Suppose Σ g_w I_w = 0 is a nontrivial relation over K, with greatest length n least and then fewest words of length n. If n = 0 it says g = 0. Otherwise make one top coefficient 1 and differentiate. The result has fewer top words, so it is trivial. Thus g_w′ = 0 for |w| = n, and for |v| = n−1, g_v′ + Σ_u g_{uv} u = 0. By (∗) all g_{uv} = 0, a contradiction. So the I_w are independent over K, and the monomials m₀(f) over ℚ. ∎

The left merge is not needed because ∥ distributes over +. **This does not answer Problem 8**: in bisimulation (x+y)∥z ≠ x∥z + y∥z, and + is idempotent. In set-based trace semantics, finite ground-complete axioms are known (Aceto et al. 2022). The free object is the known free commutative matching Rota–Baxter algebra (Gao–Guo–Zhang, Theorem 2.6). The coproduct of H is not used; in Theorem 1 it enters through T10.1.

## 3. Decomposition (Result 7)

H/K is a polynomial ring, so cancellation holds (draft, Proposition 10.3), and factorisation is unique over ℚ up to scalars. For programs with choice (ℕ-combinations) it fails already for K = 0:
(a+b) ∥ (a⁴+a²b²+b⁴) = (a²+ab+b²) ∥ (a³+b³), powers and products being ∥.
All four factors are irreducible over ℕ: over ℚ the only finer factor is a²−ab+b², which has a negative coefficient. The same holds for counted logs, since letters are polynomial generators of the shuffle algebra. So only cancellation has a counted analogue.

## 4. What failed or stays open

- Bisimulation: no linear quotient, since 1+1=1 forces 0=1 in a ring.
- Freeness of dendriform-type algebras gives completeness, not necessity of operators.
- Communication: a.x∥b.y gains a term γ(a,b).(x∥y). Closed terms still reduce; open-term completeness was not attempted.
- Theorem 1 with letters as constants, which would join Theorems 1 and 3: open.
- Result 5, Problem 14: not pursued.

## 5. Checks and sources

`check_weighted.py` (6 s). Theorem 1: ranks 1, 3, 19, 195 for n ≤ 4 (full); gap claim on every case for n ≤ 3 and 31200 sampled at n = 4. Theorem 2: ranks 2, 8, 52 (full). Theorem 3: 30 and 45 normal forms bilinear in x, y (full rank). T10.1's proof was reread, not re-derived. No Lean, no independent review.

Read in part: Bloom–Ésik, *Shuffle binoids* (1998), which codes posets by languages over the infinite alphabet A×[2]×ℕ, credited to Tschantz and Bloom–Ésik 1996, without multiplicities; Clemente, CONCUR 2024 (weighted BPP, shuffle derivations, species; keyword search found no axiomatisation); Aceto–Castiglioni–Ingólfsdóttir–Luttik–Pedersen, LMCS 2022; Gao–Guo–Zhang, arXiv 2007.12095; Deneufchâtel et al., arXiv 1101.4497, Theorem 1 (the independence criterion reproved above).
KNOWN-UNREAD: Tschantz 1994; Bloom–Ésik 1996 and 1997 (**may contain the small-alphabet encoding**); Ésik–Bertol 1995; Moller; Milner–Moller.
Searches (8): shuffle axiomatisation; its non-finite axiomatisability; weighted · and ⧢; axioms for ∥; Clemente; Bloom–Ésik 1997; matching Rota–Baxter; 2-associative algebras. None showed a weighted Tschantz theorem.
