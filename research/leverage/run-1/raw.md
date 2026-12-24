# run-1 raw ideas (Phase 1, unfiltered)

Format: gadget → programming-side object → hoped-for statement. Tag: [C] combinatorialist,
[P] programmer, [S] stranger. A star (*) marks a field **not** named in PROMPT §6.

## Combinatorialist: big theorems about this object that we do not use

1. [C] Chudnovsky–Seymour real roots of independence polynomials → pauses counted by number of active
   positions: f_P(1,z,1) = I(Comp(P), 1+z) → real-rooted when Comp(P) is claw-free; the claw (one task
   enabling three) is the obstruction.
2. [C] Brenti's "A(x) log-concave ⇒ A(x+1) log-concave" → the same counts → the active-count sequence is
   log-concave whenever the antichain counts are.
3. [C]* Brešar–Klavžar–Škrekovski cube polynomial of median graphs → J(P) is median, so pauses are its
   cubes → derivative identities give Σ_k (−1)^{k−1} k c_k = |P| and higher analogues.
4. [C]* Stanley 1981 (Aleksandrov–Fenchel) → the step at which task x runs under a uniformly random
   sequential scheduler, written as a one-hole dissection of Δ⁽²⁾ weighted by runs → a log-concave law.
5. [C]* Kahn–Saks balance (3/11) → two independent tasks → a random sequential scheduler is never
   more than 8/11 sure which of some pair runs first: a lower bound on schedule entropy.
6. [C] ABS even/odd characters → ζ = ζ₊ζ₋ → a canonical time-symmetric/antisymmetric split of the
   checkpoint semantics; ζ̄⁻¹ = p₁ says "rounds = conjugate inverse of checkpoints".
7. [C] ABS universality + super-alphabets* → f_P is K_P on a three-letter super-alphabet (b, z̄, a) →
   the remainder identity is supersymmetric cancellation (Stembridge 1985).
8. [C]* Gordon–McMahon greedoid Tutte polynomial → f_P equals the greedoid polynomial of the
   order antimatroid → the pause polynomial determines a rooted tree computation up to isomorphism.
9. [C] Hasebe–Tsujie (order quasisymmetric functions distinguish rooted trees) → combined with 8 and 7
   → a 3-letter specialisation already distinguishes trees: a short proof of Hasebe–Tsujie.
10. [C] Foissy's classification of Hopf-closed Dyson–Schwinger equations → datatypes μX.B₊F(X) →
    "pause-closed datatypes": exactly F = (1−αβx)^{−1/β}; strict binary trees fail.
11. [C] Foissy/FFM double bialgebra uniqueness → polynomial cost models compatible with cuts and with
    batching → Ω_P is the unique one; every other is Ω twisted by a batching character.
12. [C] Aguiar–Ardila poset-cone antipode → labelled antipode as a signed sum over partitions into
    connected blocks with acyclic quotient → coefficients ±1 with cross-block dependencies erased.
13. [C] Stanton's non-unimodal distributive lattices* → number of consistent snapshots with k finished
    tasks need not be unimodal → a negative result for "checkpoints by size".
14. [C] Hibi rings / Gorenstein criterion* → multichains of checkpoints form a graded algebra →
    rounds count = shifted checkpoint count iff every maximal dependency chain has equal length.
15. [C] Greene–Kleitman / Dilworth* → width and chain partitions → max simultaneous holes = width;
    the k-hole counts read off the Greene–Kleitman partition? (probably false).

## Programmer: operations on types/programs with no law

16. [P] Abort/rollback Z→A → toggle at the selector → abort as the inverse half of the division; law
    with ∥ and ; ?
17. [P] Work stealing → split the residual by space (∥-factors) not time (Δ) → a second coproduct;
    does stealing cointeract with cutting?
18. [P] OR-dependencies (a task needs any one of several prerequisite sets; replicated reads) →
    antimatroids* → pauses, division, uniqueness and reciprocity survive by Edelman's Möbius theorem.
19. [P] Uncoordinated checkpointing → recovery line int(S) = largest cut inside a random set of local
    checkpoints → the remainder identity is the law of total probability for the domino effect.
20. [P] Counting states for model checking → #pauses, #cuts, Ω_P(m) → #BIS-hard to approximate*,
    while runs have an FPRAS and the signed counts are trivial.
21. [P] Incremental recomputation after a change at S costs |↑S| → poset-metric weight enumerators*
    → MacWilliams duality between forward (rebuild) and backward (slice) cost distributions holds
    iff P is hierarchical (weak rung of the ladder).
22. [P] Spatial order of the container (McBride's left-to-right) → q-Fock functor of AM → q counts
    clown/joker crossings; q = 0 is McBride; is there a q-remainder law?
23. [P] Resuming from a saved state → the reachability (incidence) algebra of J(P) → Koszul*; the
    Koszul dual has basis the pauses; Pref(h)⁻¹ = L(−h) is its Hilbert-series identity; the Koszul
    complex resolves a saved state by k-steps.
24. [P] Data attached to cells → a cellular cosheaf of dissection types over X_P → evaluation is H₀;
    algebraic discrete Morse theory* with the toggle gives the gradient flow = running the scheduler.
25. [P] Batching tasks into atomic blocks → contraction coproduct δ → action of batching characters
    on checkpoint counts (rounds of rounds: Ω_P(mn) as a sum over groupings).
26. [P] Fusing a task with its unique successor (inlining) → contraction of a cover edge → a
    deletion–contraction recurrence for f_P? (KMT-style).
27. [P] Lock elision (deleting a conflict edge) → conflicts note's independence complexes →
    deletion–contraction for the Poincaré polynomial.
28. [P] Speculative execution (start a task before its inputs are final, then validate) → pauses on
    a relaxed order → an "error term" counted by the non-antichain middles.
29. [P] Priority schedulers → a section of the move relation chosen by a linear order → the toggle's
    selector ν; does every selector give the same Morse matching up to homotopy?
30. [P] Codata (streams) → completed H on orders with finite down-sets → productivity = continuity of
    characters (lens 19).
31. [P] Choreographies → pomset semantics → projection commutes with Δ only for keyed events (G5-1).

## Stranger: a field not named, forced to match

32. [S]* Koszul duality (BGS 1996) → see 23.
33. [S]* Cellular sheaf theory (Curry, Ghrist) → see 24.
34. [S]* Coding theory: MacWilliams identity & Delsarte association schemes → see 21; Haiman's
    identity G_P(q,(q−1)/q) = q^n is "every vector of F_q^n has a poset weight".
35. [S]* Cooperative game theory: Faigle–Kern Shapley value under precedence constraints → blame
    attribution for makespan/energy across tasks → Harsanyi dividends live on pauses only.
36. [S]* Knowledge-space theory (Doignon–Falmagne): inner/outer fringes = finished-maximal and
    enabled sets → learning-path statistics = pause statistics.
37. [S]* Stable matchings (Irving–Leather: every poset is a rotation poset) → J(P) is a lattice of
    stable matchings → a pause is a set of simultaneously exposable rotations (ornament?).
38. [S]* Commutative algebra: Herzog–Hibi → the pause complex is a minimal cellular resolution of
    the Hibi ideal; an active position has degree x_e·y_e ("holds input and output").
39. [S]* Complexity of approximate counting (Dyer–Goldberg–Greenhill–Jerrum) → see 20.
40. [S]* Last-passage percolation / Johansson 2000 → wavefront DP on an a×b grid with Exp(1) cell
    costs and unlimited workers → makespan (√a+√b)² n-scaling with Tracy–Widom n^{1/3} fluctuations.
41. [S]* Lovász local lemma / Shearer → Z_{Comp(P)}(−p) → probability that no task in an antichain
    fails?  (forced; likely empty).
42. [S]* Representation type of incidence algebras / multiparameter persistence → monotone logs over
    the cut lattice → indecomposable "resumable data" are intervals iff J(P) is rep-finite.
43. [S]* Garside theory → greedy normal form of an execution = Cartier–Foata rounds; pauses are the
    simple elements (probably known, heaps).
44. [S]* Network reliability → each position finished/active/pending independently with
    probabilities (b, z, a) → f_P(a,z,b) is the probability that a random independent snapshot is
    a consistent pause.
45. [S]* Persistent homology of X^G_P as conflicts are added one by one → barcodes of execution classes.
46. [S] Rowmotion (lens 20), tropicalised: piecewise-linear toggles = reflect each task's start time
    inside its slack window [earliest, latest] → periodicity (Grinberg–Roby) of slack reflection.
47. [S]* Graph homomorphism counts (Lovász 1967) → hom(Q,P) for all Q determines P → characters
    ζ^{⋆m}=hom(P, chain) do not, but which family of dissection counts does?
48. [S] Free probability (lens 17) → Boolean cumulants of the run character δ along ;-decompositions
    → "irreducible pauses" (those not factoring through a ;-split) via Boolean inversion.
