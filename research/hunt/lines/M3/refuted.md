# M3 refuted

1. **K1: the Cell machine with pointer-ST labels is a GSOS law over the plain syntax {atoms, ∥, ;}
   (states = terms).** Refuted. Two labels a, b: start a then b, or start b then a, both reach the term
   a⁺ ∥ b⁺. A termination labelled "slot 0" must end a in the first history and b in the second, so the
   labelled transition relation on terms is not well-defined (the label is not a function of source and
   target). States must record the start order of active positions: ∥_m with m ∈ {L,R}*.
   (Without pointers — labels a⁺, a⁻ — a GSOS law over plain syntax exists, but its linear series is
   Part I's SF, whose kernel differs: SF(e(N)) ≠ 0 in S2S8 C-N.)

2. **K3: the Turi–Plotkin congruence theorem yields something new about R_{2+2} (Part II(B)).**
   Refuted as a new result. On initial terms, congruence of ker Φ for ∥ and ; is immediate from (A)
   (Φ(P∥Q)=Φ(P)⧢Φ(Q), Φ(P;Q)=Φ(P)·Φ(Q)): the kernel of an algebra map is an ideal. The TP route
   re-derives exactly that (the operations on series are defined by the same behavioural differential
   equations). C-shadow: the congruence survives at set level (powerset GSOS: ST-trace sets are a
   congruence too), so this half is not bialgebraic in the Hopf sense. The coideal half (resumability)
   does not follow from the TP theorem at all: set-level interleaving traces are a congruence for ∥ and ;
   yet not resumable (`logs_not_resumable`), so congruence ≠ coideal.

3. **K6: TP bisimilarity of the K2 law coincides with pointer-ST (linear) equivalence on SP terms.**
   Not established; dropped. Bisimilarity is branching and at least as fine; no check run. (On SP, Φ is
   conjecturally injective (S2S8 (C)), so both would collapse to SP-isomorphism there; unverified.)
