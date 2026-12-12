# S5 refuted / killed conjectures

R1. S(P) = (−1)^{|P|} P^op in H (the antipode is literally "reverse and sign").
Refuted: S(a<b) = a·a − (a<b) ≠ (b<a) (posets.antipode). Over unlabelled posets n ≤ 5 the equality holds only on antichains (1 of 1, 2, 5, 16, 63) (derivations §7 check [b]).

R2. St∘S = σ∘St∘op (in step semantics, the antipode is stepwise reversal).
Refuted: for a<b, St(S P) = (b|a) + ({a,b}) but St(P^op) = (b|a) (s5check [5]). It holds only for the antichain.

R3. The undo quotient H_θ is exactly interleaving semantics: I_θ = ker L.
Refuted: dim I_θ[n] = 0, 1, 9, 112 vs dim ker L[n] = 0, 1, 13, 195 (n = 1..4, s5check). So I_θ ⊊ ker L from n = 3.

R4. Card candidate: St∘θ = Wk ("the antipode, read through step sequences, is signed batched causal-consistent undo").
PROVED (derivations §3(f)) but killed by C-prior. St and Wk are the morphisms to set compositions induced by the characters ζ_anti and ζ. That is Aguiar–Bergeron–Sottile terminality (species form, Aguiar–Mahajan). The identity is Stanley's strict/weak P-partition reciprocity (Malvenuto–Reutenauer), and the sign comes from Lemma A, which is Möbius-level (Schmitt).

R5. Card candidate: the ordinal-sum law for S (Lemma C).
PROVED (derivations §4), 606/606 pairs (seqlaw.py), but killed by C-prior. It follows formally from Takeuchi's formula plus the P17 Loday–Ronco law `configSeqLRT`: S∘; = −(S⊗ε) ⋆ ⊳ ⋆ (ε⊗S). It is a counting identity with no operational reading beyond what P17 already states.

R6. Card candidate card-1: "undo quotient". θ = σ∘op∘S is a Hopf involution. H_θ = H/(S P − (−1)^{|P|}P^op) is the finest Hopf quotient in which the antipode is causal reversal. dim H_θ[n] = 1, 2, 10, 107, 2041, and H_θ separates C-auto.
Killed by C-prior and C-shadow:
- θ is a Hopf automorphism for formal reasons. In any commutative Hopf algebra, S is an algebra automorphism and a coalgebra anti-automorphism. Composing it with any coalgebra anti-involution that commutes with S (here op) gives a Hopf automorphism. This is standard and has nothing specific to P17.
- The quotient by (id−θ)H is the standard coinvariant Hopf quotient. Its dimension is a routine Milnor–Moore/PBW count once op acts freely on connected labelled posets of size ≥ 2.
- The PL-facing content is L∘θ = L (interleavings). Combined with the classical S_Sh = σ∘rev, this is equivalent to L∘op = rev∘L, i.e. the linear extensions of P^op are the reversed runs of P. That is a set-level bijection (C-shadow survives unchanged), and its Hopf form is Malvenuto–Reutenauer.
- The C-auto separation comes from E = e(P)/n!, which factors through L. H_θ contributes no separating power on C-auto beyond the linear-extension count, which is prior.
