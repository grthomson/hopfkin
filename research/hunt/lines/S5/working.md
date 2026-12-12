# S5 working (reversibility / antipode) — STATUS: ABANDONED, no card

Question: does the antipode S of the checkpoint bialgebra do more than (−1)^k, e.g. causal-consistent undo?

Statements reached (details in derivations.md):
- Lemma A: Σ over strict step sequences of (−1)^{#steps} = (−1)^{|Q|}. PROVED (Möbius-level).
- Lemma B: S(P) = Σ_{π ∈ Atom(P)} (−1)^{|π|} P|π. PROVED, checked n ≤ 5 labelled. Prior: Aguiar–Ardila, Foissy.
- θ = σ∘op∘S is a Hopf involution; H_θ is the finest Hopf quotient where S = signed reversal. PROVED, but formal (R6).
- St∘θ = Wk (batched causal undo). PROVED. Prior: ABS / Stanley reciprocity (R4).
- Lemma C: ordinal-sum law for S. PROVED, checked. Formal from configSeqLRT (R5).

Checks (one line each):
- `python -I antipode.py 5` gives Lemma B and opS = Sop on all labelled orders n ≤ 5 (4231/4231 at n = 5).
- `python -I s5check.py 4 4` gives St∘S = σWk∘op, L∘S = σL∘op on all orders n ≤ 4 and on iso classes at n = 5. dim I_θ = 0, 1, 9, 112 vs ker L = 0, 1, 13, 195.
- `python -I seqlaw.py`: 606/606.
- Inline posets.py check (derivations §7): opS = Sop and E∘θ = E on all unlabelled posets n ≤ 5. S = σ∘op holds only on antichains. C-auto E = 1/8 vs 1/12.

Verdict: every true statement is either Möbius-level, an instance of ABS/Stanley/Malvenuto–Reutenauer, or a formal property of commutative Hopf algebras whose PL content collapses to the set-level bijection lin.ext(P^op) = rev(lin.ext P). Line abandoned; see refuted.md R1–R6.
