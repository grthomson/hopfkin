# S7 working notes: holes, fill-and-resume as a coaction

**State: ABANDONED, no card.** (2026-12-11)

## What was tried
- **Live coaction.** ρ(P,H) = Σ over downsets D avoiding ↑H of P|D ⊗ (P∖D, H). This is the
  frozen machine `reach_config` read as a coaction. It is coassociative and makes marked posets a
  left 𝓗-Hopf module. See derivations §1 and §5.
- **Fill with fixed holes.** This is `compConfig` / `inflight_split`, which are already
  mechanised. Fill is not a comodule map (R1, R1b). The defect is exactly the in-flight cells, the
  A7 gap.
- **Hole punching summed over placements.** This is the comodule morphism K2, for `any`/`conn`
  regions. It fails for syntactic subterms (R2).
- **Antipode / Hopf module decomposition.** E(m) = S(m₋₁)·m₀ projects onto the coinvariants.
  - It is not Hazel's indeterminate forms (R6).
  - Ψ = ev only in the independent case (R5).
  - The rest is Larson–Sweedler / Radford (K1).

## Why abandoned
Everything true is in one of two groups:
- set-level bijections, killed by C-shadow (K2, K3);
- generic Hopf-module theory, killed by C-prior (K1).

Everything specific to holes is false (R1–R6). The one place where the antipode does work, E,
produces coinvariants with no operational reading beyond "drop hole-free components".

## Salvage (for other lines, not a card)
- The C4 identity needs only acyclic quotients, not connectedness (K3, checked ≤ 5, paper proof).
- PL remark: a sum over hole placements is a coaction only for convex/connected regions, not for
  syntactic subterms. Evaluating a prefix creates new subterms in the residual: (a;b);c ↦ b;c.
  Hazel's fixed-hole theorem is unaffected (it is `compConfig`).

## Loose ends
- The script comment "R8: μ-action" names a conjecture that was never formulated or run. No
  entry is made for it.
- No Lean was written. All proofs are paper sketches in derivations.md.
- Checks: `holes.py`, all 63 posets / 1724 marked posets ≤ 5. Rerun once on 2026-12-11 (36 s); the
  output was identical to derivations §6.
