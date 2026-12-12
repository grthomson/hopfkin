# S2 working (derivatives / Cell as derivative automaton)

Object: Φ(P) = Σ over complete Cell-machine runs of pointer ST words; coeff_w = ext(P, I_w).

Statements
- A: Φ is a bialgebra map (∥ ↦ shuffle, config Δ ↦ balanced deconcatenation; ; ↦ concat). PROVED (written).
- B: ker Φ = R_{2+2}; image basis = interval orders; V/R_{2+2} a bialgebra. PROVED (written) +
  counting core MECHANISED (`S2.straighten22`).
- Ladder: letters ker R_{1+1}, steps ker R_{1+2} (`straighten12`), ST ker R_{2+2}.
- C: Φ injective on span(SP). CONJECTURED (checked).

Checks (commands run from S2/, `python <f>`)
- observe.py: ST rank on SP = #SP for n ≤ 5 (48/48); all posets: ker dim 1 (n=4), 10 (n=5) = #posets − #interval.
- runs.py: (1) coeff = ext 0 mismatches n≤4; (2) coalgebra 0 failures n≤4; (3) shuffle 0 failures; (4) Dyck rank 14/15 at n=4.
- runs2.py: (5) C-auto ST multisets differ; (6) two labels SP injective n≤4; (7) n=5 28 2+2 relations span ker (dim 10).
- prims.py: letters/steps/Dyck kernels on SP; Prim(SP) dims 1,2,6,18 with full ST rank.
- labelled4.py: labelled SP n≤4 rank 195/195. forest4.py: steps kernel on forests n=4 nonzero.
- `lake env lean research/hunt/lines/S2/Straighten.lean` (from repo root): exit 0, no sorry;
  axioms [propext, choice, Quot.sound] for straighten22, straighten12. (A first run with a 300 s timeout printed nothing; a second run without a timeout succeeded.)

Files: card-1.md (A+B, C conjectured), derivations.md, refuted.md (R1–R6).
Overlap with S8: S8's SF is pointer-free (its R4: dim ker SF_4 = 2), which matches our R4. Our pointer version is different.
Open: proof of C (Heyneman–Radford route plus a triangularity on SP primitives?); literature check of V/R_{2+2}.
