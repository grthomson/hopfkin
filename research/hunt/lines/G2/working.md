# G2 working (status structures)

Statements (details in derivations.md):
1. Good R = proper (non-nested, FIFO) window family; l_s = s, r_s from φ. PROVED; checked m ≤ 5.
2. (χ_{W1}⊗χ_{W2})Δ = χ_{W1·W2} (gapped concatenation); Config = ζ*ζ, Cell = ζ*α_x*ζ. PROVED; checked n ≤ 4.
3. Window matrix law indexed by (first start, last finish). PROVED; checked |P|,|Q| ≤ 3.
4. ∩ ker(good) = R_{2+2}+R_{3+1} (semiorders); ∩ ker(windows) = R_{2+2} = ST kernel. PROVED (cites S2S8 reproof, Scott–Suppes).

Checks:
- `python family.py` -> #good 2,5,14,42,132; good = proper windows True; ker good n=4,5: 2, 21; ker Int(w) n=4: 1; Int unweighted n=4: 12.
- `python checks2.py` -> (a) True (after gap fix), (b) True, (c) 3+1 gen killed by good True, ST image 2442 nonzero.
- n=3 unweighted Int_k, k ≤ 7: kernel 2 (R4).

Card: card-1.md (kind (a)+(c)). Refuted: refuted.md R1–R4.
