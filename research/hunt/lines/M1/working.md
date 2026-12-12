# M1 working

Question: is the ladder (Log, St, good status, pointer ST) a tower of quotients of one universal map?
Answer: yes, but the universal map is not ABS/QSym. It is the ext duality V ≅ (V, ;, Δ_res)^{gr*}.
Rungs are classes C. K_C = ∩_{Q∈C} ker ext(·,Q) is a bi-ideal ⟺ C is hereditary and ;-closed
⟺ C = Forb(;-irreducible patterns). QSym = the weak rung.

- `python check.py`: pairing lemma True; 7 positive classes all True; 4 controls fail exactly as predicted; generator spans equal.
- `python n4.py`: K_SP(4) one 8-term relation; K_IO(4) = 2+2 − 2N + bowtie.
- Status: proved (written). Checked n ≤ 5. Nothing mechanised.
- Card: card-1.md. Refuted: refuted.md (4 entries).
