# S2 refuted

R1. "Brzozowski letter derivatives (interleavings, run series over the letter alphabet) are
injective on span(SP pomsets), one label." Refuted: observe.py, chains observation has rank 1 for
every n (n=2 kernel: [2-chain] − ½[antichain 2]); it only counts linear extensions.

R2. "Step (multiset) derivatives are injective on span(SP)." Refuted, n=3 (prims.py 8):
(1+2) − V − Λ + (3-chain) ∈ ker, all SP. Kernel is exactly the 1+2 relations (Theorem B analogue);
this is the P-partition/QSym level (C-prior: Gessel, ABS).

R3. "The ST observation is injective on all posets." Refuted, n=4: (2+2) − 2N + bowtie ∈ ker
(observe.py). Exact kernel = R_{2+2} (Theorem B).

R4. "Pointer-free Cell runs (Dyck words: start / terminate-some-active) are injective on span(SP)."
Refuted, n=4 (runs.py 4: 15 SP rows, rank 14; kernel vector in prims.py 8). The pointer
(which active terminates) is needed. Agrees with S8's dim ker SF_4 = 2 on all posets.

R5. "Step-derivative observation is injective on rooted forests." Refuted, n=4 (forest4.py):
a 5-term forest relation in ker.

R6. "Dissection ∂ (Diss P ≃ Σ_f Config(conc. region)) is itself a Brzozowski/Antimirov derivative
of a pomset expression": not formulated as a theorem. A derivative by a letter yields a
residual language, whereas Diss P keeps the focus position and its concurrent region, which a
letter residual does not record (R1 shows letter residuals cannot see the order). Abandoned in
that form, with no proof either way. What survives is the ST (start/terminate) version: Cell
states are the residuals, and Φ is their weighted language (card-1).
