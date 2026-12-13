# Remaining sections (outlines, not in main.tex)

## §3 The calculus: typed holes and effects
- Terms with typed holes; holes carry status types (not started / running / terminated).
- Effects as the events of an order; the payload functor F_P (§4.2) as the typing of a running term.
- Typed migration of suspended computations for updates (§8, payload paragraph).

## §9 Evaluation
- Lean: what is mechanised and in which cases (Appendix B); total size; axioms used.
- Haskell checker: data-family payload functor (Fig. cell-types), law checks (`cabal test`),
  `phase1` (pattern kernels, coproduct chain rule, general split law, reversal, state squares,
  status polynomial), `paper-figs` (generated grids).
- What the computations bound (orders ≤ 5 or 6) and that no general claim rests on them alone.

## §10 Related work
- HDAs, interval pomsets, ST-structures: Fahrenberg, Johansen, Struth, Ziemiański (FJSZ21).
- ST-semantics and interval orders: van Glabbeek–Vaandrager; Vogler.
- Kernel of P-partitions: Féray (cyclic inclusion–exclusion).
- Hopf monoids of posets, Birkhoff transform, Fock functors: Aguiar–Mahajan.
- Quasi-posets, double bialgebras, cointeraction: Foissy; Fauvet–Foissy–Manchon.
- Dynamic software updating: update points, quiescence.
- McBride's dissection and derivatives; species derivatives.
