# Round 22: FP-reader comprehension check (target audience, not a referee), 2026-12-21

Persona: knows Haskell, F-(co)algebras, free monads, zippers and McBride's derivatives and dissection. Does not know combinatorial Hopf algebras or Möbius inversion. Read the abstract, s01, s05 and s04, and skimmed s09:1-120.

## 1. Where the reader got lost
- **"Coproduct"** (main:40, s01:12, s05:42). To an FP reader this means a sum type, and s04:175 uses ∐ in that sense right next to Δ⁽³⁾. s01:91-93 disambiguates "bialgebra" but not "coproduct".
- **Abstract, main:44-54.** "Cursor bijection", "remainder law", "Möbius inversion … forces the antichain test" and "inverting reachability … recovers the indices" don't parse. Lines 36-43 and 50-58 read fine.
- **s01:55-56.** "Evaluating the numeral 5" is ambiguous, because 5 is also the left sum in Fig. 1.
- **s01:111** points to Enc_z and eq:holes, which are not yet reached.
- **s04:37-45.** D, I, R and U are not glossed (the reader guessed done, initiated, running, unstarted). Calligraphic 𝒟 sits beside roman D. 𝒟 has three tensor factors but 𝒟_k has two (s04:149-152).
- **s04:176 vs 175.** The factors run B, Z, A, but the arguments run F_P(A,Z,B). McBride puts the clowns first.
- **s04:344.** "Named term" sounds home-made (presumably "uncollected").
- **s09:60** uses F⁺, which is defined only at s03:401, off the reading path.

## 2. The bialgebra exposition
- **Enough:** the product, coproduct, counit and coassociativity. The running example V and the five cuts carry them. s01:88-90 ("product puts computations in parallel, coproduct lists their cuts") is the best sentence for this reader.
- **Missing:**
  - Why isomorphism classes, when the traversal needs positions (s05:54-55, s04:118-120). Suggested: "the algebra counts; the types use uncollected terms."
  - Convolution is never defined; s04:187-195 cites decomposition spaces instead of showing (f∗g)(P) = Σ_D f(P|_D)·g(P|_{D^c}).
  - The antipode is only named (s05:104).
- **More than needed:** s05:93-97 (Gessel, distributive lattices, k-simplices) and the Connes–Kreimer asides (s01:80-83, s04:102-106, s05:120-126).

## 3. The payoff
- The problem lands at s01:3-13. The type lands only at s04:173-178, and its McBride link at s04:216-228.
- In the reader's words, the paper gives:
  - a sum-of-products type for a paused parallel traversal, which collapses to Diss on lists;
  - a recursive suspended-fold type with a zipper-like frame (s09:56-111).
- The fold, which this reader would actually use, does not come across as the payoff. It is four sections away, and the contributions (s01:113-117) describe it as "cuts … index the reachable states" rather than as a type.

## 4. Vocabulary
- **Natural:** G-algebra, scheduling policy, containers, free-monad bind, fold fusion, stack frames, ready/waiting, moves, chunked array, ST-configurations, the interleaving square.
- **Odd or home-made:**
  - "remainder law";
  - "cursor bijection";
  - "middle piece";
  - "named term";
  - "trunk";
  - "division" (s01:99-102), which is hard to map to McBride's `right`.
- **Missed links:**
  - s04:160-163 is a Leibniz rule;
  - Fig. square is the independence diamond;
  - "zipper" first appears at s09:214.

## 5. Would they keep reading?
Yes, through s09, because F_P and Suspended are concrete. They would skim the Möbius and antipode material.

**The one change that would help most:** after s01:70, display eq:payload (or its Haskell type) and the two Suspended constructors, one line each, and point to app:code, so the FP payoff is visible before the algebra starts.
