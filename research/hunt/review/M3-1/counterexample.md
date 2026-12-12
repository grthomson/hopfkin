stands (item 2; one wording fix to C-N; items 1 and 3 not attacked)

# M3-1 counterexample review: the in-flight 2+2 kernel

Scope: item 2, as directed. I read `statement.md`, `review/S2S8/reproof.md` and `lib/posets.py` only.
Script: `review/M3-1/cx_check.py`. It was run once, took 71 s, and printed `ALL OK`.
Status: item 2 is PROVED (written argument below, adapting the S2S8 proof) and CODE-CHECKED for n ≤ 5.
Nothing here is mechanised.

## Attack on each marked step

The proof sketch is "S2S8's proof with marks". No step has its own proof or Lean lemma, so each
step was re-derived with marks.

- **(i) Coefficient formula.** Take a run from state (R; o). Send it to the pair (w, g), where g
  sends o_i to slot i and sends each unmarked element to its start rank + k. A pre-opened slot has
  s_i before every letter of w. So the enabling argument of S2S8 is unchanged, and marked elements
  are never started. Holds. Checked by a brute-force machine against ext_o on the union of supports,
  zero coefficients included, for every (n, k) with n ≤ 5.
- **(ii) Relations are well-formed and killed.** This is the only place the marks could break
  something. Marks are minimal, and in an induced 2+2 (a<b, c<d) the elements b and d are not
  minimal, so they are never marked. The elements a and c may be marked. The closure adds x <′ y
  only when y ≥ d or y ≥ b, so every mark stays minimal and all four terms are valid marked posets.
  The script asserts this for every generator. (F1) holds for intervals with pre-opened starts, so
  the inclusion–exclusion argument goes through. Every generator maps to 0.
- **(iii) Termination.** The same count of non-relations works. Marks are preserved, as in (ii).
- **(iv) Marked F2 and triangularity.** In Fishburn's construction every minimal element gets
  D(x) = ∅ = D₁, so l(x) = 1. Every other element has l ≥ 2, and every r ≥ 3/2. Break the ties in
  the l = 1 block as o₁, …, o_k first, then the unmarked minimal elements. Then every marked
  interval order is ≅ (I_w; slots 0..k−1) for a word w with k pre-opened slots. In the
  triangularity argument, equality of relation counts forces a marked isomorphism.
- **Grading.** A word with k pre-opened slots on n elements has n−k '+' letters and length 2n−k.
  So Φ separates the (n, k) components, and the kernel splits along them.

## Range checked: all unlabelled marked posets with n ≤ 5, every k

| n | k | marked posets | marked IO | rank Φ | rank Φ on IO | dim ker | rank of 2+2 gens |
|---|---|---|---|---|---|---|---|
| ≤3 | all | 1,1,1,2,2,1,5,6,4,1 | same | same | same | 0 | 0 |
| 4 | 0/1/2/3/4 | 16/22/19/8/1 | 15/21/18/8/1 | = #IO | = #IO | 1/1/1/0/0 | 1/1/1/0/0 |
| 5 | 0/1/2/3/4/5 | 63/101/106/63/16/1 | 53/84/87/54/16/1 | = #IO | = #IO | 10/17/19/9/0/0 | 10/17/19/9/0/0 |

In every (n, k) cell: ker Φ = span of the marked 2+2 relations, and rank Φ = #marked interval orders.
The C-trivial counts (101/84, 106/87, 63/54) are confirmed.

## Controls tested directly

- **C-N: true, but the count is misworded.** All 5 admissible markings of N are interval orders.
  The smallest kernel vectors occur at n = 4, one for each k ∈ {0, 1, 2}. "2, 2, 2 generators" is
  the raw count of ordered quadruples: (a,b,c,d) and (c,d,a,b) give the same vector. The rank is
  1, 1, 1. So the kernel has dimension 1 for each of k = 0, 1, 2 at n = 4. Fix the card to say this.
- **C-auto: true.** At k = 0, the coefficient on the chain word is 90 vs 60, so Φ separates the two.
  The total run counts are 34650 vs 17820. (a;a)∥(a;a)∥(a;a) contains a 2+2, so it is not a basis
  vector itself.

## Not checked

- GSOS = Φ on non-SP inputs. This test does not apply: a non-SP poset such as N is not a Σ_M term,
  and the D1 rules are not in the statement. Φ was computed with a poset-level machine, not with
  the term LTS, so item 1 is untested here.
- Item 3 was not tested.
- Nothing was checked for n ≥ 6.
