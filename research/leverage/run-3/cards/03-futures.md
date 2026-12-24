# Card 03. One future is not a mixture of fork-joins, but a fair coin of two is

**Status.** PROVED; CODE-CHECKED by exact rank (`check_futures.py`). **Killed as a headline** (test 2).

Name four tasks a, b, c, d. N: a<c, b<c, b<d. N': a<c, b<d, a<d. W = (a;c)∥(b;d). B = (a∥b);(c∥d).
- Under counted start/finish observation N + N' ≈ W + B (thm:square).
- N alone is not equivalent to any signed mixture of fork-join programs on these names.

*Proof.* Labelled interval orders are a basis of the quotient. Let φ be 1 on N, −1 on N', 0 on the other basis elements.
An interval fork-join order is a basis element other than N and N', so φ = 0. The other fork-join orders on four names are the
copies of W, and W ≈ N+N'−B gives 0; a different copy involves other N-shapes, since deleting the middle edge of an N
recovers its copy of W. But φ(N) = 1. ∎
Check: 195 fork-join orders on 4 names have rank 195 against 207 interval orders; N is outside the span, N+N' inside.
Without names N ≡ ½(W+B), so names are what fork-join loses.

**Why it dies.** For unsigned mixtures there is an equally short direct argument: N has a run whose interval order is N, so some
program in the mixture has its order contained in N, and unless it is N it has runs N lacks. Only the signed version needs
linear algebra, and signed mixtures alone mean little to a programmer.
