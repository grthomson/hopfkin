# Research notes on dissection and continuations

The [complete earlier draft](main.pdf) preserves the manuscript immediately before the revision on conflict and observation. The [LaTeX source](main.tex), sections, bibliography, macros and figures here form a self-contained copy. Page and theorem numbers below refer to that 49-page version.

## Guide to the longer arguments

| Pages | Source | Material retained here |
| --- | --- | --- |
| 8–11 | [Cuts and values](sections/s05-bialgebra.tex) | Weakening and quantales, natural operations on slots, the image and inverse-image adjunction, and the quotient by the trivial edge in Kock's polynomial trees. |
| 14–20 | [Running states](sections/s04-states.tex) and [substitution](sections/s03-calculus.tex) | Labelled markings, inversion, reading a weight on the split order, the running-state chain rule and the example of division. |
| 25–31 | [Continuations](sections/s09-evaluation.tex) | The earlier proof of Theorems 6.8–6.9 and Corollary 6.10 for the full class of checkpoint systems. The revised paper separates conflict-free systems and identifies the algebras. |
| 32–38 | [Syntax and folds](sections/s06-resumption.tex) | Retargeting, Hoffman's pruning, the primitive test for a complete branch, the polynomial coaction, the match filtration, the associated-graded Hopf isomorphism of Theorem 7.4 and its deformation. |
| 38–42 | [Grouping](sections/s11-open.tex) | Foissy's extraction–contraction coproduct, the chain calculation, the full module and chain characterisation, the cointeraction identity, the classification of permitted groupings in Theorem 8.4 and the obstruction in Corollary 8.5. The original [two-coproduct diagram](figures/F5-V.tex) appears on page 39. |
| 43–49 | [Related work](sections/s10-related.tex) and [mechanisation](sections/appendix.tex) | Earlier comparisons with typed processes, syntax forests, effects and grouping, and the original scope of the Lean claims. |

## Why the Faà di Bruno algebra really occurs

**PROVED.** Work over $\mathbb Q$ with Foissy's grouping coproduct $\delta$ in the convention of the archived Section 8. The left tensor factor is the quotient order. Let $R$ be the subalgebra spanned by parallel products of chains, with $c_n$ the nonempty chain of length $n$ and $1$ the empty order.

Connected components are unique, hence $R=\mathbb Q[c_1,c_2,\ldots]$. In a parallel product a connected block lies in one component. In a chain, a block with a gap gives a directed cycle in the quotient. Thus the allowed blocks of a chain are consecutive intervals. Conversely every partition into consecutive intervals is allowed. This proves closure and gives

$$
\delta(c_n)=\sum_{k=1}^n c_k\otimes
  \sum_{\substack{n_1+\cdots+n_k=n\\n_j>0}}
                       c_{n_1}\cdots c_{n_k}.
$$

The counit on generators is $\varepsilon_\delta(c_n)=\mathbf1_{n=1}$. Since $c_1$ is group-like,

$$
\delta(c_1-1)=(c_1-1)\otimes c_1+1\otimes(c_1-1).
$$

Consequently $(c_1-1)$ is a biideal for $\delta$. Give $c_n$ degree $n-1$. Each displayed tensor has total degree $(k-1)+\sum_j(n_j-1)=n-1$. The quotient $R/(c_1-1)$ is connected graded and therefore Hopf.

For a commutative $\mathbb Q$-algebra $A$, a character $f:R/(c_1-1)\to A$ represents the series $F_f(x)=x+\sum_{n\ge2}f(c_n)x^n$. On coefficients the formula above reads

$$
(f\star_\delta g)(c_n)=[x^n]F_f(F_g(x)).
$$

Thus this Hopf algebra represents formal series tangent to the identity under composition. Its antipode represents compositional inversion. With exponential coordinates $a_n=n!c_n$ one obtains the Bell polynomial convention. Authors putting the inner series first use the opposite coproduct. See [Figueroa, Gracia-Bondía and Várilly](https://arxiv.org/pdf/math/0508337), page 3, and [Foissy](https://arxiv.org/abs/1605.08310) for the grouping algebra.

**Why this stays separate.** The cut coproduct $\Delta$ has $\varepsilon(c_1)=0$ and $\Delta(c_1)=1\otimes c_1+c_1\otimes1$. Its counit cannot factor through $c_1=1$. Already on a singleton the two grouping and cutting laws have different units of observation. The normalised Faà di Bruno quotient does not supply an observation of work compatible with the cut coproduct of the main paper.

## Two different questions about a quotient

For the paper's detection problem a function between states is supplied, each destination is retained, and the grading and cuts must survive. In contrast, reconstructing a marking operation on arbitrary work orders requires the operation to descend through the quotient itself. The strict distinction is witnessed by the monomial quasisymmetric function indexed by the one-part composition $(3)$. It vanishes in the bounded quotient at $k=2$ while the simultaneous three-event test evaluates to one on any preimage.

The bounded Hopf algebras are due to [Berg and Serrano, Section 5](https://arxiv.org/pdf/1205.2331). The main paper gives their operational characterisation. The companion [What can a trace remember?](../../observations.pdf) treats the broader labelled observation and kernel questions.
