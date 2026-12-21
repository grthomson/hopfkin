# Referee report: "Concurrent Dissection in the Bialgebra of Finite Orders" (JLAMP)

## 1. Summary

The paper extends McBride's dissection from sequential traversals to traversals whose positions are partially ordered. It does this by cutting the dependency order twice, at the finished and the started positions, and keeping the terms of the iterated coproduct of the bialgebra of finite orders whose middle piece is an antichain. On chains this recovers McBride's dissection, division, `right` and composition rule. The paper proves that the traversal bijection forces a chain and characterises the antichain test through the antipode. It also builds a resumable tree fold whose reachable states are exactly the down-sets of the split order, with stack frames given by the derivative in the work-in-progress argument, and it proves fusion at every pause.

## 2. Verdict

**Major revision (borderline minor).** The core is correct, compact and of real interest to JLAMP readers: two-cut dissection, rigidity, substitution, the resumable fold and the F' versus F^1 distinction. The changes I ask for need no new mathematics. They do affect the structure and the claimed contributions. The algebraic half (Sec. 5, Secs. 7.4–7.5, App. A) is only loosely tied to the programs, and its novelty needs repositioning against classical Möbius and trace theory. The terminology is inconsistent across the FP and concurrency vocabularies.

## 3. Strengths

1. **A clear question with a crisp answer.** "What becomes of dissection under a partial order?" is a natural FP question. The two-cut answer is simple, and the chain case falls out without special pleading (eq. (mcbride), `right`, composition rule).
2. **Rigidity and the extra summand.** Prop. 4.2 states exactly what a fixed linear extension loses. It does so as a natural decomposition with an explicit factor (A⊔Z)×(Z⊔B). Thm. 4.3 ("the traversal bijection forces a chain") is a sharp negative result that FP readers will remember.
3. **A genuine FP–concurrency bridge.** The split-order isomorphism St(P) ≅ J(P̂) ties dissection to ST-configurations (van Glabbeek–Vaandrager, Prisacariu). The paper states the correspondence precisely.
4. **The fold section has a real programming payoff.** The `Susp`/`Frame` types, the observation that a frame must keep unfinished sibling work (F' rather than F^1, Fig. 7 example), Thm. 7.2 (exact runs) and fusion at every pause are concrete and useful.
5. **Economical exposition.** One running example, (2+3)×(4+5), is threaded through every section. Proofs are short, and the paper is admirably free of padding.

## 4. Weaknesses

1. **The algebra does little work for the programs.** Thm. 3.1, Prop. 3.3, Thm. 6.1, Prop. 7.1 and Thm. 7.2 are combinatorics of nested down-sets. The bialgebra supplies bookkeeping. The genuinely Hopf-theoretic results (Thm. 5.2, Props. 7.4–7.5, Cor. 7.6, App. A) act on isomorphism classes of residual orders and lose values. The paper itself admits this at s09:427. A JLAMP reader will ask what program each of these results computes.
2. **The novelty of the antipode results is overstated.** On the size character, d_{-a} = χ_a∘S is the Möbius function of a distributive lattice (μ(I,J) = (−1)^{|J∖I|} when J∖I is an antichain, and 0 otherwise). Prop. 7.5 is the poset analogue of the Cartier–Foata Möbius inversion for trace monoids. These should be presented as reinterpretations, not discoveries.
3. **The concurrency content is thin.** Only conflict-free event structures appear, pauses fall between atomic moves, and there is no scheduler, cost model or parallel implementation. The "square = two-hole dissection" picture is exactly a 2-cell of a higher-dimensional automaton, but the paper never says so.
4. **The terminology is inconsistent.** There are five status vocabularies. "Configuration", "cut", "dissection" and "chain" each carry two meanings. ∂_k clashes with the FP derivative (details below).
5. **The story forks after Sec. 7.3.** The fold narrative ends at Thm. 7.2. Secs. 7.4–7.5 and App. A switch to counting steps on untyped residuals, and the conclusion does not draw the two strands back together.

## 5. Specific comments

1. **main.tex:39–47.** The abstract uses "configurations", "antichain in the middle" and "remainder law" before defining them, and it reads as a list of short sentences. *Fix:* use 5–6 sentences. Define a configuration as "a pair finished ⊆ started of down-sets (an ST-configuration)" and drop "Keeping the terms…".
2. **s04:37 (with s10:22–26).** In event-structure terms a configuration of a conflict-free structure is a *single* down-set. Here "configuration" means a pair. *Fix:* say "ST-configuration" (or "status pair") from s04:37 on and keep "configuration"/"down-set" for single cuts. Move the remark at s04:227 forward.
3. **s04:31–35, s03-calculus:274–276, s09:44–63, s09:126.** The paper uses five status vocabularies: pending/active/finished, ready/waiting, pending/in progress/finished for blocks, fresh/wait/active/done for machine states, and Fresh/InProgress/Done in the code. The constructor `wait` contradicts the definition of "waiting" at s04:34; s09:62–63 concedes that `wait` also covers a *ready* root. *Fix:* add one status table. Rename `wait` to something neutral (e.g. `inChildren`/`descend`) and say "fresh = pending" once.
4. **s04:89–94.** Def. 3.2 makes a "dissection" a configuration. Elsewhere it is a type (F^k_P, `Diss`), a term of 𝒟(P), and a "three-factor dissection" (inversion:21, 103). *Fix:* reserve "dissection" for the type F^k_P and call the index a "k-hole configuration".
5. **s04:131 vs s09:79 and s09:260.** Three derivative-like objects sit side by side: ∂_k (hole-count components in H⊗H), F'_P (functor derivative in Z) and the derivation L. FP readers read ∂ as the datatype derivative [McBride01]. *Fix:* rename ∂_k (e.g. 𝒟_k or H_k). Add a three-line glossary contrasting F^1_P, F'_P and ∂_k/L.
6. **s03-calculus:272 (label `thm:chain`).** "Typed chain rule" overloads "chain", which means C_n throughout and is the hypothesis of Thm. 4.3. *Fix:* call it the "composition rule", as at s03-calculus:346, and relabel.
7. **s05:16, s04:31, s09:26, s10:22.** The same objects are called occurrences, positions, calls, applications and events. *Fix:* add one sentence in Sec. 2: "we call elements positions (FP) or events (concurrency); in a fold each is an application." Then use "position" consistently.
8. **s05:25 vs s05:104–110.** "Cut" means a down-set here, but a set of edges for Connes–Kreimer, and type theorists hear logical cut. *Fix:* write "cut (a down-set)" at first use. Say explicitly that a CK admissible cut is the edge boundary of a down-set.
9. **inversion:8–13, 97–105, 174–178.** The "remainder law" is a polynomial evaluation. Its link to the division remainder B^{E_P} in (rightdiv) is only sketched in prose at 174–178. *Fix:* either state the toggling argument as a lemma or rename it a "cancellation law". Cite the closed form of μ on J(P) (Stanley, EC1 §3.9) and present Thm. 5.2 as a characterisation, not a new invariant.
10. **s09:295–315.** Pref(t)^{-1} = L(−t) is the order-theoretic form of Cartier–Foata/Möbius inversion over cliques. *Fix:* say so and cite it. Either name a computation that uses it or move Secs. 7.4–7.5 and App. A into one appendix titled "Counting schedules".
11. **s09:119–128 and s09:423–431.** The Haskell interface hides the per-shape order: `Started g a z b` needs the order P_s, so it is not ordinary Haskell without GADTs or type families. A typed `steps` function is also missing; L_k acts only on residuals. *Fix:* say what `Started` needs in Haskell. Using Prop. 3.3, give `steps :: Int -> State g b -> [State g b]` whose residuals are summed by L_k, so that the step algebra acts on values.
12. **s10:19–33.** Related work omits higher-dimensional automata (Pratt; van Glabbeek), where Boolean intervals of St(P) are cubes, and trace-theoretic step semantics. *Fix:* add a short paragraph that states precisely what is new relative to ST-configurations of a poset and HDA cubes. Also say what "natural … in this sense" (s04:160–163) means relative to ordinary naturality in three arguments.

*Not assessed, as instructed:* the Lean artefact and the bibliography.
