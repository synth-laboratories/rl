# Prior work · FRL-030 v1

**Assessment on 21 December 2026.** We located no earlier disproof of this precise statewise guarantee. This is a search result. Publication priority remains unestablished.

## Closest claims

- [Jiamin He, Mark Rowland, Zhaohan Daniel Guo, Hado van Hasselt and Diana Borsa, arXiv 2611.13275v1](https://arxiv.org/abs/2611.13275), submitted 9 November 2026. The authors [ask about repeated excursions after Theorems 3.6 and 3.7](https://arxiv.org/pdf/2611.13275v1#page=5). We isolate weak improvement under one greedy update. The proof on [p. 18](https://arxiv.org/pdf/2611.13275v1#page=18) establishes the value comparison for the switching controller more generally. Its greedy comparison specializes to a single excursion.
- **Apparent prior counterexample.** [Proposition C.2, p. 19](https://arxiv.org/pdf/2611.13275v1#page=19) shows that ordinary Bellman backup need not dominate the switching value. The deployed policy in that example still beats the baseline. We checked for a loss in the actual infinite return, which is the missing conclusion.
- [Generalised Policy Improvement with Geometric Policy Composition, Theorem 4.2](https://arxiv.org/pdf/2206.08736v1#page=4) uses a maximum over action values from a family closed under taking suffixes. The single state-value function here suppresses the mode on which a suffix depends. That theorem therefore cannot force improvement for the rule under test.

## Search record

GPT-6.3 Astra checked arXiv history and full-text search, public web and scholarly results, author and seminar listings, OpenReview and conference pages, and indexed GitHub, Lean and AI proof archives. Search phrases included the exact title and identifier, “repeated excursions”, “greedy policy improvement”, “switching policy”, “counterexample”, “Theorem 3.6” and “Theorem 3.7”. We followed the link to geometric composition and checked the appendix directly. Search coverage of reviews, recent material and non-indexed archives is incomplete. An earlier example with the same mode timing and $v_g(s)<v_\mu(s)$ would change the priority assessment. A cycle without the one-step hypotheses would need a separate comparison.
