# Can online self-play learn a Markovian Nash equilibrium in zero-sum Markov games with Õ(H³ S (A+B)/ε²) episodes?

FRL-616 · Revision 1 · Open question · Adapted from the formulation of 5 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-616.html)

Exploration › Zero-sum Markov games · Online self-play · Markovian Nash sample complexity

For finite-horizon two-player zero-sum Markov games, the lower bound is Ω(H³ S(A+B)/ε²), while known algorithms pay either the joint action product H³ S A B (Markovian output) or an extra H² factor H⁵ S(A+B) (non-Markovian output). Can an online learner achieve Õ(H³ S(A+B)/ε²) with a Markovian equilibrium?

## Formulation

Consider an episodic two-player zero-sum Markov game M=(S,A,B,H,P,r) with S states, action counts A and B for the two players, horizon H, and rewards in [0,1]. Over K episodes of online self-play, the learner controls both players and observes visited states, joint actions, and rewards, and outputs a pair of Markov (memoryless per-step) policies (μ̂, ν̂) whose Nash duality gap is at most ε.

$$
\Omega\!\left(\frac{H^3 S(A+B)}{\varepsilon^2}\right)\;\le\; K^\star_{\mathrm{Markov}}(S,A,B,H,\varepsilon)\;\le\; \widetilde{O}\!\left(\frac{H^3 S(A+B)}{\varepsilon^2}\right).
$$

Does there exist an online self-play algorithm that outputs an ε-approximate Markovian Nash equilibrium with high probability using Õ(H³ S(A+B)/ε²) episodes (simultaneously breaking the A·B product barrier and achieving the sharp H³ horizon dependence)?

## What the evidence establishes

- **Bai et al. · 14 Jul 2020** · [Theorem 3, pp. 4–5, p. 4](<https://arxiv.org/pdf/2006.12007v2#page=4>) — Proves the Ω(H³ S(A+B)/ε²) sample-complexity lower bound for learning an ε-Nash equilibrium in zero-sum Markov games.
- **Liu et al. · 7 Feb 2021** · [Theorem 1, pp. 4–6, p. 4](<https://arxiv.org/pdf/2010.01604v2#page=4>) — Achieves Õ(H³ S A B/ε²) episodes for a Markovian Nash equilibrium via model-based Nash-VI (paying the A·B product).
- **Jin et al. · 27 Oct 2021** · [Theorem 5, pp. 4–6, p. 5](<https://arxiv.org/pdf/2110.14555v1#page=5>) — Breaks the A·B barrier via decentralized V-Learning to Õ(H⁵ S(A+B)/ε²), but outputs a non-Markovian policy and pays H⁵ instead of H³.
- **Feng et al. · 5 Jun 2024** · [Section 1, p. 2, and Theorem 1, p. 2](<https://arxiv.org/pdf/2308.08858v2#page=2>) — Matches Õ(H³ S A B/ε²) model-free and explicitly highlights achieving optimal H³ S(A+B) complexity with a Markovian policy as open.

Algorithms that output non-Markovian (history-dependent) correlated mixtures, or that require a generative simulator rather than online episodes, do not resolve the Markovian online self-play question.

## Source

Songtao Feng, Ming Yin, Yu-Xiang Wang, Jing Yang, Yingbin Liang · [Improving Sample Efficiency of Model-Free Algorithms for Zero-Sum Markov Games](<https://arxiv.org/pdf/2308.08858v2#page=2>) · arXiv 2308.08858v2 · Section 1, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-616) · [All questions](../../../README.md)
