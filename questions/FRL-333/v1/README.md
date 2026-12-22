# Can linear-memory continuing learning attain optimal discounted regret from the first step?

FRL-333 · Revision 1 · Open question · Posed 24 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-333.html)

Exploration › Memory-efficient exploration · Continuing discounted MDP · High-probability regret

Discounted Q-learning can achieve the minimax square-root regret rate for its sequence of stationary policies, using linear tabular memory. Its current guarantee needs many steps before that rate applies as the discount factor approaches one.

## Formulation

Consider an unknown discounted Markov decision process with S states, A actions, fixed transition kernel, deterministic rewards in [0,1] and known discount γ in (0,1). Set B=1/(1−γ). Starting at an arbitrary state, a learner interacts along one trajectory for T steps without resets or arbitrary simulator queries. At each step t it selects a stationary Markov policy π_t using observations to date, samples the action from that policy at the current state s_t, and observes the reward and successor. Write R_T for the sum of V*(s_t)−V^{π_t}(s_t), where each V is the expected infinite discounted return. Use O(SA) ordinary tabular memory words. The learner may know T and confidence δ.

$$
R_T\le \widetilde O\!\left(\min\{BT,\sqrt{SAB^3T}\}\right)
$$

Can one algorithm guarantee this bound with probability at least 1−δ for every model, starting state and positive integer T? Only logarithmic factors in S, A, B, T and the reciprocal confidence are concealed. This full-range rate specifies the authors’ desired reduction in effective-horizon burn-in. The conventional tabular word count includes all working memory, retained observations and the current policy. A reward or value, a count and an index each occupy one word. The word count is uniform in T, and it permits compressed models. Using one arbitrary-precision scalar as an encoded history falls outside this storage convention.

## What the evidence establishes

- **He et al. · 3 Jan 2022** · [Theorems 4.3, 4.5 and Remarks 4.4, 4.6, p. 6](<https://arxiv.org/pdf/2010.00587v3#page=6>) — A model-based algorithm achieves the square-root rate for a related regret that evaluates the changing future algorithm. Its threshold is of order S³A²B⁴ steps, up to logarithms, when SA is at least of order B. The lower benchmark there also uses this alternative regret definition.
- **Ji & Li · 12 Dec 2023** · [Theorem 1 and equations (9)–(11), p. 11](<https://arxiv.org/pdf/2305.15546v2#page=11>) — A model-free, linear-memory algorithm attains the desired square-root term for the displayed policy regret plus an additive term of order SAB⁸, up to logarithms. The leading term dominates after order SAB¹³ steps.
- **Singh et al. · 15 May 2026** · [Theorems 4.2 and 4.4 (PDF pp. 9–10), Appendix F.3 (p. 35), p. 9](<https://arxiv.org/pdf/2602.16274v2#page=9>) — Under recurrence assumptions, Boltzmann Q-learning and smoothed ε-greedy Q-learning have finite-time analyses for normalized regret based on the changing future algorithm. The former has nearly linear gap-dependent bounds for small gaps. The latter’s exponent can approach 9/10.
- **Chen et al. · 30 Oct 2026** · [Section 5.4.3, final paragraph, p. 143 in printed numbering, p. 147](<https://arxiv.org/pdf/2610.41903v1#page=147>) — The October 2026 monograph identifies full-range minimax regret for general online discounted learning as an open problem. The present question further imposes the linear-memory and stationary-policy regret requirements.

The storage constraint concerns peak working memory, including retained data. A generative model or a regret metric evaluating the changing future algorithm changes the question.

## Source

Xiang Ji, Gen Li · [Regret-Optimal Model-Free Reinforcement Learning for Discounted MDPs with Short Burn-In Time](<https://arxiv.org/pdf/2305.15546v2#page=15>) · arXiv 2305.15546v2 · Section 6, Discussion, p. 15.

[Original formulation · May 2023 preprint, p. 15](<https://arxiv.org/pdf/2305.15546v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-333) · [All questions](../../../README.md)
