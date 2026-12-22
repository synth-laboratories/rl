# Do realizability and coverage suffice for online exploration?

FRL-001 · Revision 3 · Preprint claim · Posed 23 Apr 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-001.html)

Exploration › Function approximation · Online RL · Episodes

Suppose a learner can represent the optimal action values and every policy’s visits are well covered. Can it learn from ordinary episodes alone?

## Formulation

In an H-step MDP, rewards lie in [0,1] at each step, the action set A is finite and episodes start from a fixed distribution. Transitions and rewards may vary by stage. A known finite class Q contains the optimal action values at each stage. Here dₕ is the state-action distribution at stage h, and π ranges over all stochastic Markov policies. The learner receives a bound on the coefficient but cannot sample the reference distributions or reset to intermediate states.

$$
C_{\rm cov}=\max_h\inf_{\mu_h}\sup_\pi \left\|d_h^\pi/\mu_h\right\|_\infty
$$

Can an algorithm return a policy within ε of optimal expected return, with probability at least 1 − δ over training, using polynomially many episodes in H, |A|, C_cov, 1/ε and log(|Q|/δ)? Computation is unrestricted. Mhammedi, Foster and Rakhlin conjecture that this guarantee fails in general.

## What the evidence establishes

- **Mhammedi et al. · 26 Apr 2024** · [Theorem 3.1, p. 5](<https://arxiv.org/pdf/2404.15417v2#page=5>) — SimGolf gives a polynomial bound using both full episodes and resets to previously visited states. It counts both kinds of queries.
- **Amortila et al. · 4 Jun 2024** · [Theorem 3.2, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — A supplied class of occupancy ratios suffices for an online guarantee. The discussion after Theorem 3.2 also asks about dropping this extra requirement for the greedy policy class.
- **Xie et al. · 9 Oct 2022** · [§3.1 after Theorem 1, p. 6](<https://arxiv.org/pdf/2210.04157v1#page=6>) — Xie and coauthors asked in 2022 whether Bellman completeness could be dropped. Their coverage coefficient ranges over greedy policies induced by a function class. The later negative conjecture concerns coverage of every stochastic Markov policy.
- **Yang · 21 Dec 2026** · [Corollary 1, with Theorem 2 on p. 3, p. 4](<https://zenodo.org/records/25379477/files/A%20Sharp%20Accuracy%20Threshold%20for%20Online%20Reinforcement%20Learning%20under%20Coverability.pdf#page=4>) — No. Yang reports that even with two actions and coverability at most three, achieving error 1/4 with probability 2/3 can require order N episodes for N candidate value functions. The horizon grows like the sixth power of log N.

A reset changes the data the learner can collect. A supplied ratio class changes what it knows. The conjecture concerns learners given neither resource.

## Source

Zakaria Mhammedi, Dylan J. Foster, Alexander Rakhlin · [The Power of Resets in Online Reinforcement Learning](<https://arxiv.org/pdf/2404.15417v2#page=6>) · arXiv 2404.15417v2 · §3.2 · conjecture and §5 on p. 14, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-001) · [All questions](../../../README.md)
