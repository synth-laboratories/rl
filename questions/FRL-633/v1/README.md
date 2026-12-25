# Can an ERM-oracle-efficient local-simulator RL algorithm work under plain coverability and optimal action-value realizability?

FRL-633 · Revision 1 · Open question · Adapted from the formulation of 26 Apr 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-633.html)

Exploration › Local simulator RL · Plain coverability and Q*-realizability · ERM oracle complexity

With local simulator resets, SimGolf learns in polynomially many queries under plain coverability and Q^*-realizability but requires intractable global optimization, while Recursive Value Function Search is ERM-oracle-efficient only under the strictly stronger pushforward coverability assumption. Can an oracle-efficient algorithm drop pushforward coverability?

## Formulation

Consider an episodic MDP with arbitrary state space S, A actions, horizon H, rewards in [0, 1], and a value-function class F = F_1 × … × F_H satisfying Q^*-realizability (Q_h^* in F_h for every h, with no Bellman completeness). Assume plain all-policy coverability C_cov = max_h inf_{μ_h} sup_{π, s, a} d_h^π(s, a) / μ_h(s, a) is finite, while pointwise pushforward coverability C_push may be infinite. The learner has local simulator access (resetting to any previously visited state) and black-box access to an offline least-squares ERM oracle over F.

$$
V^*(s_1) - V^{\widehat\pi}(s_1) \le \varepsilon,\qquad N_{\mathrm{sim}},\ N_{\mathrm{ERM}} \le \operatorname{poly}(C_{\mathrm{cov}}, H, A, \log|\mathcal{F}|, \varepsilon^{-1}, \log\delta^{-1}).
$$

Under plain coverability C_cov and Q^*-realizability alone, does there exist a local-simulator RL algorithm making polynomially many simulator queries and offline ERM oracle calls to output an ε-optimal policy with probability at least 1 − δ, or does removing pushforward coverability trigger an oracle-complexity lower bound?

## What the evidence establishes

- **Xie et al. · 9 Oct 2022** · [Section 3.1, Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/2210.04157v1#page=6>) — Introduces all-policy coverability C_cov and proves polynomial sample complexity under Bellman completeness, asking whether completeness can be dropped.
- **Mhammedi et al. · 26 Apr 2024** · [Theorem 3.1, p. 5, and Section 5, p. 14, p. 5](<https://arxiv.org/pdf/2404.15417v2#page=5>) — Proves SimGolf is statistically polynomial with local resets under plain C_cov and Q^*-realizability, whereas oracle-efficient RVFS additionally requires pushforward coverability.

Global nonconvex optimization over F (as in SimGolf) violates ERM-oracle efficiency. Adding Bellman completeness or finite pushforward coverability C_push (as in RVFS) strengthens the structural assumptions and is excluded.

## Source

Zakaria Mhammedi, Dylan J. Foster, Alexander Rakhlin · [The Power of Resets in Online Reinforcement Learning](<https://arxiv.org/pdf/2404.15417v2#page=14>) · arXiv 2404.15417v2 · Section 3.2, p. 5, and Section 5, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-633) · [All questions](../../../README.md)
