# What sets the speed of softmax policy gradient?

FRL-005 · Revision 3 · Open question · Posed 13 May 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-005.html)

Optimization › Softmax policy gradient · Bandits · Reward shortfall

The late error coefficient is known for each fixed bandit. How sharp a guarantee holds from the first iteration?

## Formulation

A K-action bandit has rewards r in [0,1]ᴷ, a unique best action and a gap Δ to the second best. Let K ≥ 2 and Δ positive and at most one. Initialize all logits to zero at t = 1. The policy π is their softmax. The update uses the exact expected-reward gradient with step 2/5.

$$
\theta_{t+1}=\theta_t+\tfrac25\left.\nabla_\theta(\pi_\theta^{\mathsf T}r)\right|_{\theta=\theta_t}
$$

Mei and coauthors asked how far one can narrow the gap between upper and lower error bounds. One finite-time reading asks for the sharp dependence on K and Δ of the supremum of t times the expected reward shortfall, over all t ≥ 1 and all reward vectors with that gap.

## What the evidence establishes

- **Mei et al. · 2 Jun 2022** · [Theorem 3, p. 4](<https://arxiv.org/pdf/2005.06392v3#page=4>) — The uniform-start upper bound on shortfall is 5K²/t for every t ≥ 1.
- **Mei et al. · 2 Jun 2022** · [Theorem 9 and Remark 5, p. 9](<https://arxiv.org/pdf/2005.06392v3#page=9>) — Mei et al. obtained a lower bound of Δ²/(6t) for sufficiently large t.
- **Wang et al. · 22 Oct 2026** · [Theorem 2, (10) · see also (B.13), p. 14, p. 5](<https://arxiv.org/pdf/2503.22244v3#page=5>) — The normalized exact update on a single continuing state with discount zero gives the bandit update. By Theorem 2, t times the shortfall tends to 5(K − 1)/(2K) for each fixed instance. Appendix B.2 gives the suboptimal-action limits.
- **Liu et al. · Nov 2026** · [Theorem 12 and Remark 11 on p. 31, p. 30](<https://www.jmlr.org/papers/volume27/25-1626/25-1626.pdf#page=30>) — For a constant step the eventual lower-bound coefficient can be independent of Δ. The time at which the bound starts may depend on the instance.

This finite-time interpretation isolates the part left by the fixed-instance limit. The number of steps before that limit is accurate can depend on the reward vector. A uniform bound must cover the early steps too.

## Source

Jincheng Mei, Chenjun Xiao, Csaba Szepesvári, Dale Schuurmans · [On the Global Convergence Rates of Softmax Policy Gradient Methods](<https://arxiv.org/pdf/2005.06392v3#page=9>) · arXiv 2005.06392v3 · Remark 5 · bandit example, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-005) · [All questions](../../../README.md)
