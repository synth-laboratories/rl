# Can downstream-dependent policy updates attain minimax regret with full reward feedback?

FRL-460 · Revision 1 · Open question · Posed 12 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-460.html)

Learning theory › Adversarial policy learning · Known-dynamics episodic MDP · Regret

Learning with complete reward tables permits regret guarantees based on occupancy optimization. Can backward policy learning attain the same horizon dependence using only the current and later transition rows?

## Formulation

Consider an H-step episodic MDP with S total decision states in H disjoint layers, A actions per state, a fixed initial state and a known fixed transition kernel P from each layer to the next. An oblivious adversary chooses K reward tables r_k(s,a) in [0,1]. Before each episode k the learner selects a Markov policy π_k and then observes the entire table r_k. Let V_k^π be expected episode reward from the initial state and set R_K=max_π Σ_k V_k^π−Σ_k V_k^{π_k}, maximizing over fixed Markov policies. For a fixed start, past reward tables and internal random seed, π_k(·|s) at layer h must be identical for any two kernels agreeing on all outgoing rows at layers h through H, with the same state and action sets.

$$
\mathbb E[R_K]\le\widetilde O(H\sqrt K)
$$

Can one algorithm using polynomially many arithmetic operations in H,S,A,K guarantee the displayed expected regret for every kernel and oblivious reward sequence, with logarithmic factors allowed in H,S,A,K? Expectations over transitions are already in the values. Only past full reward tables and internal randomness enter the updates besides the allowed model information. The fixed-seed policy invariance is an editorial sufficient version of the authors’ downstream value-measurability requirement. Expected regret allows randomized algorithms such as the backward follow-the-perturbed-leader methods discussed by the authors.

## What the evidence establishes

- **Schlisselberg et al. · 12 Nov 2026** · [Corollary 4.1 and Theorem 4.2 (p. 9), p. 8](<https://arxiv.org/pdf/2611.17469v1#page=8>) — Downstream-dependent VOPO attains regret of order √(H³K log A). Their general full-information lower bound has order H√(K min{H log A, log(AS/H)}) for sufficiently many episodes. This leaves a horizon gap for moderate state counts.
- **Zimin & Neu · Dec 2013** · [Theorem 2, p. 7](<https://proceedings.neurips.cc/paper/2013/file/68053af2923e00204c3ca7c6a3150cf7-Paper.pdf#page=7>) — O-REPS achieves expected regret of order H√(K log(SA/H)) in its state-count convention through global optimization over occupancy measures. Its constraint set involves transition rows throughout the MDP.
- **Wang & Dong · 21 Aug 2020** · [Theorem 1 and Algorithm 1, p. 2](<https://arxiv.org/pdf/2008.09251v1#page=2>) — Backward planning on perturbed cumulative rewards provides an efficient follow-the-perturbed-leader algorithm with regret of order H²√(K log(SA)) in its state-count convention. Its horizon dependence is worse than the target.
- **Li & Tsuchiya · 26 Nov 2026** · [Theorem 5.1, with Algorithm 1 on pp. 5–7, p. 9](<https://arxiv.org/pdf/2611.36511v1#page=9>) — In the separate unknown-transition setting, global occupancy FTRL attains the leading minimax bandit-feedback rate H√(SAK) with high probability, up to logarithmic factors and a polynomial burn-in. This does not give a guarantee for downstream-dependent known-model updates.

Global occupancy methods already give the target known-model full-information regret when policies may depend on the entire transition kernel.

## Source

Ofir Schlisselberg, Alon Cohen, Yishay Mansour · [Improved Regret via Variance-Aware Policy Optimization in Adversarial MDPs](<https://arxiv.org/pdf/2611.17469v1#page=12>) · arXiv 2611.17469v1 · Section 6, first paragraph, with downstream interface in Section 5, pp. 11–12 and model in Section 2, p. 4, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-460) · [All questions](../../../README.md)
