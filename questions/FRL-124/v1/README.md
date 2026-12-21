# How fast can linear SARSA approach a bounded region without projection?

FRL-124 · Revision 1 · Open question · Posed 14 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-124.html)

Optimization › Temporal-difference control · Linear SARSA · Finite-time weight error

A SARSA agent learns from the actions it actually takes, while its changing value estimates also change which actions it takes. How quickly can its weights settle into a bounded region without a rule that forcibly keeps them there?

## Formulation

Take a finite MDP with discount γ in (0,1), bounded deterministic rewards r(s,a), and full-column-rank feature matrix X of norm one. A globally Lipschitz rule maps score tables to policies. Every policy in the closure of its outputs has full action support and an ergodic chain. Write π_w for the policy from Xw and xₜ for the features of (Sₜ,Aₜ). From fixed w₀ and any initial state law, sample A₀ using π_w₀. After each reward and next state, sample Aₜ₊₁ from π_wₜ and add αₜxₜ(Rₜ₊₁+γxₜ₊₁ᵀwₜ−xₜᵀwₜ) to wₜ without projection. Use αₜ=c/(t+t₀)^p with positive c, p in (1/2,1), and sufficiently large t₀. Assume the frozen-policy TD solution map satisfies the bound L_w below one in Equation 23. Its self-consistent fixed point is w*.

$$
\mathbb E\|w_t-w^*\|_2\le R_{\rm proj}+O(t^{-p/2}\log t)
$$

Does the unprojected last iterate attain this bound for every such instance? For the editorial benchmark, take any fixed admissible projection radius containing w₀ and the paper’s bound on frozen-policy solutions. Let R_proj be the region radius that Theorem 4.4 guarantees with that projection radius. The update itself uses no projection. The expectation is over the single trajectory.

## What the evidence establishes

- **Zhang et al. · 3 Jul 2023** · [Theorem 4.4, p. 7](<https://proceedings.mlr.press/v202/zhang23al/zhang23al.pdf#page=7>) — Under the stated smallness and regularity conditions, projected SARSA has the displayed rate to a region in expected Euclidean error.
- **Gordon · Nov 2000** · [Theorem 1, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2000/file/04df4d434d481c5bb723be1b6df1ee65-Paper.pdf#page=4>) — Without projection, a version that keeps the behavior policy fixed throughout each sampled trajectory eventually approaches a bounded region almost surely.
- **Melo et al. · 7 Nov 2026** · [Section 3.2, Theorem 2, p. 6](<https://arxiv.org/pdf/2611.10981v1#page=6>) — Stepwise SARSA without projection converges almost surely under a sufficiently small Lipschitz constant for the policy itself. The guarantee is asymptotic.
- **Zou et al. · Dec 2019** · [Theorem 1, p. 5](<https://proceedings.nips.cc/paper_files/paper/2019/file/9f9e8cba3700df6a947a8cf91035ab84-Paper.pdf#page=5>) — A projected stepwise method attains a finite-sample rate to a point under a stronger small-Lipschitz condition that also depends on the projection radius.

The behavior policy changes after each transition. Freezing the policy through an episode or evaluating a fixed policy changes the data law.

## Source

Shangtong Zhang, Remi Tachet Des Combes, Romain Laroche · [On the Convergence of SARSA with Linear Function Approximation](<https://proceedings.mlr.press/v202/zhang23al/zhang23al.pdf#page=9>) · ICML 2023, PMLR 202 · Section 7, final convergence question, p. 9.

[Original formulation · arXiv 2202.06828v1, PDF p. 16](<https://arxiv.org/pdf/2202.06828v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-124) · [All questions](../../../README.md)
