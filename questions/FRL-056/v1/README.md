# Can a controller tell when good decisions also teach it enough?

FRL-056 · Revision 1 · Open question · Posed 17 Jan 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-056.html)

Exploration › Adaptive control · Nonlinear dynamics · Expected regret

Sometimes the best controller naturally visits states that reveal the dynamics. Can a learner benefit from that information without knowing in advance whether it will be there?

## Formulation

Observe the state in N reset episodes of length T. Costs are known and x′ = f(x,u,φ) + w, with known f, unknown bounded parameter φ and independent isotropic Gaussian noise. Use Wang et al.’s Assumptions 1–4 on smooth dynamics, deterministic policies, cost moments and the optimum. Supply the starting policy in Assumption 7 with Łojasiewicz exponent 1/2. Regret compares cumulative cost with the best policy in their parametric class. Under that optimal policy let Jₜ be the derivative of f in φ at step t and define

$$
\lambda=\lambda_{\min}\mathbb E\biggl[\frac{1}{T}\sum_{t=1}^T J_t^\top J_t\biggr].
$$

Can a single algorithm, given no excitation threshold, achieve expected regret at most polylogarithmic in N for positive λ and order √N up to logarithms otherwise? The fast bound may depend on λ.

## What the evidence establishes

- **Wang et al. · 11 Apr 2025** · [Theorem 3 and Corollary 4, p. 8](<https://arxiv.org/pdf/2501.10261v2#page=8>) — The fast guarantee uses a supplied lower bound on excitation under the optimal policy.
- **Wang et al. · 11 Apr 2025** · [Appendix A, Assumption 7 and Theorem 5, p. 16](<https://arxiv.org/pdf/2501.10261v2#page=16>) — A stronger condition on the starting policy permits a square-root guarantee without assuming an informative optimum.
- **Wang et al. · Jun 2025** · [Section 5, p. 10](<https://raw.githubusercontent.com/mlresearch/v283/main/assets/wang25b/wang25b.pdf#page=10>) — The conference version asks for a learner that adapts its experiments to the information available.
- **Vignola et al. · 16 Nov 2026** · [Theorems 4–5, pp. 7–9, p. 7](<https://arxiv.org/pdf/2611.21927v1#page=7>) — Later work identifies fast rates for a linear quadratic regulator on one trajectory under an identifiability condition.

The comparison holds the starting policy assumptions fixed. The learner must adapt to the information supplied by the optimal controller in a nonlinear system.

## Source

James Wang, Bruce D. Lee, Ingvar Ziemann, Nikolai Matni · [Logarithmic Regret for Nonlinear Control](<https://raw.githubusercontent.com/mlresearch/v283/main/assets/wang25b/wang25b.pdf#page=10>) · L4DC 2025 · Section 5, final paragraph, p. 10.

[Original formulation · 2025 preprint, p. 12](<https://arxiv.org/pdf/2501.10261v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-056) · [All questions](../../../README.md)
