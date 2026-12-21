# When does a fixed learning rate leave a square-root bias?

FRL-080 · Revision 1 · Open question · Posed 14 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-080.html)

Optimization › Stationary learning bias · Constant-step stochastic updates · Stationary mean error

Using the same step size indefinitely can leave a systematic error after transients have passed. When does that error shrink only as the square root of the step size?

## Formulation

Run θₜ₊₁ = θₜ + α(T̃(Xₜ,θₜ) − θₜ) in finite dimensions with constant α and an exogenous, uniformly ergodic Markov chain Xₜ. The random map T̃ is uniformly Lipschitz and bounded at θ∗. Its stationary mean T is contractive, with fixed point θ∗ and one-sided directional derivative H there. For small α assume the joint chain converges to a unique stationary law, with geometric 2-Wasserstein convergence of the iterate marginal after the mixing threshold in Assumption 3. Let θ∞⁽ᵅ⁾ have that stationary marginal and let Σₕ be the long-run covariance of T̃(Xₜ,θ∗) − θ∗, possibly singular. Work in the nonlinear H regime under Assumptions 1–3 and 5.

$$
\lim_{\alpha\downarrow 0}\frac{\mathbb E\theta_\infty^{(\alpha)}-\theta^*}{\sqrt{\alpha}}\ne 0
$$

The limit exists. Within the nonlinear directional regime, what additional structural conditions on H and Σₕ are necessary for it to be nonzero? The conditions should be checkable from the directional update and the noise covariance. Restricting to nonlinear H sharpens the authors’ necessity question.

## What the evidence establishes

- **Zhang & Xie · 14 Sept 2026** · [Equation (14) and Corollary 2, p. 16](<https://arxiv.org/pdf/2609.14922v1#page=16>) — The limiting scaled stationary mean gives the coefficient. Positive definite long-run noise covariance and a nonsingleton Fenchel subdifferential or superdifferential at zero in a coordinate of H suffice.
- **Zhang et al. · 12 Sept 2026** · [Theorem 3, pp. 15–16, p. 15](<https://arxiv.org/pdf/2404.06023v3#page=15>) — For independent noise, a coordinate with the same property at zero and nonsingular noise suffice. Differentiability of the mean map at the fixed point makes the square-root coefficient vanish.
- **Zhang & Xie · 14 Sept 2026** · [Corollary 5, p. 23](<https://arxiv.org/pdf/2609.14922v1#page=23>) — For asynchronous Q-learning, tied optimal actions and positive definite equilibrium-noise covariance force square-root bias under the paper’s behavior-policy conditions.
- **Huo et al. · Dec 2024** · [Theorem 4.6, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2024/file/2676109d49d1eb26d6bc584a8f556305-Paper-Conference.pdf#page=7>) — With smooth Markovian updates, the first-order bias is linear in the step size. Its coefficient separates memory, curvature and their interaction.

This concerns the mean error after reaching stationarity at fixed α. A decreasing step schedule changes the limiting experiment.

## Source

Yixuan Zhang, Qiaomin Xie · [Steady-State Convergence of Stochastic Approximation](<https://arxiv.org/pdf/2609.14922v1#page=26>) · arXiv 2609.14922v1 · Section 9, necessary conditions for bias, p. 26.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-080) · [All questions](../../../README.md)
