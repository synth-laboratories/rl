# Can deep TD converge from a wide neighborhood without projecting its weights?

FRL-117 · Revision 1 · Conjecture · Posed 1 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-117.html)

Optimization › Neural policy evaluation · Unprojected TD(0) · Basin of value convergence

A value network can update its own features with temporal-difference learning. How far from a correct solution can training start and still converge without a step that constrains the weights?

## Formulation

Take a fixed policy inducing a finite ergodic chain P with stationary law μ, bounded state rewards r and discount γ. Draw fresh independent transitions S∼μ, S′∼P(S,·) and encode states as unit-bounded vectors. Use L≥2 hidden layers of width m with smooth Lipschitz activation and normalization 1/√m at each layer, and a fixed readout bᵀx_L/√m with |bᵢ|≤1. Assume an exact realization θ★ with layer operator norms O(√m) and a width-independent lower eigenvalue bound on m times its state-value Jacobian row Gram matrix. Update θ by η/(t+1) times [r(S)+γVθ(S′)−Vθ(S)]∇θVθ(S), without projection.

$$
\Pr(E)\ge 1-\delta,\qquad \lim_{t\to\infty}\mathbb E[\|V_{\theta_t}-V^\pi\|_{L^2(\mu)}^2\mid E]=0
$$

For fixed depth and every δ in (0,1), are there width-independent radii c√m and C√m so that, for every sufficiently large m and start within c√m of θ★, a choice of η gives both conclusions? Let E be the event that all iterates stay within C√m of θ★, using the Euclidean norm of all layer weights. The scaled row Gram assumption and conditional mean-square prediction error specify an editorial benchmark for the authors’ conjecture.

## What the evidence establishes

- **Tian et al. · May 2023** · [Theorem 3.1, p. 7](<https://open.bu.edu/bitstreams/8c00eb63-91f7-4f90-b371-75da1448e6be/download#page=7>) — With a fixed-radius projection and multiple hidden layers, the paper bounds average prediction error through optimization, approximation and width terms.
- **Cayci et al. · 6 Aug 2021** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2103.01391v3#page=5>) — Projection-free TD attains a prescribed accuracy after a finite run with a wide one-hidden-layer ReLU network.
- **Ke et al. · 7 May 2024** · [Theorem 3.6, with Algorithm 1 on p. 4, p. 6](<https://arxiv.org/pdf/2405.04017v1#page=6>) — Projected deep TD gives a finite-time rate for a fixed policy under Markov sampling with a local feature-covariance condition.
- **Lee & Orabona · 7 Jun 2026** · [Theorem 4.2, p. 7](<https://arxiv.org/pdf/2506.01052v3#page=7>) — Unprojected TD with fixed linear features has an averaged-iterate error bound under Markov sampling that avoids inverse curvature in its leading rate.

The guarantee concerns the direct TD update over arbitrarily long time with moving multilayer weights.

## Source

Haoxing Tian, Ioannis Ch. Paschalidis, Alex Olshevsky · [On the Performance of Temporal Difference Learning With Neural Networks](<https://open.bu.edu/bitstreams/8c00eb63-91f7-4f90-b371-75da1448e6be/download#page=10>) · ICLR 2023, institutional copy · Section 6, conjecture on the unprojected update, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-117) · [All questions](../../../README.md)
