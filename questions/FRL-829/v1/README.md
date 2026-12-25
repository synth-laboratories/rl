# Under Asadi et al.'s changing-objective optimization paradigm for TD, does semi-gradient TD enjoy free monotonic residual descent, and how does it extend to stochastic K-step and non-convex neural TD?

FRL-829 · Revision 1 · Open question · Adapted from the formulation of 30 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-829.html)

Optimization › Changing-objective optimization theory for TD · Semi-gradient K-step TD framed as iterative two-argument objective minimization · Monotonic residual descent, (Φ, D) stability, stochastic K-step and non-convex Deep TD

Reframing semi-gradient TD as minimizing a changing two-argument objective H(θ, w) yields global linear contraction whenever the optimization force dominates the target force (η = F_θ / F_w strictly less than 1), bypassing classical operator contraction. Yet monotonic decay of the TD gradient residual ‖∇_w H(θ_t, θ_t)‖, multi-dimensional (Φ, D) characterization, stochastic K-step updates, and non-convex neural extensions remain open.

## Formulation

Model K-step semi-gradient TD as θ_{t+1} = w_{t,K} with w_{t,k+1} = w_{t,k} − α ∇_w H(θ_t, w_{t,k}) from w_{t,0} = θ_t, where H(θ, w) is F_w-strongly convex and L-smooth in predictor w and has F_θ-Lipschitz gradient sensitivity in frozen target θ. With κ = F_w / L and η = F_θ / F_w strictly below 1, step size α = 1/L contracts parameter distance at rate σ_K = √((1 − κ)^K (1 − η^2) + η^2) strictly below 1 for every K ≥ 1.

$$
\eta=\frac{F_\theta}{F_w}<1\implies\bigl\|\nabla_w H(\theta_{t+1},\theta_{t+1})\bigr\|\le\bigl\|\nabla_w H(\theta_t,\theta_t)\bigr\|\ \forall t,\qquad \text{stochastic }K>1\text{ and non-convex }H.
$$

Addressing Open Questions I–IV of Asadi et al.: (I) whenever η = F_θ / F_w is strictly less than 1, does vanilla semi-gradient TD automatically decrease the gradient residual norm ‖∇_w H(θ_t, θ_t)‖ monotonically at every step (matching Gradient TD for free)? (II) What multi-dimensional condition on feature matrix Φ and off-policy sampling distribution D ensures η strictly below 1? (III) Does the σ_K contraction extend to stochastic and Markovian K-step minibatch updates? (IV) Can F_w-strong convexity be replaced by non-convex PL or neural conditions to prove convergence of Deep TD?

## What the evidence establishes

- **Sutton et al. · 21 Apr 2015** · [Sections 2–4, pp. 4–9, p. 6](<https://arxiv.org/pdf/1503.04269v2#page=6>) — Stabilizes off-policy linear TD via emphatic state weighting within the classical positive-definite operator framework, without extending to non-quadratic losses or non-convex objectives.
- **Asadi et al. · 8 Nov 2023** · [Proposition 5 and Theorem 3, pp. 7–8, and Section 8, Open Questions I–IV, p. 10, p. 10](<https://arxiv.org/pdf/2306.17750v2#page=10>) — Establishes global σ_K parameter contraction for deterministic strongly-convex changing-objective TD whenever η = F_θ / F_w is strictly below 1, and explicitly poses Open Questions I–IV.
- **Settai et al. · 14 Oct 2026** · [Sections 1–4, Theorems 1–2, pp. 1–8, p. 8](<https://arxiv.org/pdf/2610.20014v1#page=8>) — Adapts the changing-objective optimization-versus-target-force principle to continuous-time population mean-field Langevin TD under ρτ strictly exceeding L_p, without resolving discrete-time Open Questions I–IV.

Deterministic parameter-distance contraction under global strong convexity in w, one-dimensional feature characterizations, classical on-policy L_2(d^π) operator contractions, or continuous-time population mean-field PDE analyses do not settle Open Questions I–IV.

## Source

Kavosh Asadi, Shoham Sabach, Yao Liu, Omer Gottesman, Rasool Fakoor · [TD Convergence: An Optimization Perspective](<https://arxiv.org/pdf/2306.17750v2#page=10>) · NeurIPS 2023 · arXiv 2306.17750v2 · Proposition 5 and Theorem 3, pp. 7–8, and Section 8, Open Questions I–IV, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-829) · [All questions](../../../README.md)
