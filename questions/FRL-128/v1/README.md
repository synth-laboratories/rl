# Can the gradient certify optimal control from a finite input and output history?

FRL-128 · Revision 1 · Open question · Posed 22 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-128.html)

Optimization › Policy optimization · Linear Gaussian control · Gradient dominance

A controller can combine recent inputs and outputs to act without seeing the underlying state. Does the gradient with respect to those weights tell us how far the controller is from optimal?

## Formulation

Take a known discrete linear plant x_{t+1}=Ax_t+Bu_t+w_t, y_t=Cx_t+v_t, from x_0=0. The centered Gaussian noises are independent and white. The process covariance is positive semidefinite and the measurement covariance is positive definite. The plant is stabilizable and observable. The cost uses positive definite weights Q and R on y_t and u_t. For fixed L, let z_t concatenate the preceding L inputs and outputs and set u_t=Kz_t. Assume the plant and a minimal realization of the optimal strictly causal controller are L-step observable. Let the nonempty gain set consist of all K with the Schur-stable lifted closed loop of Equation (18). Let J(K) be the exact infinite-run average expected quadratic cost and J* its minimum over that set.

$$
J(K)-J^\star\le c\,\|\nabla_K J(K)\|_F^2\qquad\text{for every stabilizing }K
$$

For each plant, noise law, weights and admissible L, can one finite constant bound the cost gap by the squared gradient norm for every stabilizing gain? This global inequality specifies a reading of the authors’ question. The derivative uses every entry in the original history gain.

## What the evidence establishes

- **Sadamoto & Tanaka · 22 Oct 2025** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2510.19141v1#page=4>) — When the length suffices for observability, the gain class attains the optimal cost of the dynamic controller.
- **Sadamoto & Tanaka · 22 Oct 2025** · [Theorem 2, p. 6](<https://arxiv.org/pdf/2510.19141v1#page=6>) — Adding isotropic noise to the lifted dynamics gives convergence to approximate stationarity for the original objective under an assumption on the eigenvalues at the stability boundary.
- **Fallah et al. · 21 Oct 2026** · [Lemma 5, with Assumption 2 on p. 3 and Lemma 3 on p. 4, p. 6](<https://arxiv.org/pdf/2507.09026v2#page=6>) — The infinite-history cost satisfies a gradient bound on a reachable sublevel under a Kalman row-space restriction. Its finite-history approximation uses the current output and has a truncation error.
- **Sadamoto & Nakamata · 19 Dec 2023** · [Lemma 8, with Theorem 2 on p. 5, p. 4](<https://arxiv.org/pdf/2312.12173v1#page=4>) — Randomizing the control input yields a gradient bound for the perturbed input–output-history objective.

The gain may use each past input and output without a row-space restriction. The current output and any added exploration noise are absent from the policy being evaluated.

## Source

Tomonori Sadamoto, Takashi Tanaka · [Policy Gradient Method for LQG Control via Input-Output-History Representation: Convergence to O(ε)-Stationary Points](<https://arxiv.org/pdf/2510.19141v1#page=4>) · arXiv 2510.19141v1 · Section 3.3, after Theorem 1, with Equations (16) and (18), p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-128) · [All questions](../../../README.md)
