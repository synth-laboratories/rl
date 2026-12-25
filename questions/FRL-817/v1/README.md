# Can model-free Natural Actor-Critic attain the minimax Õ(Δ_T^(1/3) T^(2/3)) dynamic regret in non-stationary average-reward MDPs?

FRL-817 · Revision 1 · Conjecture · Adapted from the formulation of 23 Apr 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-817.html)

Optimization › Model-free non-stationary Natural Actor-Critic · Uniformly ergodic infinite-horizon average-reward non-stationary MDPs · Dynamic regret gap between Δ_T^(1/6) T^(5/6) and minimax Δ_T^(1/3) T^(2/3)

Single-loop model-free Natural Actor-Critic (NS-NAC and parameter-free BORL-NS-NAC) achieves Õ(|S|^(1/2) |A|^(1/2) Δ_T^(1/6) T^(5/6)) dynamic regret in uniformly ergodic non-stationary average-reward MDPs, leaving a wide gap above the Ω(|S|^(1/3) |A|^(1/3) Δ_T^(1/3) T^(2/3)) lower bound. The authors conjecture that this gap is an analytical artifact of NAC's actor–critic norm mismatch.

## Formulation

Consider an infinite-horizon average-reward non-stationary MDP {M_t = (S, A, P_t, r_t)}_{t=0}^{T−1} satisfying uniform ergodicity across policies and environments with total variation budget Δ_T = Σ_{t=0}^{T−1} (‖r_{t+1} − r_t‖_∞ + ‖P_{t+1} − P_t‖_∞). Model-free single-loop two-timescale Natural Actor-Critic with periodic restarts (NS-NAC) and its parameter-free BORL wrapper track instantaneous optimal average return J_t^(π_t*) without estimating transition models.

$$
\Omega\bigl(|S|^{1/3}|A|^{1/3}\Delta_T^{1/3}T^{2/3}\bigr)\le\inf_{\mathrm{NAC}}\mathbb{E}\Bigl[\sum_{t=0}^{T-1}(J_t^{\pi_t^*}-r_t)\Bigr]\le\widetilde{O}\bigl(|S|^{1/2}|A|^{1/2}\Delta_T^{1/6}T^{5/6}\bigr).
$$

Does a refined analysis or single-loop model-free policy-gradient / Natural Actor-Critic algorithm attain the minimax-optimal Õ(poly(|S|, |A|) Δ_T^(1/3) T^(2/3)) dynamic regret in non-stationary average-reward MDPs (both with known Δ_T and parameter-free), resolving the mismatch between the actor's L_2/L_∞ critic-error requirement and TD's squared-norm control—or does an inherent separation prevent single-loop model-free actor-critic from matching model-based T^(2/3) tracking?

## What the evidence establishes

- **Mao et al. · 7 Oct 2020** · [Theorems 1–3, pp. 6–10, p. 9](<https://arxiv.org/pdf/2010.03161v1#page=9>) — Establishes the fundamental Δ^(1/3) T^(2/3) minimax dynamic-regret scaling for non-stationary tabular MDPs using value-based restarts.
- **Wei & Luo · 5 Sept 2021** · [Table 1, p. 2, and Section 4.2, p. 11, p. 11](<https://arxiv.org/pdf/2102.05406v3#page=11>) — Demonstrates that model-based MASTER-UCRL attains the sharp Õ(Δ^(1/3) T^(2/3)) dynamic regret in infinite-horizon average-reward MDPs via Extended Value Iteration when D_max is known.
- **Jali et al. · 23 Apr 2025** · [Section 5.2, Theorems 5.3–5.4, Gap between Bounds, and Theorem 6.1, p. 6, p. 6](<https://arxiv.org/pdf/2504.16415v1#page=6>) — Proves Õ(|S|^(1/2) |A|^(1/2) Δ_T^(1/6) T^(5/6)) dynamic regret for model-free NS-NAC and BORL-NS-NAC and explicitly conjectures that Õ(Δ_T^(1/3) T^(2/3)) is attainable.

Model-based algorithms relying on transition estimation and Extended Value Iteration, stationary average-reward actor-critic convergence bounds, or episodic reset-based non-stationary policy-optimization rates do not settle the single-loop model-free average-reward NAC conjecture.

## Source

Neharika Jali, Eshika Pathak, Pranay Sharma, Guannan Qu, Gauri Joshi · [Natural Policy Gradient for Average Reward Non-Stationary RL](<https://arxiv.org/pdf/2504.16415v1#page=6>) · arXiv 2504.16415v1 · Section 5.2, Theorems 5.3–5.4, Gap between Bounds, and Theorem 6.1, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-817) · [All questions](../../../README.md)
