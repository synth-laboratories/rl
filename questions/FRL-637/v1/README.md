# What is the exact dimension exponent in dynamic regret for non-stationary linear bandits with general time-varying action sets?

FRL-637 · Revision 1 · Open question · Adapted from the formulation of 3 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-637.html)

Exploration › Non-stationary linear bandits · Time-varying compact action sets · Minimax dimension exponent

A July 2026 misspecification reduction broke the T^(3/4) barrier for non-stationary linear bandits with arbitrary time-varying decision sets, reaching Õ(d^(5/6) P_T^(1/3) T^(2/3)). Does the optimal minimax dimension exponent equal 2/3, or do changing decision sets force a strictly larger power of d?

## Formulation

Consider a d-dimensional non-stationary linear bandit over T rounds. At each round t, an adversary reveals an arbitrary compact decision set A_t in the unit Euclidean ball of R^d, the learner selects x_t in A_t, and observes y_t = ⟨θ_t, x_t⟩ + η_t with conditionally 1-subgaussian noise η_t. The oblivious parameter path θ_1, …, θ_T in the unit ball obeys total variation budget ∑_{t=1}^{T−1} ||θ_{t+1} − θ_t||_2 ≤ P_T. Dynamic regret is DReg_T = ∑_{t=1}^T (max_{x in A_t} ⟨θ_t, x⟩ − ⟨θ_t, x_t⟩).

$$
\Omega\!\left(d^{2/3} P_T^{1/3} T^{2/3}\right) \le \inf_{\mathrm{alg}}\sup_{\{\theta_t\}:P_T} \mathbb{E}[\mathrm{DReg}_T] \le \widetilde{O}\!\left(d^{5/6} P_T^{1/3} T^{2/3}\right).
$$

Pin down the exact minimax dimension exponent α in [2/3, 5/6] for non-stationary linear bandits with arbitrary compact round-specific decision sets A_t, and determine whether a parameter-free algorithm (not knowing P_T) can attain Õ(d^(2/3) P_T^(1/3) T^(2/3)).

## What the evidence establishes

- **Wei & Luo · 10 Feb 2021** · [Theorem 5, p. 15, p. 15](<https://arxiv.org/pdf/2102.05406v1#page=15>) — Provides a parameter-free black-box non-stationarity wrapper via MASTER for linear and tabular learners without prior knowledge of P_T.
- **Hu et al. · 3 Jul 2026** · [Theorem 2, p. 16, and Section 5, Conclusion, p. 17, p. 17](<https://arxiv.org/pdf/2607.02891v1#page=17>) — Proves Õ(d^(5/6) P_T^(1/3) T^(2/3)) dynamic regret for general time-varying decision sets via misspecification reductions and explicitly poses closing the d^(1/6) gap to d^(2/3).

Fixed action sets or orthogonality assumptions on A_t are excluded. The gap specifically concerns the d^(1/6) factor separating the blockwise misspecification upper bound from the Ω(d^(2/3) P_T^(1/3) T^(2/3)) lower bound.

## Source

Zihao Hu, Yuan Yao, Jiheng Zhang, Zhengyuan Zhou · [Dynamic Regret for Non-Stationary Linear Bandits via Misspecification Reductions](<https://arxiv.org/pdf/2607.02891v1#page=17>) · arXiv 2607.02891v1 · Section 5, Conclusion, pp. 16–17, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-637) · [All questions](../../../README.md)
