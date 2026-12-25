# Can a parameter-free algorithm attain minimax-optimal dynamic regret in infinite-horizon average-reward non-stationary MDPs when L, Δ, and D_max are all simultaneously unknown?

FRL-816 · Revision 1 · Open question · Adapted from the formulation of 10 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-816.html)

Exploration › Parameter-free non-stationary average-reward MDPs · Infinite-horizon communicating non-stationary MDPs with unknown (L, Δ, D_max) · Minimax dynamic regret eliminating the +T^(3/4) overhead

In infinite-horizon communicating non-stationary MDPs, MASTER-UCRL achieves optimal dynamic regret Õ(min{√(LT), Δ^(1/3) T^(2/3)}) whenever the maximum diameter D_max or either non-stationarity measure L or Δ is known. When all three of (L, Δ, D_max) are simultaneously unknown, the best known guarantee degrades by an additive +T^(3/4) penalty.

## Formulation

Consider a non-stationary infinite-horizon communicating MDP over T steps with finite state space S, finite action space A, time-varying transitions P_t and rewards r_t in [0, 1], maximum diameter D_max = max_t D(P_t) finite, switch count L = 1 + Σ_{t=1}^{T−1} I{(P_t, r_t) ≠ (P_{t+1}, r_{t+1})}, and total variation Δ = Σ_{t=1}^{T−1} max_{s,a}(|r_{t+1}(s,a) − r_t(s,a)| + ‖P_{t+1}(·|s,a) − P_t(·|s,a)‖_1). Dynamic regret compares against instantaneous optimal average rewards ρ_t*: Dyn-Reg(T) = Σ_{t=1}^T (ρ_t* − r_t(s_t, a_t)).

$$
\mathrm{DynReg}(T)=\widetilde{O}\!\Bigl(\mathrm{poly}(D_{\max},S,A)\cdot\min\bigl\{\sqrt{LT},\,\Delta^{1/3}T^{2/3}+\sqrt{T}\bigr\}\Bigr)\quad\text{with unknown }(L,\Delta,D_{\max}).
$$

Does there exist an algorithm with no prior knowledge of L, Δ, or D_max that achieves dynamic regret Õ(poly(D_max, S, A) · min{√(LT), Δ^(1/3) T^(2/3) + √T}) in infinite-horizon communicating non-stationary MDPs—eliminating the +T^(3/4) BoRL overhead of Wei and Luo—or does simultaneous uncertainty in diameter and non-stationarity enforce an unavoidable lower bound strictly worse than T^(2/3)?

## What the evidence establishes

- **Mao et al. · 7 Oct 2020** · [Theorems 1–3, pp. 6–10, p. 9](<https://arxiv.org/pdf/2010.03161v1#page=9>) — Establishes the minimax Ω(S^(1/3) A^(1/3) Δ^(1/3) T^(2/3)) dynamic regret scaling in non-stationary episodic MDPs where the fixed horizon H eliminates unknown-diameter ambiguity.
- **Wei & Luo · 5 Sept 2021** · [Table 1, p. 2, Section 4.2, p. 11, and Theorems 28–29, p. 11](<https://arxiv.org/pdf/2102.05406v3#page=11>) — Introduces MASTER-UCRL achieving Õ(min{Reg*_L, Reg*_Δ}) when D_max or one of (L, Δ) is known, but incurs an additive +T^(3/4) penalty when all three are unknown, explicitly leaving the fully parameter-free problem open.
- **Jali et al. · 23 Apr 2025** · [Theorems 5.3–5.4 and 6.1, p. 6, p. 6](<https://arxiv.org/pdf/2504.16415v1#page=6>) — Analyzes parameter-free policy-based learning in infinite-horizon average-reward non-stationary MDPs under uniform ergodicity, attaining only Δ_T^(1/6) T^(5/6) without addressing unknown diameter D_max.

Episodic non-stationary MDP bounds where the episode length H provides a known span bound, infinite-horizon algorithms that assume known D_max, L, or Δ, or stationary average-reward unknown-span results do not settle the simultaneously unknown (L, Δ, D_max) non-stationary regime.

## Source

Chen-Yu Wei, Haipeng Luo · [Non-stationary Reinforcement Learning without Prior Knowledge: An Optimal Black-box Approach](<https://arxiv.org/pdf/2102.05406v3#page=11>) · COLT 2021 · arXiv 2102.05406v3 · Table 1, p. 2, and Section 4.2, No prior knowledge at all, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-816) · [All questions](../../../README.md)
