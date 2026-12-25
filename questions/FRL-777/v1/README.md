# What is the sharp minimax regret and safety-margin scaling under instantaneous hard state-and-action constraints with zero fatal violations?

FRL-777 · Revision 1 · Conjecture · Adapted from the formulation of 8 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-777.html)

Exploration › Minimax regret under instantaneous hard state-and-action constraints · Episodic linear mixture MDPs with unknown unsafe dead-end states and zero violations · Sharp (d, H, Δ_c, K) zero-violation minimax regret and additive-versus-multiplicative Δ_c

Under instantaneous hard constraints where states themselves can be unsafe dead-ends and zero violations are permitted across all steps, LSVI-NEW attains regret Õ(d^(3/2) H^3 √K / Δ_c) against the lower bound Ω(max{d H √K, H / Δ_c^2}). Shi, Liang, and Shroff conjectured that the Õ(H^2 √d) gap can be closed, while the tension between multiplicative Δ_c^(−1)√K upper bounds and additive H / Δ_c^2 lower bounds remains open.

## Formulation

Consider an episodic linear mixture MDP (S, A, H, P, r, c) with P_h(s' | s, a) = ⟨μ_h*, φ(s, a, s')⟩ and unknown per-step safety cost c_h(s, a, s') = ⟨γ_h*, φ(s, a, s')⟩ in [0, 1] observed with sub-Gaussian noise, requiring c_h(s_h^k, a_h^k, s_{h+1}^k) ≤ c̄ at every step h in [H] and episode k in [K] with probability 1 − p. Because states themselves may be unsafe dead-ends, the learner must expand dynamically certified backward-safe state-action subgraphs from a known seed safe subgraph G_{safe,0} with safety margin Δ_c := (c̄ − c̄_0)/(1 − Δ_φ(c)). Under star-convexity and Lipschitz dynamics, LSVI-NEW guarantees zero violations with regret Õ(d^(3/2) H^3 √K / Δ_c).

$$
\Omega\Bigl(\max\Bigl\{dH\sqrt{K},\,\frac{H}{\Delta_c^2}\Bigr\}\Bigr)\le\inf_{\pi\in\Pi_{\mathrm{safe}}}R^{\pi}(K)\le\widetilde{O}\Bigl(\frac{d^{3/2}H^3\sqrt{K}}{\Delta_c}\Bigr).
$$

First, prove or refute the conjecture that the Õ(H^2 √d) gap between upper and lower regret bounds under instantaneous hard state-and-action constraints can be closed via variance-aware estimation over backward-safe subgraphs. Second, determine whether safety margin Δ_c^(−1) must multiply √K when unsafe states exist or enters only as an additive burn-in H / Δ_c^2, and whether star-convexity and Lipschitz assumptions can be relaxed for randomized safe policies.

## What the evidence establishes

- **Shi et al. · 8 Feb 2023** · [Section 4.1, Theorems 1–3 and Conjecture, pp. 8–9, p. 9](<https://arxiv.org/pdf/2302.04375v1#page=9>) — Proves the first zero-violation sublinear regret bound with both unsafe states and stochastic transitions via LSVI-NEW, establishes the Ω(max{d H √K, H / Δ_c^2}) lower bound, and conjectures closing the Õ(H^2 √d) gap.
- **Amani et al. · 11 Jun 2021** · [Theorems 2–3, pp. 7–9, p. 7](<https://arxiv.org/pdf/2106.06239v1#page=7>) — Achieves Õ(κ√(d^3 H^3 T)) zero-violation regret under instantaneous linear constraints assuming every state is safe and only actions can violate safety.
- **Turchetta et al. · 15 Nov 2016** · [Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/1606.04753v2#page=6>) — Guarantees zero-violation safe reachability under Gaussian-process safety functions assuming known deterministic state transitions.
- **Roderick et al. · 22 Mar 2021** · [Section 5, pp. 7–9, p. 8](<https://arxiv.org/pdf/2007.03574v2#page=8>) — Gives PAC-MDP safe exploration bounds under stochastic transitions and unknown unsafe states via analogies without minimax regret or Δ_c tightness.

Known transition support and a seed safe subgraph G_{safe,0} are necessary for zero-violation sublinear regret. Action-only instantaneous constraints (where all states are safe), deterministic known-transition GP safety learners, and episode-averaged constrained MDPs with Slater margins do not resolve instantaneous hard state-and-action constraint tightness.

## Source

Ming Shi, Yingbin Liang, Ness Shroff · [A Near-Optimal Algorithm for Safe Reinforcement Learning Under Instantaneous Hard Constraints](<https://arxiv.org/pdf/2302.04375v1#page=9>) · ICML 2023 · arXiv 2302.04375v1 · Section 1.1, p. 2, and Section 4.1, Theorems 1–3 and Conjecture, pp. 8–9, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-777) · [All questions](../../../README.md)
