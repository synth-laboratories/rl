# What is the minimax regret for adversarial Stochastic Shortest Path with unknown transitions and bandit feedback, and can parameter-free high-probability bounds be achieved?

FRL-779 · Revision 1 · Open question · Adapted from the formulation of 10 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-779.html)

Exploration › Adversarial Stochastic Shortest Path with unknown transitions and bandit feedback · Episodic tabular SSP with adversarial costs, unknown transitions, and bandit feedback · Minimax (S, A, D, T_*, K) bandit regret, policy-optimization T_max scaling, and parameter-free high-probability bounds

In tabular adversarial Stochastic Shortest Path with unknown transitions and bandit feedback, occupancy-measure OMD incurs Õ(√(S^3 A^2 D T_* K)) regret—paying an S√A factor above the Ω(√(S A D T_* K) + D√(S A K)) lower bound—while stacked-discounted policy optimization incurs Õ(√(S^2 A T_max^5 K)), and both require prior knowledge of (T_*, T_max). Closing these gaps and achieving parameter-free high-probability √K bounds remains open.

## Formulation

Consider an episodic tabular SSP (S, s_init, g, A, P) with S states, A actions, unknown transitions P, SSP diameter D, and adversarially chosen episode costs c_k : S × A → [0, 1] across K episodes. Let π* be the optimal proper stationary policy in hindsight with expected hitting time T_* from s_init and worst-case expected hitting time T_max = max_s T^{π*}(s). Under bandit feedback, occupancy-measure OMD achieves Õ(√(S^3 A^2 D T_* K)) (paying an extra √(S A) bandit penalty over full information), while policy optimization with stacked discounted approximation and dilated bonuses achieves Õ(√(S^2 A T_max^5 K)), both requiring known T_* and T_max.

$$
\Omega\bigl(\sqrt{SADT_*K}+D\sqrt{SAK}\bigr)\le R_K^{\mathrm{bandit}}\le\widetilde{O}\bigl(\sqrt{S^3A^2DT_*K}\bigr),\qquad R_K^{\mathrm{PO}}\le\widetilde{O}\bigl(\sqrt{S^2AT_{\max}^5 K}\bigr).
$$

First, can an efficient algorithm close the S√A gap in adversarial SSP with unknown transitions and bandit feedback—in particular removing the √(S A) bandit penalty over full information and resolving the √(T_*/D) gap? Second, can policy optimization eliminate the T_max^(5/2) blowup to match occupancy-measure methods? Third, can high-probability Õ(√K) adversarial SSP regret be obtained without prior knowledge of T_* and T_max (even with known transitions)?

## What the evidence establishes

- **Chen & Luo · 14 Jun 2021** · [Table 1, p. 2, Section 2, p. 4, and Theorems 1–2, pp. 7–8, p. 8](<https://arxiv.org/pdf/2102.05284v2#page=8>) — Proves the first √K regret bounds for adversarial SSP with unknown transitions under full-information and bandit feedback, explicitly leaving the √(S A) bandit gap, √(T_*/D) gap, and high-probability unknown-T_* bounds open.
- **Chen et al. · 7 Feb 2022** · [Section 5, Theorems 9–10, pp. 12–13, p. 13](<https://arxiv.org/pdf/2202.03334v1#page=13>) — Introduces stacked discounted approximation and dilated bonuses for adversarial SSP policy optimization, achieving Õ(√(S^2 A T_max^5 K)) under bandit feedback and leaving the T_max^5 gap and linear approximation open.
- **Chen et al. · 10 Nov 2021** · [Theorem 5, p. 10, p. 10](<https://arxiv.org/pdf/2106.08377v2#page=10>) — Establishes efficient minimax regret for stochastic fixed-cost SSP via implicit finite-horizon approximation without handling adversarial costs or high-probability parameter-free adversarial bounds.

Stochastic fixed-cost SSP bounds, expected-regret parameter-free bounds assuming known transitions, or fixed-horizon loop-free adversarial MDP bounds do not settle unknown-transition adversarial SSP bandit tightness, policy-optimization T_max scaling, or high-probability unknown-T_* regret.

## Source

Liyu Chen, Haipeng Luo · [Finding the Stochastic Shortest Path with Low Regret: The Adversarial Cost and Unknown Transition Case](<https://arxiv.org/pdf/2102.05284v2#page=8>) · ICML 2021 · arXiv 2102.05284v2 · Table 1, p. 2, Section 2, p. 4, and Theorems 1–2, pp. 7–8, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-779) · [All questions](../../../README.md)
