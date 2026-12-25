# What is the exact minimax (1 − 1/e)-regret exponent for online continuous monotone DR-submodular maximization under one-point bandit and delayed feedback?

FRL-706 · Revision 1 · Open question · Adapted from the formulation of 21 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-706.html)

Exploration › Online submodular bandits · Continuous monotone DR-submodular one-point bandits · Minimax (1 − 1/e)-regret exponent

Multi-linear continuous DR-submodular one-point bandits achieve Õ(T^(2/3)) (1 − 1/e)-regret, yet general smooth monotone continuous DR-submodular functions over downward-closed convex bodies remain stuck at Õ(T^(3/4)) to O(T^(5/6)) with no lower bound above Ω(√T), and tight delayed-bandit lower bounds remain open.

## Formulation

Let K ⊆ [0, 1]^d be a compact downward-closed convex body containing 0. Over T rounds, an oblivious adversary chooses smooth L-Lipschitz monotone continuous DR-submodular functions f_1, …, f_T : K → [0, 1] (meaning ∇f_t(x) ≥ 0 and ∇f_t(x) ≥ ∇f_t(y) entrywise whenever x ≤ y). At round t the learner plays x_t in K and observes only one-point scalar bandit feedback f_t(x_t) (possibly after delay d_t ≥ 0 with average delay d̄). Performance is measured by (1 − 1/e)-approximate regret Reg_{1−1/e}(T) = (1 − 1/e) max_{x* in K} ∑_{t=1}^T f_t(x*) − E[∑_{t=1}^T f_t(x_t)].

$$
\mathrm{Reg}_{1-1/e}(T):=\Bigl(1-\frac{1}{e}\Bigr)\max_{x^*\in\mathcal{K}}\sum_{t=1}^{T}f_t(x^*)-\mathbb{E}\sum_{t=1}^{T}f_t(x_t)=\widetilde{\Theta}\bigl(\mathrm{poly}(d)\,T^{\alpha^*}\bigr),\quad \alpha^*\in[1/2,3/4].
$$

What is the exact minimax exponent α* in [1/2, 3/4] of polynomial-time (1 − 1/e)-regret for general smooth monotone continuous DR-submodular functions over arbitrary downward-closed convex bodies under one-point bandit feedback—specifically, can Õ(poly(d) T^(2/3)) or Õ(poly(d) √T) be achieved without multilinearity, or does a provable Ω(T^(2/3)) or Ω(T^(3/4)) lower bound separate continuous DR-submodular bandits from bandit convex optimization? Under delayed one-point feedback, what is the tight joint (T, d̄) minimax rate?

## What the evidence establishes

- **Pedramfar & Aggarwal · 23 Mar 2023** · [Section 4, Theorems 1–3, p. 7, p. 7](<https://arxiv.org/pdf/2303.13604v1#page=7>) — Establishes Õ(T^(2/3)) regret bounds for stochastic submodular bandits under delayed composite anonymous bandit feedback.
- **Wan et al. · 21 May 2023** · [Section 1, Table 1, p. 4, and Section 6, Open problems, p. 9, p. 9](<https://arxiv.org/pdf/2305.12402v1#page=9>) — Achieves O(T^(2/3) log T) (1 − 1/e)-regret for multi-linear DR-submodular bandits and O(T^(3/4) log T) for general monotone DR-submodular bandits, highlighting the sharp bandit exponent as open.
- **Pedramfar et al. · 26 May 2023** · [Section 1, Table 1, p. 4, p. 4](<https://arxiv.org/pdf/2305.16671v1#page=4>) — Provides a unified Frank–Wolfe framework for stochastic and adversarial continuous DR-submodular maximization, yielding O(T^(3/4)) to O(T^(5/6)) one-point (1 − 1/e)-regret bounds.
- **Yang et al. · 1 Aug 2025** · [Section 1, Table 1, p. 2, and Section 5, Conclusion and Future Work, p. 7, p. 7](<https://arxiv.org/pdf/2508.00523v1#page=7>) — Decouples delay and horizon for weakly DR-submodular one-point bandits to O(n(T^(2/3) + √(d T))) and O(n d̄^(1/3) T^(2/3)) without a matching bandit lower bound.
- **Wan et al. · 10 Feb 2026** · [Section 3, Theorem 1, p. 8, and Theorem 2, p. 10, p. 8](<https://arxiv.org/pdf/2602.09502v1#page=8>) — Closes full-information centralized-to-decentralized continuous submodular reductions to √T while underscoring persistent approximate-regret gaps under bandit feedback.

Full-information gradient algorithms, discrete cardinality-constrained submodular bandits, multi-linear-only DR-submodular algorithms, or bounds targeting relaxed 1/2-regret do not settle general continuous DR-submodular one-point (1 − 1/e)-regret.

## Source

Zongqi Wan, Jialin Zhang, Wei Chen, Xiaoming Sun, Zhijie Zhang · [Bandit Multi-linear DR-Submodular Maximization and Its Applications on Adversarial Submodular Bandits](<https://arxiv.org/pdf/2305.12402v1#page=9>) · arXiv 2305.12402v1 · Section 1, Table 1, p. 4, and Section 6, Open problems, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-706) · [All questions](../../../README.md)
