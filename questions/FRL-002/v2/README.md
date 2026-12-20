# What does partial observability cost in episodes?

FRL-002 · Revision 2 · Open question · Posed 2 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-002.html)

Partial observability › Revealing POMDPs · Hidden states · Episodes

In a partially observed environment, what is the sharp dependence of learning cost on the numbers of latent states and observations?

## Formulation

Consider the paper’s m-step α-revealing processes for m ≥ 2. Each test matrix collects the laws of m observations under fixed strings of m − 1 actions. For each stage h ≤ H − m + 1, some generalized left inverse recovers the preceding transition image and satisfies the operator-norm bound below. The input norm takes the ℓ₁ norm over observation strings and then the ℓ₂ norm over action strings. S counts hidden states and O counts observations. Here 2 ≤ m ≤ H, α is positive and T₀ is the initial law. Rewards depend on observations and actions and sum to at most one. The learner observes the full episode including rewards. Policies can use the history of observations and actions. The model is unknown.

$$
M_{h,m}^{+}M_{h,m}T_{h-1}=T_{h-1},\qquad\|M_{h,m}^{+}\|_{\ast\to 1}\leq\alpha^{-1}
$$

How many episodes suffice in the worst case to learn an ε-optimal policy with probability at least 3/4? Match the joint dependence on hidden states S and observations O, keeping actions A, test length m, horizon H, revealing parameter α and accuracy ε explicit.

## What the evidence establishes

- **Chen et al. · Jul 2023** · [Definition 1 and Theorem 3, p. 4](<https://proceedings.mlr.press/v202/chen23ae/chen23ae.pdf#page=4>) — The upper bound is Õ(S² O Aᵐ (1 + SA/O) H³ / (α² ε²)) trajectories, with logarithmic factors suppressed.
- **Chen et al. · Jul 2023** · [Theorem 5, p. 5](<https://proceedings.mlr.press/v202/chen23ae/chen23ae.pdf#page=5>) — The lower bound is a constant times the smaller of max(S³ᐟ², SA) √O Aᵐ⁻¹ H / (α² ε²) and S A^(H/2) H / ε², divided by m. Both terms matter when comparing rates. The hard families use at most S states and O observations.
- **Chen et al. · 2 Feb 2023** · [§6.3, p. 11](<https://arxiv.org/pdf/2302.01333v1#page=11>) — The first preprint already identifies the gap in the joint state and observation dependence for multi-step revealing processes.

The lower bound below requires O ≥ S ≥ 10, A ≥ 3, H ≥ 8 log₂ S + 2m, α ≤ 0.1 and ε ≤ 0.01. Increasing O need not make its first term decisive. The second term can cap the dependence on O.

## Source

Fan Chen, Huan Wang, Caiming Xiong, Song Mei, Yu Bai · [Lower Bounds for Learning in Revealing POMDPs](<https://proceedings.mlr.press/v202/chen23ae/chen23ae.pdf#page=9>) · ICML · PMLR 202 · §6.3 · closing the gaps, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-002) · [All questions](../../../README.md)
