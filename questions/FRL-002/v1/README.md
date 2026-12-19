# What does partial observability cost in episodes?

FRL-002 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-002.html)

Partial observability › Revealing POMDPs · Hidden states · Episodes

In a partially observed environment, what is the sharp dependence of learning cost on the numbers of latent states and observations?

## Formulation

Consider the paper’s m-step α-revealing processes for m ≥ 2. Each test matrix collects the laws of m observations under fixed strings of m − 1 actions. For each stage h ≤ H − m + 1, some generalized left inverse recovers the preceding transition image and satisfies the operator-norm bound below. The input norm takes the ℓ₁ norm over observation strings and then the ℓ₂ norm over action strings. S counts hidden states and O counts observations.

$$
M_{h,m}^{+}M_{h,m}T_{h-1}=T_{h-1},\qquad\|M_{h,m}^{+}\|_{\ast\to 1}\leq\alpha^{-1}
$$

Match upper and lower episode counts for returning an ε-optimal policy with high probability. Keep the action count, horizon, revealing length and conditioning visible when comparing powers of S and O.

## What the evidence establishes

- **Chen et al. · 3 Jul 2023** · [Definition 1 and Theorem 3, p. 4](<https://proceedings.mlr.press/v202/chen23ae/chen23ae.pdf#page=4>) — The upper bound has a leading S²O factor and a further multiplier depending on the action count and the ratio S/O.
- **Chen et al. · 3 Jul 2023** · [Theorem 5, p. 5](<https://proceedings.mlr.press/v202/chen23ae/chen23ae.pdf#page=5>) — One branch of the lower bound scales as S to the three-halves times the square root of O. Its parameter restrictions and competing terms matter.

Recovering transition parameters or bounding online regret answers a different statistical question. The target here is policy quality after a fixed number of episodes.

## Source

Fan Chen, Huan Wang, Caiming Xiong, Song Mei, Yu Bai · [Lower Bounds for Learning in Revealing POMDPs](<https://proceedings.mlr.press/v202/chen23ae/chen23ae.pdf#page=9>) · ICML · PMLR 202 · §6.3 · closing the gaps, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-002) · [All questions](../../../README.md)
