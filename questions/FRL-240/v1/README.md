# Does predictive regret matching converge when the players update in turn?

FRL-240 · Revision 1 · Open question · Posed 1 Nov 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-240.html)

Optimization › Learning in games · Alternating zero-sum self-play · Last-iterate duality gap

Predictive regret matching updates one player before the other. Does the strategy pair they actually play approach an equilibrium in every two-player zero-sum matrix game?

## Formulation

In a finite two-player zero-sum game, the row player minimizes xᵀAy and the column player maximizes it. Start with zero accumulated regret and uniform strategies. In each round, compute the row player’s gains from switching to each pure action at the current pair. Add the gains to its stored regret and clip at zero. To play its next strategy, add the same gains again, clip again and normalize by the sum, using the uniform strategy when the sum is zero. Carry only the first clipped result forward as regret. Do the same for the column player, using the new row strategy to compute its gains. Let xₜ and yₜ be the strategies after both updates.

$$
\lim_{t\to\infty}\left(\max_y x_t^\top A y-\min_x x^\top A y_t\right)=0
$$

Does alternating predictive regret matching plus have vanishing duality gap at the last iterate for every fixed matrix A, and what rate does it attain? The extrema range over mixed strategies. Uniform initialization specializes Algorithm 8 to the start in the paper’s experiments. The uniform fallback specifies how to normalize a zero vector.

## What the evidence establishes

- **Nguyen et al. · 2 Nov 2026** · [Theorem 7.5, with average-iterate bounds in Section 5, p. 18](<https://arxiv.org/pdf/2611.02521v1#page=18>) — Halving the prediction or modifying the regret update to keep its norm from decreasing gives convergence of the played pair to a single equilibrium and an order 1/√T best-iterate gap.
- **Cai et al. · Apr 2025** · [Section 3, Figure 1, and Sections 4–5, p. 5](<https://proceedings.iclr.cc/paper_files/paper/2025/file/7c20cba1f6aeeb219f9f9cbdde5c7382-Paper-Conference.pdf#page=5>) — On the same three-action game, the alternating predictive variant approaches equilibrium in simulations while gaps persist for three other variants over the plotted horizon. Separate extragradient and smoothed updates have convergence proofs.
- **Nguyen et al. · 2 Nov 2026** · [Proposition 6.1 at multiplier one, p. 15](<https://arxiv.org/pdf/2611.02521v1#page=15>) — For multiplier one, a prescribed utility sequence makes the learner’s plays move indefinitely with bounded alternating regret and bounded utility variation. This defeats a sufficient regret condition for a single learner.
- **Li & Huang · 26 Nov 2026** · [Theorem 12, p. 9](<https://arxiv.org/pdf/2611.36410v1#page=9>) — A scale-invariant variant with increasing regret norm has a linear last-iterate certificate once a trajectory falls below its stability threshold, under the paper’s equilibrium-face assumptions.

The question concerns the current strategy pair under the original full prediction rule, with exact action values and a fixed payoff matrix.

## Source

Yang Cai, Gabriele Farina, Julien Grand-Clément, Christian Kroer, Chung-Wei Lee, Haipeng Luo, Weiqiang Zheng · [Last-Iterate Convergence Properties of Regret-Matching Algorithms in Games](<https://proceedings.iclr.cc/paper_files/paper/2025/file/7c20cba1f6aeeb219f9f9cbdde5c7382-Paper-Conference.pdf#page=10>) · ICLR 2025 · Section 7, Conclusion, and Algorithm 8 on p. 14, p. 10.

[November 2023 preprint, p. 11](<https://arxiv.org/pdf/2311.00676v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-240) · [All questions](../../../README.md)
