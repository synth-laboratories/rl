# Prior work check · FRL-523

The original question is [Remark A.5](https://arxiv.org/pdf/2607.03478v1#page=20). Lemma A.2 gives the reciprocal dynamics. Proposition 2.1 gives concentration on the optimal set and monotone ratios. The manuscript uses those coordinates and supplies a product argument for which reciprocals vanish. It would be misleading to credit the coordinate change to this work.

[Young and Wells, Appendix C](https://www.lesswrong.com/posts/72AAjXAxS7Pow9Fie/toy-models-of-initialisation-effects-on-rl-dynamics) give the ratio argument and illustrate the advantage of an initially favored optimizer in three-action trajectories. Their qualitative discussion anticipates selection. Strict ratio growth alone leaves the limiting ratio undetermined. The [catalogue comparisons](../../../../questions/FRL-523/v1) also separate convergence of reward from convergence of the distribution over optimal components.

Searches on 23 December 2026 included multiway ties, inverse logits, fixed-reward flow, conservation laws, closed-form solutions and later public proofs. The short derivation and the close precedents below make an earlier derivation plausible. No priority claim is made.

## Partial-label learning and earlier dynamics results

[Zombori, Rissaki, Szabó, Gatterbauer and Benedikt, Theorem 4, pp. 12–13](https://www.jmlr.org/papers/volume25/23-0868/23-0868.pdf#page=12) already characterize the limiting allocation for softmax regression on one partially labeled data point. They give equal limiting mass to the initially most probable acceptable labels. Their Appendix A also uses conservation of the sum of logits. In the two-reward-level model the expected reward is an affine function of total acceptable probability. Descending the negative log of that probability gives the same continuous paths after a positive time change. A discrete update theorem is a separate claim. The selection rule in that special case should receive prior credit even if the present proof is independent.

[Sinha et al., Theorem 3.1 and §3.1](https://arxiv.org/pdf/2601.21669#page=3) use the same logit flow and give the instantaneous log-ratio derivative. An instantaneous positive derivative does not imply asymptotically linear log-ratio growth. Here ratios of a winning action to an inferior one grow linearly in time, and ratios to losing tied actions grow as a smaller power. [The analysis of reasoning-pattern selection](https://arxiv.org/pdf/2506.04695#page=7) also treats regimes with different success probabilities. It does not supply the multiway tie constants in the cited results.

The submission gives the reciprocal endpoints for arbitrary fixed rewards, the leading decay constants and a three-action time calculation. Winner selection, ratio amplification and logit conservation have substantive predecessors. Human review of the literature and the mathematical claims remains pending.
