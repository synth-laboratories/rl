# How quickly does cross-entropy TD approach zero successor probabilities?

FRL-437 · Revision 1 · Open question · Posed 17 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-437.html)

Successor representations › Successor measure estimation · Tabular generative model · Last-iterate prediction error

A geometric horizon model predicts where a fixed policy will take the agent after a random number of steps. The tabular cross-entropy TD algorithm converges, but the authors observed especially slow learning of impossible future states.

## Formulation

Take finite state and action sets X,A, transition law P, fixed Markov policy π and discount γ in (0,1). The target μ^π_γ(y|x,a) is the law of X_T from (x,a), following π thereafter, for independent T∼Geom(1−γ) on {1,2,…}. Start from deterministic finite logits φ₀(x,a). At each synchronous step k, let μₖ=softmax(φₖ) rowwise. Independently across rows, draw fresh X′∼P(·|x,a), then A′∼π(·|X′), then Y∼μₖ(·|X′,A′), conditional on the past. Update φₖ₊₁(x,a)=φₖ(x,a)+αₖ[(1−γ)e_X′+γe_Y−μₖ(·|x,a)], with e_z the unit mass at z. Consider power-law steps αₖ=c(k+1)^(−b), positive c and b in (1/2,1), including the authors’ example c=0.75,b=0.6. Allow zero entries in the true visitation distributions and transient states.

$$
R_k=\mathbb E\!\left[\sum_{x,a}\|\mu_k(\cdot\mid x,a)-\mu_\gamma^\pi(\cdot\mid x,a)\|_2^2\right]
$$

For each fixed finite instance with the stated initialization and learning rate, determine the sharp asymptotic order in k of the last-iterate prediction error Rₖ, especially when some target probabilities vanish. Distinguish boundary and interior targets where their rates differ. The mean squared probability error, power-law family and fixed-instance rate convention specify the authors’ general question about quantitative convergence. No common exponent is asserted.

## What the evidence establishes

- **Thakoor et al. · 17 Jun 2022** · [Theorem 6.3, p. 7](<https://arxiv.org/pdf/2206.08736v1#page=7>) — With synchronous fresh samples and nonsummable, square-summable learning rates, the estimated visitation distributions converge almost surely for each state-action pair.
- **Mei et al. · Dec 2020** · [Section 5, Equation (11) and Figure 4, p. 7](<https://proceedings.neurips.cc/paper/2020/file/f1cf2a082126bf02de0b307778ce73a7-Paper.pdf#page=7>) — For deterministic one-hot classification targets, softmax cross-entropy loses its linear convergence rate near the simplex boundary as the gradient inequality degenerates. The targets here are fixed and the gradient is exact.
- **Farebrother et al. · 12 Mar 2025** · [Theorem 1 and Corollary 1, p. 6](<https://arxiv.org/pdf/2503.09817v1#page=6>) — An idealized flow-matching update for geometric horizon models is contractive in Wasserstein distance when the fitting objective is minimized exactly each iteration. This analyzes a different estimator.
- **Kastner et al. · Jul 2025** · [Proposition 6.1 (and Proposition 6.5 on p. 7), p. 6](<https://www.cs.toronto.edu/~erdogdu/papers/cd-rl.pdf#page=6>) — Proposition 6.1 gives asymptotic normality for scalar value estimates from categorical Monte Carlo with strictly positive target masses. Proposition 6.5 studies preconditioned TD value estimates. Neither analyzes the sampled successor-logit recursion at zero target probabilities.

This question concerns the unmodified sampled tabular logit recursion with softmax probabilities, including boundary targets. Full Bellman backups, alternative losses and learned policies change the problem.

## Source

Shantanu Thakoor, Mark Rowland, Diana Borsa, Will Dabney, Rémi Munos, André Barreto · [Generalised Policy Improvement with Geometric Policy Composition](<https://arxiv.org/pdf/2206.08736v1#page=27>) · arXiv 2206.08736v1 · Appendix C.1, discussion of Figure 9, p. 27.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-437) · [All questions](../../../README.md)
