# Do non-Gaussian rewards preserve the action-count variance bound?

FRL-510 · Revision 1 · Open question · Adapted from the formulation of 16 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-510.html)

Learning theory › Reward noise · Contextual bandits · Variance-dependent regret

A learner knows a finite list of possible reward laws. With Gaussian noise, the leading cost depends on the number of actions even when the model class is much more complex. How far does this extend?

## Formulation

In each of T rounds a contextual bandit sees a context xₜ, chooses one of A actions and observes that action’s reward. A fixed unknown member M⋆ of a known finite class ℳ specifies the conditional reward law given the history, current context and chosen action. Every conditional mean lies in [0,1]. Let R_T sum the gaps between the best and chosen conditional means, and let L=log(|ℳ|/δ). Consider two cases separately. For rewards in [0,1], v_M(x,a) is the actual conditional variance. For possibly unbounded rewards, the centered noise has moment generating function at λ at most exp(λ²v_M(x,a)/2) for every real λ, with a known model-specific proxy v_M(x,a) in [0,1] for each candidate law. The learner gets no separate report of the true model’s scale. Let d be the Hellinger eluder dimension in Definition 6.1 at scale 1/√T. It is the longest sequence of context and action pairs for which one common threshold b ≥ 1/T works as follows. At each position, two models can have squared Hellinger distance above b there while the sum of their squared distances at all earlier positions is at most b. The two models may vary by position.

$$
R_T=\widetilde O\!\left(\sqrt{A L\sum_{t=1}^{T}\max_a v_{M^\star}(x_t,a)}+dL\right)
$$

In each case, can a learner given ℳ, T and δ in (0,1) guarantee this bound with probability at least 1−δ for every true model and context sequence, up to logarithmic factors? Resolve the bounded and sub-Gaussian cases separately. The support and proxy conventions here fix the normalization in the authors’ question.

## What the evidence establishes

- **Wang et al. · Jul 2024** · [Section 4, Theorem 4.1, p. 3](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/wang24ba/wang24ba.pdf#page=3>) — For bounded cost distributions, DistUCB controls regret using the variance of played actions. Its leading term uses an eluder dimension based on triangular discrimination in place of the action count.
- **Jia et al. · Dec 2024** · [Theorem 6.1, p. 10](<https://papers.neurips.cc/paper_files/paper/2024/file/9861a7c3972ed5d36dda3826d44bb246-Paper-Conference.pdf#page=10>) — For Gaussian laws, the leading term uses the number of actions and sums the largest variance at each context. The Hellinger eluder dimension appears only in the additive term.
- **Jia et al. · Dec 2024** · [Theorems 6.2 and 6.3, p. 10](<https://papers.neurips.cc/paper_files/paper/2024/file/9861a7c3972ed5d36dda3826d44bb246-Paper-Conference.pdf#page=10>) — The Gaussian lower bounds distinguish the largest variance at each context from variance at the action actually chosen. A stronger obstruction for the latter does not settle the displayed target.
- **Ye et al. · Jul 2025** · [Section 4.2, informal Theorem 4.2, p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/ye25e/ye25e.pdf#page=7>) — For a class of means under a fourth-moment condition, an estimator can adapt to unknown variances. The leading term carries a weighted dimension factor.

This is a distributional realizability question. Supplying just a class of means or revealing a variance scale after the action changes the information available to the learner.

## Source

Zeyu Jia, Jian Qian, Alexander Rakhlin, Chen-Yu Wei · [How Does Variance Shape the Regret in Contextual Bandits?](<https://papers.neurips.cc/paper_files/paper/2024/file/9861a7c3972ed5d36dda3826d44bb246-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 7, second open question, p. 10.

[Original formulation · October 2024 preprint, p. 10](<https://arxiv.org/pdf/2410.12713v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-510) · [All questions](../../../README.md)
