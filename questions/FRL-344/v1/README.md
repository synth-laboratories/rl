# Can independent symmetric noise reproduce two-arm Tsallis exploration?

FRL-344 · Revision 1 · Conjecture · Posed 26 Aug 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-344.html)

Exploration › Perturbation-based exploration · Two-armed bandits · Exact choice probabilities

Follow-the-regularized-leader and follow-the-perturbed-leader are two ways to convert estimated rewards into exploratory decisions. Can the two-arm rule based on half-Tsallis entropy be implemented exactly by drawing independent noise for the two arms?

## Formulation

Consider two arms with arbitrary estimated cumulative reward scores s₁ and s₂, absorbing any positive learning-rate scale into the scores. The FTRL rule chooses arm 1 with probability p, where p maximizes s₁p+s₂(1−p)+2(√p+√(1−p)) over p in [0,1]. In the FTPL rule, draw independent X and Y from a common distribution D on the real line, and choose arm 1 if s₁+X≥s₂+Y. Use a common D for every pair of scores and assume D is symmetric about zero, absolutely continuous, fully supported on the real line, and has a finite first absolute moment. The distribution is fixed in advance and does not depend on the estimated rewards.

$$
\Pr(Y-X\le (1-p)^{-1/2}-p^{-1/2})=p\qquad(0<p<1).
$$

Does such a D exist? The displayed condition is the exact quantile of the noise difference in Equation (6), with the regularizer normalized as in the source. Symmetry about zero fixes the common translation, and absolute continuity makes score ties have probability zero. Action probabilities must agree for every pair of scores.

## What the evidence establishes

- **Kim & Tewari · Dec 2019** · [Section 4.2, two-arm discussion, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2019/file/aff0a6a4521232970b2c1cf539ad0a19-Paper.pdf#page=7>) — Kim and Tewari relate the regularizer to the quantile of the difference of two noises and identify a heavy-tail candidate for Tsallis entropy. The later source clarifies the independent realization is unresolved.
- **Lee et al. · Dec 2025** · [Equation (6), p. 7, and Lemma 5.1, p. 8, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2025/file/78847077020397ffff2479316c318073-Paper-Conference.pdf#page=8>) — The required law of the noise difference is uniquely specified and belongs to the Fréchet extreme-value class. A realizing marginal, if it exists, must have a Fréchet tail in at least one direction under the source's assumptions.
- **Lee et al. · Dec 2025** · [Section 5.1, numerical validation, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2025/file/78847077020397ffff2479316c318073-Paper-Conference.pdf#page=8>) — The authors numerically approximate the candidate distribution using a Fourier calculation. The conjecture remains a distribution-existence question.
- **Lee et al. · Dec 2025** · [Corollary 5.4, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2025/file/78847077020397ffff2479316c318073-Paper-Conference.pdf#page=9>) — A symmetric Pareto perturbation achieves square-root adversarial regret and logarithmic stochastic regret for two arms.

The requirement concerns exact choice probabilities using i.i.d. scalar perturbations. Correlated selections and guarantees only on expected regret address different problems.

## Source

Jongyeong Lee, Junya Honda, Shinji Ito, Min-hwan Oh · [Revisiting Follow-the-Perturbed-Leader with Unbounded Perturbations in Bandit Problems](<https://proceedings.neurips.cc/paper_files/paper/2025/file/78847077020397ffff2479316c318073-Paper-Conference.pdf#page=8>) · NeurIPS 2025 · Section 5.1, Conjecture 5.2, p. 8.

[Original formulation · August 2025 preprint, p. 8](<https://arxiv.org/pdf/2508.18604v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-344) · [All questions](../../../README.md)
