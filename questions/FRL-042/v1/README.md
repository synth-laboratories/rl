# How large a learning rate can TD prediction safely use?

FRL-042 · Revision 1 · Open question · Posed May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-042.html)

Optimization › Temporal difference learning · Linear TD(0) · Mean squared prediction error

Some features are active so rarely that estimating their coefficients is slow. How large a constant step can a learner take and still predict well on average, even when these features are arbitrarily rare?

## Formulation

At each iteration draw one independent transition and reward under the stationary law of a fixed policy. Rewards have uniformly bounded second moments. The d features are linearly independent under that law and the feature vector has norm at most one. Use ordinary TD(0) at discount γ in [0,1), with a constant step and full averaging of iterates.

$$
\frac{2(1-\gamma)}{(1+\gamma)^2}\le\alpha_{\rm rob}(\gamma)\le\frac{2}{1+\gamma}
$$

Find the supremum step giving a uniform C/k bound after k samples on mean squared prediction error relative to the projected TD fixed point. The constant may depend on the step, discount, dimension, initial parameter error and residual noise bounds, with no additional inverse dependence on the smallest feature covariance eigenvalue.

## What the evidence establishes

- **Kobeissi & Berthier · May 2026** · [Theorem 3.1, p. 5](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kobeissi26a/kobeissi26a.pdf#page=5>) — All positive steps strictly below the left endpoint give the robust inverse-sample rate.
- **Kobeissi & Berthier · May 2026** · [Theorem 3.3 and Figure 1, p. 6](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kobeissi26a/kobeissi26a.pdf#page=6>) — The bound for larger steps depends on feature conditioning. Above the right endpoint there are divergent examples.
- **Kobeissi & Berthier · 5 Jun 2026** · [Theorem 3.4, p. 6](<https://arxiv.org/pdf/2606.05967v2#page=6>) — A larger minibatch permits a bigger robust step. At batch size one that sufficient condition returns to the left endpoint.

This question fixes the unmodified one-sample update. It concerns prediction at stationary states. Estimating the coefficient vector in Euclidean norm and sampling along one correlated trajectory each change the guarantee.

## Source

Ziad Kobeissi, Éloïse Berthier · [Fast and Robust Convergence Rate for TD(0) with Linear Function Approximation, Universal Learning Steps and I.I.D. Samples](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kobeissi26a/kobeissi26a.pdf#page=9>) · AISTATS 2026 · PMLR 300 · Section 7, first open question, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-042) · [All questions](../../../README.md)
