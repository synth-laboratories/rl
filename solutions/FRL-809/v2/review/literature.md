# Literature review · Last-iterate forgetting

## The questions

[Schliserman and Koren, §1.1](https://arxiv.org/pdf/2610.25469v1#page=3) ask about logarithmic losses and sensitivity to a step approaching \(2/\beta\). Their [Theorem 1](https://arxiv.org/pdf/2610.25469v1#page=5) controls general smooth interpolating SGD. [Theorem 2](https://arxiv.org/pdf/2610.25469v1#page=11) removes the logarithms for i.i.d. quadratics. These bounds have a third inverse power of the distance to instability. [Appendix A](https://arxiv.org/pdf/2610.25469v1#page=18) discusses projection errors, including the distinction between previously sampled and new tasks.

The [first submission](https://github.com/synth-laboratories/rl/blob/321c5b2473164c3accfc85252b01558ffc9ea42b/solutions/FRL-809/v1/manuscript.md) improved the general quadratic upper power to two and constructed a lower example requiring at least \(3/2\). Its example concerning a deletion estimate tests a particular intermediate inequality. Its conclusions about the limits of specific inequalities and its formal evidence are separate from this submission.

## Quadratics

[Dereziński and Dong, §3](https://arxiv.org/pdf/2606.29593v1#page=8) obtained a sharp time dependence with positive contractions, including the greedy quadratic step. When \(\eta\beta>1\), a sample update can have negative eigenvalues. Part Q uses the mean update in blocks of varying length and a centered two-step change of a marked block. No joint diagonalization of the samples is assumed. The upper estimate here, paired with the first submission's matching-Laplacian trees, gives the proposed sharp near-threshold power \(3/2\). The assertion concerns i.i.d. quadratics. It does not cover a permutation of arbitrary noncommuting matrices.

## Projection and classification

[Evron et al., ICML 2023](https://proceedings.mlr.press/v202/evron23a.html) connect continual linear classification on separable tasks with sequential projection onto margin constraints. [Evron et al., ALT 2026](https://proceedings.mlr.press/v313/evron26a.html) give random-order bounds for continual linear models and broader projection settings. The exact projection model in Parts P and C distinguishes the unit-margin polyhedra of a classifier from homogeneous cones containing zero. Both constructions use many possible histories to define one family of sets before choosing the task order. Dimension and the number of inequalities can grow. A lower bound for one halfspace per task, or a claim about a fixed finite regularization strength, would require a separate argument.

For the upper rate at the projection step we use [Zhong and Zhou, Corollary 2.2](https://arxiv.org/pdf/2611.14811v2#page=3). The gradient norm of half the squared distance is the distance. Their gradient estimate thus gives a squared logarithm, with the passage to the observed mean explained in Part P. Their general smooth lower example uses interpolation with a varying function value assigned to each history. A projection requires that every designated output of a task actually belong to its set. Part P realizes the comparisons by supporting halfspaces and handles bounded features and initialization. Part C enforces the additional orthogonality that makes each supporting hyperplane pass through zero.

## Smooth interpolation

[Zhong and Zhou, Theorem 2.3 and Corollary 2.4](https://arxiv.org/pdf/2611.14811v2#page=4) settled the greedy-step smooth logarithm question. Their December revision supplies both sharp time orders at that step. The corresponding lower bounds have a squared logarithm for the mean squared gradient norm and a cubed logarithm divided by an iterated logarithm for the risk. The paper here takes those results as prior work.

The constructions in Parts P, S and J build on [their Appendix A](https://arxiv.org/pdf/2611.14811v2#page=28), including age profiles, comparisons between histories and cancellation of angular terms. The smooth realization uses [the interpolation condition discussed there](https://arxiv.org/pdf/2611.14811v2#page=28), originating in work by [Taylor, Hendrickx and Glineur](https://arxiv.org/abs/1502.05666). Their [omitted-update comparisons](https://arxiv.org/pdf/2611.14811v2#page=29) and [suffix argument](https://arxiv.org/pdf/2611.14811v2#page=11) are inputs to Part S. Here averaging over deletion positions before choosing a position saves a power in the stability parameter. The lower examples allow a near-reflection and force both the transition at time of order \((2-\eta\beta)^{-2}\) and the longer-horizon factors in Part J.

## Search limits

The December 2026 search covered last-iterate bounds with and without replacement, stability powers for noncommuting interpolating quadratics, random convex projections, polyhedral cones, continual linear classification and squared hinge forgetting. It included the named preprints, proceedings and the earlier public submission. The sources reviewed did not give the same general near-threshold comparisons or projection constructions. Recent results can be incompletely indexed. Priority is unestablished and human technical review is pending.

[Paper](../manuscript.md) · [Formal scope](scope.md)
