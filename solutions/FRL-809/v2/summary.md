# How much can the last update undo?

A learner projects onto one feasible set after another. Every step fits the current task exactly. How far can the final point be from sets visited earlier? A related question asks what happens to stochastic gradient descent when the step approaches the largest stable value.

## Exact projection can leave a squared logarithm

Start at unit distance from a common feasible point. After \(k\) updates the worst expected **mean squared distance** to the observed sets is of order
\[
                           \frac{\log^2(ek)}{k}
\]
for large \(k\). A single random permutation suffices. The same order holds for a prefix or for independent, identically distributed tasks. It holds even for polyhedral cones defined by homogeneous inequalities.

In the lower example every order of distinct tasks ends far from every set except the last. The construction assigns a point to each possible history and turns the update into a supporting normal. To force the supporting planes through zero, two scalar coordinates and a vector marking the latest label cancel the normal's inner product with the prescribed point. Their contribution to comparisons at nearby times is small in **both** time directions.

A second example starts at zero and projects onto unit-margin classification constraints. It gives the same squared logarithm relative to the squared initial distance for the average across tasks of either the mean or the maximum squared hinge within a task. Here the radius grows like \(\sqrt{k}\) and the features have norm at most one. Both examples allow dimension and the number of inequalities per task to grow.

## Two different costs near instability

Let the losses have gradient Lipschitz bound \(\beta\) and a common minimizer within distance \(R\) of the starting point. Measure loss above that minimum, take a fixed step \(\eta\), and put \(\delta=2-\beta\eta>0\).

* For i.i.d. quadratics the sharp worst-case expected loss after \(T-1\) steps, near instability, is of order
  \[
      R^2\min\{\beta,1/(\eta\delta^{3/2}T)\}.
  \]
  The upper bound matches the [earlier tree construction](https://github.com/synth-laboratories/rl/blob/321c5b2473164c3accfc85252b01558ffc9ea42b/solutions/FRL-809/v1/manuscript.md). It allows Hessians that do not commute. The new argument groups consecutive mean updates, changes the length of one group by two, and controls the sum of squared changes.
* For general smooth convex losses, the expected loss can still be a constant fraction of \(\beta R^2\) after order \(\delta^{-2}\) steps. The sharp inverse power is **two**. Parts S and J give matching bounds as both time and step vary near this threshold, including the logarithms at longer times.

[Zhong and Zhou](https://arxiv.org/pdf/2611.14811v2#page=4) already disproved the smooth logarithm-free conjecture at the greedy step. The present paper uses their upper estimates and construction ideas. Its lower bounds impose extra projection or stepsize requirements. None of the projection examples shows that one halfspace per task, or a fixed ambient dimension, suffices.

[Paper](manuscript.md) · [Exercise](exercise.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md)

Human technical review is pending. Priority remains unestablished.
