# FRL-623 · Which variance makes Matrix Hedge adaptive?

A learner chooses a positive semidefinite matrix $W$ of trace one. Then an adversary reveals a symmetric loss $L$ with eigenvalues in $[0,1]$. The learner pays $\operatorname{tr}(WL)$. How much more can it pay than someone who uses the same matrix $U$ every round?

The [proposed answer](manuscript.md) is **yes** to the catalogue’s bound. Let $X=\operatorname{tr}(WL)I-L$ on each round. Compute
$$
 V=\sum_t\operatorname{tr}(U X_t^2),\qquad
 A=1+D(U\|I/d)+\log(1+\log(1+V)).
$$
One learner achieves regret at most $C(\sqrt{VA}+A)$ for all comparators at all times. A comparator uniform on a rank-$r$ subspace pays $\log(d/r)$ in relative entropy, regardless of the orientation of that subspace. When $V/A$ grows without bound, the proposed leading term is $\sqrt{2VA}$. Diagonal examples already require that leading constant.

**How can one learner try several learning rates?** Each rate has its own matrix. The learner combines them with weights proportional to the rates, then divides by the trace. A trace inequality applied to each update makes the sum of the traces a budget. The regret calculation can then use whichever rate fits a given comparator. The argument allows the loss eigenvectors to change at every step. The paper also treats unknown loss ranges.

**Why the order of operations matters.** The smaller quantity $\sum_t(\operatorname{tr}(U X_t))^2$ discards variation across directions within a round. The [exercise](exercise.md) gives a two-dimensional example. Theorem 3 quantifies how much the minimax penalty can grow between these two choices of variance, even close to the uniform matrix.

**A second question.** Sections 9–19 change the loss to the negative logarithm of a score. They propose rates in three horizon regimes, an exact finite value in terms of adaptive measurements and a limiting constant at fixed dimension. A measurement chosen in response to earlier outcomes can improve that constant over every schedule chosen in advance. Computing an efficient minimax strategy for this game remains separate.

The [scope review](review/scope.md) states the spectral inputs to the Lean results and the claims proved in the paper. The [literature review](review/literature.md) gives credit for the expert potentials, trace inequalities and earlier measurement arguments. Human review and priority are pending.
