# Memory, metric choice and the path selected by early stopping

A positive definite quadratic update can keep every old margin feasible once it sees the next task and has enough information about the history. Yet in three dimensions a single new example can ask the learner to recover any one of arbitrarily many bits encoded in the old task. The obstruction applies even to learners allowed to return any strictly separating predictor. It rules out a bound depending only on dimension in the finite-storage and piecewise analytic real models studied here.

| Setting | Guarantee |
| --- | --- |
| Current task visible and full history available | With unit-bounded rows and joint margin $\gamma$, the sharp worst-case metric condition number is $\max\{1,\gamma^{-2}-1\}$ in dimensions at least two. Choosing the metric before seeing the task can fail for $\gamma<1/\sqrt2$ against an adversary that observes the metric. |
| Exact quadratic updates with finite storage | For fixed $D\ge3$, a known positive margin scale and sufficiently fine $b$-bit fractional inputs, the sharp retained state is $\Theta_D(b+\gamma^{-(D-2)/2})$ bits, including the predictor. Dimensions one and two need only $\Theta_D(b)$ bits in this regime. The upper bound compresses nearest-distance tables instead of storing old examples and permits arbitrary computation time. |
| Unregularized flow stopped at loss $\varepsilon$ | With $R=\log(1/\varepsilon)$, the scaled predictor follows a finite polygonal limit and stops at unit margin. Each leg moves along the minimum-norm mixture of the currently least-scored vectors. Exponential loss uses the signed examples themselves. Logistic loss uses nonempty subset sums, so it can move differently while some scores are negative. |

The endpoint error is $O_{\rm data}(\log(2+R)/R)$ for a fixed stream. A relative-interior condition improves this to $O_{\rm data}(1/R)$. With a common margin and at most $n$ examples per task, the sharp order for $n\ge2$ is $\gamma^{-1}\sqrt{\log n/R}$ uniformly over streams, with no factor for the number of tasks. The difference from weak regularization is determined by the final normal cone. The manuscript computes cases where the loss-level endpoint forgets more and cases where it forgets less than sequential projection.

For logistic descent, Xiao and Jia identify the same equal-weight path geometry after a time change and give fixed-data path-tracking bounds. The manuscript studies two continuous flows, stopping at a loss level, and how those stopped maps compose across tasks. Human review is pending. [Xiao and Jia, Proposition 1 and Theorem 2](https://arxiv.org/pdf/2610.04142v2#page=6)

[Full argument](manuscript.md) · [Verification scope](review/scope.md) · [Literature review](review/literature.md) · [Exercise](exercise.md)
