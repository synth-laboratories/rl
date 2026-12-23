# How fast does averaged TD approach its limiting Gaussian law?

At step size $u t^{-3/4}$, the error in approximating the scaled average by its limiting Gaussian is of order $T^{-1/4}$, with no logarithmic loss. This holds at each fixed admissible instance, including fixed dimension and fixed positive $u$ in the specified range. The distance is the largest probability error over convex sets.

The shift and the covariance change come from different parts of training. Adjacent updates can reuse a state, which can bias the average. The last updates have less time to affect it, which changes the covariance of the approximating Gaussian. Even independent states with a constant reward can produce the first effect. An interval centered at zero detects the second.

The paper gives a way to tune the coefficient $u$ when the two effects are known. Balancing the expected absolute sizes of their Gaussian scores comes within a factor $4\sqrt6/9<1.089$ of the smallest leading constant over all fixed positive coefficients when both effects are present. For the stated range $0<u<1/2$, project a minimizer onto the closed interval and approach any excluded endpoint from within. This is a prediction about uncertainty across repeated runs. Return, finite-budget performance and estimation of the two ingredients from data are outside the guarantee.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
