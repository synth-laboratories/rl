# Joint discounts and individual movements

Suppose one term in the portfolio rule is
\[
 V(t)=\log\det(N_0+e^t B)-\tau t,\qquad t\le0 ,
\]
where $N_0$ is positive definite, $B$ is positive semidefinite and $\tau>0$. A discount changes $B$ to $B/16$.

1. Bound the possible drop of the minimized $V$ independently of rank. Compare with $N_0=I$ and $B=16I$ in $D$ dimensions when $t$ is fixed at zero.
2. At the minimizer, what can be said about the derivative of the log determinant? If two groups have log weight zero and each derivative is at most $\tau/4$, explain why merging them preserves optimality.
3. For one row let the deviation from a ratio of one be $1/8$ at its only reset and $-1/8$ at the final point. Compute the weighted mean, the weighted second moment and the sum of weighted squared changes from the initial anchor zero. Use §7 to lower bound the slack of its tangent.
4. Why would a uniform absolute error estimate lose an important feature of the proof? Which operations in §9 replace evaluation of the exponential?

## Answer key

1. The old objective at $t-\log 16$ is the new objective at $t$ plus $\tau\log16$. The shifted coordinate is feasible, so the drop is at most that price. With a fixed coordinate the drop in the example is $D\log(17/2)$.
2. The derivative is the trace of $(N_0+e^tB)^{-1}e^tB$. It equals $\tau$ for $t<0$ and is at most $\tau$ at zero. After merging at zero the two matrices add. All other gradients are unchanged and the combined trace is at most $\tau/2$. The constrained first-order condition and joint convexity therefore preserve the minimum.
3. The mean is $7/64$, the second moment is $1/64$ and the change sum is $1/64+(1/16)(1/4)^2=5/256$. Equation (8) gives at least $1/1024$ for the slack.
4. A fixed per-round debit can accumulate linearly, even on rounds whose insertion gain tends to zero. For an offset $q$ the rule uses $(1+q/P)^P$ with $P$ a power of two. Repeated squaring implements it. The error in log scale is at most $q^2/P$ in the proof's range.
