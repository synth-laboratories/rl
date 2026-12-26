# FRL-839 · The exact exploration cost of adaptive LQR

## Main result

The fully observed system is $x_{t+1}=Ax_t+Bu_t+w_t$, with both matrices unknown and independent Gaussian process noise of positive definite covariance $W$. The known cost matrices $Q$ and $R$ are positive definite. Regret includes the true Riccati terminal cost. The terminal matrix is used for scoring and is unavailable to the controller. [Pinned survey, Open Problem 4](https://arxiv.org/pdf/2209.05423v2#page=25)

Let $P$ be the stabilizing Riccati solution, $K$ the optimal feedback, $F=A+BK$, $X=W+FXF^\top$, and $m$ the input dimension. Define
$$
g=\|W^{1/2}PF X^{1/2}\|_F.
$$
For a fixed center with $A\ne0$ and a Frobenius ball of radius $r\to0$ with $r^2\sqrt T\to\infty$, the local minimax expected regret is $(2+o(1))m g\sqrt T$. A singular $F$ is allowed. At $A=0$ the center’s optimal controller is zero. If $r^3\sqrt T\to\infty$, the leading regret on the ball is $(2+o(1))m h r\sqrt T$, where
$$
h=\|W^{1/2}(Q^{-1}+BR^{-1}B^\top)^{-1}\|_{\rm op}\,\|W^{1/2}\|_{\rm op}.
$$
The choice $r=T^{-1/8}$ works in both cases and meets the survey’s quantifier of some shrinking neighborhood.

The lower bound fits the actions to the states on the realized trajectory. The residual Gram determines the excitation cost and, after accounting for the nuisance dynamics, the information about directions invisible to nominal feedback. Balancing these two costs on the same trajectory gives the coefficient $2m$. Short pulses or a short block of independent Gaussian inputs attain it. A horizon-dependent policy without a nominal plant, known stabilizer or known $W$ attains the stated leading constant at nonzero centers and at zero centers for $r=T^{-\alpha}$, $0<\alpha<1/6$. Its transient bound is uniform on fixed compact stabilizable sets, with thresholds that may depend on the set and the fixed problem data.

## Shape and timing

Write $H=R+B^\top PB$. Efficient residual information is balanced in the $H$ metric. Requiring the residual Gram in physical coordinates to be asymptotically proportional to the identity multiplies the optimum by
$$
\frac{\sqrt{\operatorname{tr}H\,\operatorname{tr}H^{-1}}}{m}.
$$
This factor is one exactly when $H$ is scalar and can be arbitrarily large even with two inputs. When only a prescribed part of the excitation must be white, the optimal total design raises the constrained eigenvalues to their imposed floor. A sharp-optimal sequence must collect its leading residual information before every fixed positive fraction of the horizon under the local alternatives in the proof. A persistent late Gaussian component with nonvanishing normalized energy cannot attain the sharp constant.

## Every shrinking radius

A finite-dimensional matrix design and a one-dimensional integral give a benchmark $\mathcal L_T+\mathcal I_T$ within universal factors $1/40$ and $3$ for every positive shrinking radius, eventually at each fixed center. The first term pays for estimating directions visible under nominal feedback. The second pays for learning invisible directions. The limiting coefficients at the transitions use a passive Gaussian estimation problem or a sequential Gaussian design problem. At a zero transition and vanishing excitation scale, the manuscript identifies an additive logarithmic cost and a quartic cost, including the factor $1/4$ from sharing one radius budget between two matrices.

## Evidence

The [manuscript](manuscript.md) contains the stochastic lower bounds, matching policies and limiting decision problems. The [verification scope](review/scope.md) maps 131 Lean propositions to finite matrix, residual and information identities. The [exercise](exercise.md) derives the residual accounting and design value. The [literature review](review/literature.md) compares prior rate, timing and experiment-design results. Human technical review is pending. Priority remains unestablished.
