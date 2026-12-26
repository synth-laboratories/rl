# FRL-815 · The cost of incremental Gaussian prediction

## Main result

At each time $t$, a learner observes $Y_t$ and updates a memory $S_t$ from $Y_t$ and its previous memory. Its memory may contain at most $B$ nats of mutual information about the entire observation history $H_t=(Y_1,\ldots,Y_t)$. Wen, Precup, Van Roy and Singh gave a sufficient condition for such a learner to attain the relaxed Gaussian water-filling benchmark. Their condition uses invertible gains. The criterion below works even when the filtered signal or the water-filling gain is singular. [Pinned paper, Theorems 2 and 3](https://arxiv.org/pdf/2507.21479v1#page=6)

Write $V_t$ for the covariance of the filtered mean $\mathbb E[\theta_t\mid H_t]$, $J_t$ for the precision of its benchmark Gaussian measurement, and $K_t$ for the filtered-mean transition holding the new observation fixed. The incremental optimum equals the sum of the relaxed errors exactly when, for each consecutive pair,
$$
x^\top K_t^\top J_{t+1}K_t x\le x^\top J_t x
\qquad (x\in\operatorname{range}V_t).
$$
The inequality lets the learner transform its old Gaussian measurement by a contraction, add the observable contribution of $Y_{t+1}$ and replenish the noise. A violation gives a quantitative positive lower bound for every incremental learner, including randomized nonlinear ones. The proof examines directions of the full innovation history that the new observation cannot reveal. When all gains are invertible, this criterion is equivalent to the paper's equation (14).

Gaussian optimality and benchmark equality answer separate questions. The manuscript gives two examples where a Gaussian incremental learner achieves the exact optimum and the gap is positive. In one, preserving a small mode early gives an exact gap of $3(1-e^{-2B})$ for $0<B\le(\log 2)/2$. In the other, a small convex program gives the exact optimum even when both gains are invertible and (14) fails.

## Computing the low-capacity value

At a finite horizon, a linear optimization over laws of history posteriors gives the exact unrestricted optimum and specifies an attaining learner. Each step appends the next observation by Bayes' rule and compresses the resulting posterior through a coupling whose conditional mean is the stored posterior. The manuscript gives a finite enumeration with explicit two-sided errors for computable Gaussian inputs with nonsingular innovations.

For Schur-stable dynamics and positive definite process and observation noises, let $a_N$ be the $N$-step optimum from a zero initial state. The long-run optimum equals $\sup_N a_N/N$ from every Gaussian initialization. The gap between this value and $a_N/N$ is $O((\log N)^3/N)$. The construction staggers the startup phases to meet the information bound at every time.

In Figure 7's 300-coordinate system the long-run gap is positive precisely on $0<b<b_*$, where $b$ is the total budget in bits and $99.048<b_*<99.049$. At 80 bits the total gap per time is in $[0.0064099045,0.0064099050]$, with $62.1418$ to $62.1420$ bits allocated to the paired subsystem group. The lower bound allows a joint nonlinear memory for all coordinates. The interval bounds the optimal cost and leaves the exact value at 80 bits and Gaussian optimality there undetermined. [Pinned paper, Case 4 and Figure 7](https://arxiv.org/pdf/2507.21479v1#page=17)

## Active control

Include executed actions in the charged history, and let the current memory determine the action before the next observation arrives. Posterior laws then give an exact finite-horizon and discounted control formulation with endogenous history marginals. Finite POMDPs admit a convergent finite search whose information repair accounts for what actions disclose.

For a fully observed Gaussian vector plant with unrestricted additive control and zero action penalty, the manuscript gives the exact value by a log-determinant convex program. Full observation with additive Gaussian noise has a sharp second-moment stabilization threshold. With a positive quadratic action cost the scalar retained-memory optimum is strictly above a directed-information relaxation throughout the stated stabilizable positive-budget regime. A general closed form for that retained optimum remains open.

## Evidence

The [manuscript](manuscript.md) contains the probability, optimization and limiting arguments. The [scope audit](review/scope.md) maps each of the 40 Lean declarations to the step it certifies. Conditional differential entropy, continuous posterior attainment and the real-data numerical enclosures use the manuscript proofs and the separate interval procedure. The [literature review](review/literature.md) records the closest antecedents and the search coverage. Human technical review is pending. Priority remains unestablished.
