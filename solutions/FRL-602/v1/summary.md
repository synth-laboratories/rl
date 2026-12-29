# How large a common denominator can discounting require?

The proposed answer is
\[
 \boxed{\Theta\big(m^S-(m-1)^S\big)}
\]
for $S$ states and at most $m$ actions per player. The constants are uniform. It makes no difference to this order whether we look at one starting state or at the entire value vector.

Write $\lambda$ for the weight on current reward. For small positive $\lambda$, the discounted value can be expanded in integer powers of $\lambda^{1/M}$. The least possible $M$ is its ramification index. To see why the whole expansion matters, consider $\lambda^{1/2}+\lambda^{2/3}$. Its index is six and its leading power is one half.

## Counting the possible branches

Take a square optimal kernel at each state. Write the last state's value as a common level and measure all other values relative to it. The level enters each determinant equation through a matrix with all entries equal, so its degree is at most one. The degree in all variables together is at most $m$.

As the root of the discount varies over its complex choices, a minimal index $M$ gives $M$ different simple solutions. A sparse polynomial root count gives the upper bound $D_S=m^S-(m-1)^S$. This argument bounds the joint index directly.

## Making the powers visible

A chain ending in a zero state realizes $m^{S-1}$. That leaves a factor of order $\min(m,S)$. The paper joins two chains at a shared edge. Each half has a different sequence of gap sizes. Two switches in the stage matrices affect different coefficients of one value. By choosing the switches in the right order, both coefficients can be kept nonzero.

For example, at six states and five actions the construction gives index $4575$. In the scaled first coordinate, the leading power alone only requires denominator $183$. One has to look further to recover the full index. The upper bound in this case is $11529$.

| Quantity | Proposed bound |
| --- | --- |
| General maximum, one state or all states | Between $D_S/10$ and $D_S$ |
| Maximum with a zero absorbing state | $m^{S-1}$ |
| Maximum at two states | $m$ |
| Worst convergence power at two states, $m\ge2$ | $1/2$ |

The last line concerns the rate at which the value approaches its limit. This quantity can stay fixed while the index increases. The exact general maximum and sharp general convergence power remain open here.

## What has been checked

Lean treats the coefficient equations of the two chains, their formal solutions, the effect of each switch and the minimal denominators for even and odd state counts. The paper gives the counting argument, analytic realization in stochastic games and the classification for two states. The scope note describes the division in detail. Human technical review and priority remain pending.
