# Scope of the formal results

## A finite bound along the actual trajectory

The named result is `StaleValues.target_budget`. Its inputs are an array with one visit per episode and layer, two vectors $A,W$ indexed by layer including the terminal one, a nonnegative $\rho$, total optimal and played values, and an allowance for realized returns above played values.

A visit records the reward, the frozen and current upper and lower values at the observed successor, two mean targets, two fits, the confidence radius and the selected action's quotes. `Good` requires both fit errors to be at most the radius, both retained estimates to lie within the corresponding outward limits, and ordered intervals with the current successor interval nested in its frozen predecessor. The means represent the expected reward plus the corresponding frozen continuation. In Lean they are numbers. Their probabilistic interpretation and the concentration event come from the manuscript.

`Chain` links successive layers. The vector $A$ totals selected upper quotes, carried into the preceding step as current upper successor values. The vector $W$ totals the selected action widths and dominates the sum of current value widths carried into the preceding step. Both end at zero. These conditions use the greedy choice. Total optimal value must be at most $A_0$. The total of observed rewards minus played value must be at most the supplied allowance.

At a visit let $D$ and $d$ be the frozen and current successor widths. The charge is $D-(1+\rho)d$. The upper noise is the upper mean target minus the reward and frozen upper value. The width noise is the difference of mean targets minus $D$. At each step let $F_h$ be four times the sum of radii, plus the sum of charges, plus the larger of the **two sums** of centered noises. The conclusion bounds optimal minus played value by
$$
 \sum_{h=0}^{H-1}(1+\rho)^h F_h+\text{allowance}.
$$
The proof establishes the one-visit inequalities and sums them with a weighted telescoping potential. It allows different lower and upper maximizing actions. A separate result gives the $eHF$ form for $\rho H\le1$ and all $F_h\le F$ with $F\ge0$. The theorem does not take a regret or width recursion as a hypothesis.

## Other finite components

* The replacement argument includes the test, witness comparison, summation of nonnegative decreases and the directional growth and count arithmetic. The geometric proof that chord growth implies volume growth uses integration in the manuscript. The signed-sum argument requires uniform approximation of bounded backups.
* The regression and summation results concern finite errors, charges, square sums, scale choices and propagation. Concentration, selection of the data, simultaneous coverage and the construction of measurable policies are manuscript arguments. The second algorithm uses a separate approximation hypothesis on $Q^*$ and has worse dependence on feature dimension.
* The proof of the kernel count includes finite inequalities for a normalized triangular array. The RKHS representation, positive operator and determinant identities remain in prose.
* The frequency comparison includes finite coefficient budgets, a sign experiment, and bounds for the retained-column calculation. Fourier analysis, the full distribution of adaptive observations, the construction of the two kernels and the asymptotic comparison of their information gains remain in prose.

The Lean results are components of the argument. None of the six statistical or asymptotic theorems, the infinite-dimensional learning procedure, its resources or the lower bounds on minimax regret have been verified end to end. The sharp horizon exponent is open here. Human review and priority are pending.
