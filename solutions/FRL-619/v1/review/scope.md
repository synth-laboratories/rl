# Coverage of the streaming Q result

The main Lean statement is `StreamQ.uniform_separation_stmt`. It compares estimation risk to each local variance in one explicit family. The sign experiment is finite. The [paper](../manuscript.md) explains how to pass between that experiment and a trajectory.

## The finite calculation

* A parameter selects one signed index in each of $s$ contexts. Its amplitude is shared by all contexts. `mark_kernel` checks the one-step change of observations, and `erase_action` checks uniform action averaging. `spike_optimum` verifies the Bellman update and the unique maximizing action at both values of the bit. `read_center` isolates the parameter by averaging the values of opposite actions at one index.
* A history in Lean consists of $T$ context, index and sign triples in (7). The density is a product at a **fixed** parameter. `density_cross` computes the likelihood inner product. `mixture_square` proves the second-moment bound in (8) after averaging parameters once per history, and `joint_mass` proves overlap at amplitudes $a$ and $a/2$ under the stated information bound.
* `trajectory_obstruction` allows an arbitrary table estimator with an independent, finitely distributed random seed. Its risk is the expected larger absolute error in the two entries used by `read_center`. This is bounded above by expected maximum error of the full table. A direct triangle inequality gives $\gamma^2Ha/8$ here. The paper uses the weaker $\gamma^2Ha/16$ from a testing argument.
* `row_inverse` checks the discounted inverse identity entry by entry. `bernoulli_noise` gives the conditional variance and `local_variance` bounds the row sum of squared coefficients times the variance weights. Uniform pair mass $1/(4sm)$ is used in the weights. The identification of this mass as the stationary distribution is in prose.

For the featured theorem take $s\ge256$, $m=s^2$, $H^2=s$, $1/2\le\gamma<1$ and $(1-\gamma)H=1$. Set $L=\log(1+s/16)$ and take any integer $T\ge4s^3L$. The amplitude is $a=\sqrt{s^3L/(4T)}$. This smaller choice than the inverse hyperbolic cosine in the manuscript keeps the logarithmic order. For every estimator and any fixed pair of opposite entries as above, some allowed instance with positive amplitude $a$ or $a/2$ has risk $r$ satisfying
$$
 r\ge \gamma^2Ha/8,\qquad
 s\,v_i\log(8s^3)\le65536\,T r^2
$$
for every marginal variance $v_i$ in (1). There are $D=4s^3$ entries. For example, $s=256$, $H=16$, $\gamma=15/16$ and any integer $T$ above the displayed threshold satisfy the size assumptions. The estimator and the instance may vary with $T$.

## Further formal statements

* `sandwich` gives (16) from the linear equation, the perturbed policy inequality and an upper comparison for the maximum. `support_gain` proves the minimum of the mass and square-root support bounds given the support and weighted variance hypotheses.
* `positive_discrepancy`, `tie_contrast`, `abel` and `contrast_cost` prove the order and summation steps used for (25) and (26). `first_contrast` checks the first nonzero contrast in the chain recursion when the two visiting frequencies differ. Its $r$ counts intermediate states, so the path length is $r+1$.

The equivalence of path experiments, general randomization, asymptotic comparisons, binary-action minimax result, streaming algorithms and their statistical analysis, Gaussian limits and full matrix criterion are in prose. Human review is pending. No priority conclusion follows from these checks.
