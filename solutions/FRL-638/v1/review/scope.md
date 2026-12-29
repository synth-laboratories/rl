# Scope of the formal results

## A finite incentive bound

In §§14–16 a player tries to anticipate the sign of a future collective decision. The Lean result `FlowGames.deviation_bound` compares a follower $f$ and a deviating player $g$ in finite experiments. Each has a probability vector, a sign $s_i$ on each outcome, observation cells $R_t(i)$, and a choice of magnitude at most $C$ in each cell at each step. The experiments can have different probabilities, observations, time sets and bounds $C_f,C_g$.

For either experiment put
$$
 P=\sum_{t,r}\left|\sum_{i:R_t(i)=r} p_i s_i\right|,
 \qquad D=\sum_i p_i |m_i-s_i z|,
$$
where $m_i$ is the terminal population statistic and $z$ the target on the positive branch. Zero-mass cells require no convention for conditional expectations. For nonnegative $C$ the greatest expected product of the sign and the sum of the choices over all cell rules is exactly $CP$. This optimization takes the observations as given.

The realized payment adds the early and late rewards to $K x_i m_i$, with $|x_i|\le1$ and $K\ge0$. The two experiments must have the same $K,z$ and starting value. `Verified` requires three identities on each outcome. The early reward plus a midpoint value equals the starting value plus noise minus early loss. The late reward plus $K x_i s_i z$ equals the midpoint plus the signed contrast plus noise minus late loss. The contrast equals a third noise plus the sum of choices. The two losses must be nonnegative. The sum of the first two noises and the signed third noise must have mean zero.

The increase in expected payment is then bounded by
$$
 C_g P_g+C_f P_f+K(D_g+D_f)+\mathbb E_f[\text{early loss}+\text{late loss}].
$$
The proof groups outcomes by what the player sees and accounts separately for replacing the terminal statistic. `toy_verified` and `gain_attained` exhibit two valid binary experiments. Revealing the sign instead of hiding it yields a gain of one and attains the bound. This example establishes sharpness in the finite comparison. It need not arise in a continuous game.

## How the other components are used

* **Slow convergence (§§2–4 and 19).** The file covers scalar cost comparisons, the implication from an eventual positive inverse square-root logarithmic lower bound to failure of every polynomial rate, and a conditional diagonal argument. Other results track exclusion of one observation, variation, a transformed cost and the algebra of the variance lower bound. The equilibria, their uniqueness where asserted, the stochastic variation calculation and the bounds on the laws use the manuscript.
* **Information and recovery (§§5–13 and 17).** A four-outcome example distinguishes couplings with the same marginal by a product test. The file also treats projection, finite entropy inequalities, a finite energy calculation, persistence given frequency and integrated logarithmic inequalities, tracking errors and the independence of a uniform difference from either supplier in a finite abelian group. It does not construct a Brownian bridge, solve a partial differential equation or show that a population can implement the required records.
* **The late sign (§§14–16).** The remaining results include spread identities, cancellation of common drift, scalar estimates for phases and crossing probabilities, and the balance between two errors. `sign_rate` assumes bounds on the two prediction terms, both discrepancies and the follower's expected loss. The rate for those inputs, the heat identities and the convergence of the flow require the manuscript.

The model and admissible deviations are specified in §1. The general recovery argument permits distinct player roles. The symmetric rate concerns one example. None of the continuous-time equilibrium, selection or recovery theorems has been formalized end to end. Human review and priority are pending.
