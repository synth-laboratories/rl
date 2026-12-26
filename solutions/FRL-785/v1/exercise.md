# Worked Examples: Spectral Sweeps, Initiation Budgets, and State–Action Coverage

The exercises use the center-attractor path, the multiwell path, and the reset lower bound from the [manuscript](manuscript.md).

*Human technical review is pending. No priority claim is made.*

### Reference Definitions

$L_{\rm dec}$ is the least number of decisions for each fixed pair to have at least a one-half chance of being observed from every decision-state start. $C_{\rm dec}$ requires every pair to be observed on the same run with probability at least one half. A decision invokes a primitive or starts an available option. Primitive time charges each action taken during an option. For a target pair $x$ the substochastic matrix $Q_x$ records transitions to the next decision state on an epoch that avoids crediting $x$.

## Common Mistakes

1. **Equating marginal and joint coverage.** Ten targets with individual survival probability $1/2$ need additional blocks to give a joint guarantee. The same trajectory can miss different targets on different runs.
2. **Counting an option as one primitive step.** One decision can be a stochastic sweep of the entire path. Its duration enters the primitive-time bound.
3. **Counting a state as an action sample.** Visiting an interior state inside a Right sweep provides a Right sample there. It provides no Stay sample.
4. **Using only the number of initiation states.** The sawtooth upper bound uses a specified placement at the well centers. Putting the same number of starts in one well can leave a different well untouched.
5. **Inferring the policy from potential monotonicity alone.** With stochastic outcomes the option compares expected discounted continuation values. The sweep proof uses stochastic ordering and a sufficiently high intrinsic discount.

## Questions

1. On the center-attractor path with $p=3/5$ and half-width $m=4$, calculate the primitive probability of escaping a single excursion from distance one. Give a lower bound on the worst-pair marginal covering length with endpoint-only starts.
2. The signed global pair gives conditional success probability $1/12$ in each two-decision block. Show why sixteen decisions suffice for one fixed pair. If $S=9$ and $A=2$, give a valid number of decisions to cover all pairs together. With $\epsilon=1/2$, how does the success probability change when the two prescribed decisions need the exploration coin?
3. A path has $r=3$ wells, each with half-width $w=4$, and $p=13/20$. Two point options place their initiation states in two different well interiors. Give the lower bound from the third well. Explain what changes when both directional sweeps are available at all three centers.
4. On a three-action path with two hard-endpoint sweep options and eleven states, compute the general reset bound for action Stay at the midpoint. Can an intra-option visit to the midpoint contribute to this particular pair?
5. Consider $Q_x=\begin{pmatrix}1/2&1/4\\0&1/4\end{pmatrix}$. Compute its gap, its fundamental matrix, its worst expected hitting time, and its marginal covering length for $x$.
6. On the length-$\ell=8$ lock, all chosen eigenvectors are constant on the lock and the start is the hub. Give the median lower bound for the last advancing action. Explain what changes if background interruption is added.

## Worked answers

**1.** The drift ratio is $\rho=(2-3/5)/(3/5)=7/3$. The harmonic escape probability is

$$
h_4(1)=\frac{7/3-1}{(7/3)^4-1}=\frac{27}{580}.
$$

In $t$ decisions at most $t$ excursions can start before the first endpoint visit. Their union has probability at most $27t/580$. A median requires $t\ge\lceil290/27\rceil=11$. The simpler uniform bound in Theorem 1A gives $t\ge\lceil(7/3)^3/2\rceil=7$. The two point options cannot affect the walk up to this first endpoint visit.

**2.** Failure after eight blocks is at most $(11/12)^8\approx0.499$. Conditional bounds permit the process to start each block at whatever state the preceding block left. Since $\lceil\log_2(2\cdot18)\rceil=6$, a valid joint budget is $16\cdot6=96$ decisions. The explicit two-choice ε-greedy witness has success probability at least $\epsilon^2/12=1/48$ when $\epsilon=1/2$.

**3.** Here $\rho=27/13$. The third well contains no initiation state and the covering length is at least $\lceil(27/13)^3/2\rceil=5$ decisions. The width dependence is exponential even though this small instance gives a modest bound. With both sweeps available at the centers, the walk can call a sweep before exiting a well, and can reach either global endpoint without a succession of outward primitive draws. Intermediate pairs receive intra-option credit and the endpoint passages give direct primitive samples.

**4.** The distance to the closest endpoint is $5$, so $L_{\rm dec}\ge\frac12(5/3)^5=3125/486$, or seven decisions after rounding up. A transit through the midpoint inside a sweep executes a directional action. Stay requires an actual primitive choice of Stay at the midpoint.

**5.** The spectral radius is $1/2$, giving gap $1/2$. The inverse is

$$
N_x=(I-Q_x)^{-1}=\begin{pmatrix}2&2/3\\0&4/3\end{pmatrix}.
$$

The maximum expected hitting time is $8/3$. The one-step maximal survival is $3/4$. Two-step survival from the first row is $7/16$ and from the second row is $1/16$, so the pair's worst-start median is two. The numbers satisfy $2\le 8/3\le4$ from the spectral criterion.

**6.** Starting outside the lock, crediting the last advancing action needs eight consecutive advancing draws within the lock, each with probability at most $1/2$. The per-decision probability of finishing such a run is at most $2^{-8}$, so the median is at least $128$ decisions. Background interruption can return control after an option arrival, but no option implements an advancing lock step. The same lower bound therefore applies.

[Summary](summary.md) · [Full argument](manuscript.md)
