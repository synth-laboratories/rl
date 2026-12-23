# A smaller growth factor for batched elimination

**Yes.** With at most $B$ batches we can bound expected regret by
$$
36 (T/\log T)^{1/B}\sum_{i:\Delta_i>0}\frac{\log T}{\Delta_i}.
$$
Here $\Delta_i$ is the difference between the best mean and arm $i$'s mean. The expectation is over rewards and any learner randomization, for each fixed instance. The constant is uniform in the number of arms $K$, the horizon $T$ and the batch limit $B$. All logarithms are natural. This is a change to the targets in the batched elimination argument of [Esfandiari et al., Algorithm 1 and Theorem 1](https://cdn.aaai.org/ojs/16901/16901-13-20395-1-2-20210518.pdf#page=4). Their [question in Section 8](https://arxiv.org/pdf/1910.04959v2#page=12) asks about extending the geometric-grid improvement of [Perchet et al., Theorem 2](https://www.sylvainchassang.org/assets/papers/batched_bandits.pdf#page=11). We use cumulative targets per surviving arm, with a logarithmic initial scale that reduces the growth factor. We truncate the last list of pulls in a fixed order so no arm exceeds its next target.

## Rule

Fix $T\ge2$ and $1\le B\le T$. Pulls are independent, with fixed arm means and rewards in $[0,1]$. Write $L=\log T$, $q=(T/L)^{1/B}>1$ and $n_0=0$. For $1\le j\le B$ put
$$
n_j=\left\lceil Lq^j\right\rceil .
$$
Compared with the unrounded targets $T^{j/B}$, the new ones equal $T^{j/B} L^{1-j/B}$ before rounding. When $L>1$ the initial targets grow larger. The saving comes from reducing the ratio between successive targets.

The sequence is nondecreasing, $n_B=T$, and $n_j\le q n_{j-1}+1$ for $j\ge2$. In particular, there is no rounding factor multiplying once per batch.

Keep any fixed set of $\min\{K,T\}$ distinct arms. Mark them all active. At stage $j$ plan $n_j-n_{j-1}$ pulls of each active arm in fixed order. When there are fewer rounds left, use exactly that many pulls from the start of this plan and stop. Skip zero-length stages. After a completed nonempty stage with rounds left, write $\widehat\mu_i$ for the active arm's mean over its $n_j$ pulls. Delete all arms more than $2r(n_j)$ below the largest active empirical mean, where
$$
r(n)=\sqrt{2L/n}.
$$
At least one arm remains. Every surviving arm after an untruncated stage has exactly $n_j$ observations. If play reaches stage $B$, the plan of any single active arm suffices to fill the remaining time since there have been at least $n_{B-1}$ pulls already. The rule therefore makes exactly $T$ pulls in at most $B$ batches. Its allocation and length in a batch are fixed before receiving any outcomes from it.

## Regret

Write $D=\sum_{\Delta_i>0}1/\Delta_i$. If the retained set contains no best arm, then $D\ge T$ because all $T$ retained arms are strictly suboptimal with gaps at most one. In that case regret at most $T$ suffices since $qL\ge \log 2>1/2$. If all gaps vanish the regret is zero. Otherwise suppose the set includes a best arm and $D\ge1$.

Pre-generate an independent reward sequence for each retained arm, using its next sample on each pull. Only the first $T$ rewards per arm can be needed. Conditional on the past, the pulls of the next batch have the original reward laws. Thus the expected cumulative regret equals the expected sum of the gaps of the chosen arms. For any one arm and positive prefix length $n\le T$, Hoeffding's two-sided inequality bounds the probability of a mean error exceeding $r(n)$ by $2\exp(-2nr(n)^2)=2T^{-4}$. There are at most $T^2$ tests, regardless of $K$. With probability at least $1-2/T^2$ all the mean errors are within these radii. This event covers adaptive elimination and stopping.

On this event a best retained arm survives every elimination. Any other surviving arm has gap at most $4r(n_j)$ after a completed stage, since comparing its empirical mean with the best arm loses at most two radii and the elimination margin is two more. The same bound holds through skipped stages since the target stays constant.

For each suboptimal arm that receives any pulls let $j$ be its last nonempty stage of play. Its final pull count is at most $n_j$, even if play ends inside a plan. If $j=1$ this is at most $Lq+1$. If $j>1$, survival to that stage implies $n_{j-1}\Delta_i^2\le32L$ and hence
$$
n_j\Delta_i^2\le q n_{j-1}\Delta_i^2+\Delta_i^2\le 32qL+1\le34qL.
$$
The same final inequality holds when $j=1$. The total sum of mean gaps on the good event is at most $34 qL D$. The exceptional event contributes at most $2/T\le 2qLD$ in expectation. This proves the stated uniform bound.

The learner fixes the sample targets in advance but adjusts batch lengths according to the surviving set. This freedom is essential to the model comparison. The proof supplies no guarantee for a prescribed external schedule and makes no claim of optimality among all batch policies.

## Connecting the counts to the calculation

Imagine completing every planned batch and ignoring the global budget, using the same reward sequences. No arm ever uses more than $T$ samples in this extension. The actual run is the prefix of length $T$ in the extended plan. At the first truncation all earlier batches agree and the current plan was already fixed. Empty stages do not change the active set, since the surviving arms have already satisfied the comparisons at that same target. The plan fills the budget because some arm remains active at the end and its final count is $T$. Hence actual counts sum to $T$ and each count is bounded by its extended count. All counts are measurable functions of a finite number of sample sums and comparisons, with fixed ordering to resolve truncation. These are the count conditions in the formal regret bound.
