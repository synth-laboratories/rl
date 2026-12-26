# FRL-618 · When tabular distributional control cycles

For a finite discounted Markov decision process, the answer depends on how the learner represents and updates return distributions. Throughout, greedy control chooses an action with the largest current mean, and $0<\gamma<1$.

## Main result

**A unique optimal policy can coexist with persistent failure of projected distributional Q-learning.** The manuscript constructs a three-state MDP with two actions per state for every uniformly spaced categorical grid of at least three points, including C51. The true optimal action has a strict gap at each state. Clipping makes the projected target favor the opposite of the next state's estimated greedy action. On an odd ring there is no consistent pure greedy fixed point. The deterministic population result holds from the specified mixed start for every positive common step bounded by one with divergent sum. Lean checks this construction and its nonconvergence in `HardControl.clipped_control`. [Lean source](lean/Solution.lean) · [Manuscript, §5](manuscript.md)

With harmonic steps the normalized estimated action gaps have a six-sided polygon as their cluster set. A full circuit takes $6\log((1+\sqrt5)/2)$ on the logarithmic time scale. The manuscript proves the same cluster set almost surely for synchronous independent transition samples and independently chosen single-row updates with compensated steps. It also gives serial population schedules with this behavior.

## Where convergence holds

| Update | Guarantee and boundary |
| --- | --- |
| Exact return laws | With a unique optimal policy, synchronous and asynchronous Robbins–Monro updates converge almost surely under the stated sampling assumptions. With ties, even a fixed priority rule can give nonconvergence. A necessary and sufficient pathwise test uses the weighted record of successor actions. |
| Categorical law mixtures | The same guarantees hold when projection preserves the backup means. Rowland et al. already prove sampled convergence without clipping and with a unique optimal policy. A two-point grid also converges with clipping because the mean determines the entire grid law. [Rowland et al., Theorem 2](https://arxiv.org/pdf/1802.08163v1#page=8) |
| Population quantile updates | Every resolution of at least two has a unique-optimum counterexample for both mixing laws and averaging locations. A single location gives a scalar contraction. With literal law mixing, one median can still cycle, and unequal row clocks can cause failure even under a fixed policy. Under a fixed policy and common steps, law mixing converges to a quantile-inclusion solution. |
| Sampled quantile gradients | For each resolution of at least two, the hard-greedy tabular semi-gradient can cycle almost surely with pinball or any prescribed positive Huber width. Under a fixed policy or one-coordinate greedy control, coordinatewise Robbins–Monro steps yield almost sure convergence to one random solution. It can be an interior point of a quantile interval. |

At $\gamma=0$ each backup depends only on the current reward law. The exact and categorical problems reduce to averaging fixed-law targets. Population quantile targets are likewise fixed, and sampled scores reduce to estimation of reward quantiles.

## Evidence

The [manuscript](manuscript.md) establishes the sampling, martingale and limiting arguments. The [scope audit](review/scope.md) identifies the 54 checked Lean declarations, including the deterministic clipped and quantile counterexamples, the serial order obstruction and the pathwise quantile convergence lemmas. The [literature review](review/literature.md) traces earlier convergence results and the classical switching dynamics. Human technical review is pending. Priority remains unestablished.
