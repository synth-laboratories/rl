# Verification scope

The manuscript gives an almost-sure wrong-action limit for ordinary unregularized multi-epoch PPO-Clip with a learned TD critic. It classifies constant steps in the specified binary family, proves a global policy and critic convergence condition for vanishing steps in layered tabular MDPs, and derives a small-step stationarity bound and a rollout-count comparison. The frozen question also asks about a general stability boundary. The manuscript leaves that boundary open for arbitrary constant-step MDPs and coupled parameterizations.

## Model and quantifiers

The learner runs independent complete on-policy trajectories in finite layers with finite action sets, bounded rewards and finite initial logits and critic entries. Ratios use denominators fixed at the collection policy. The actor takes ordinary minibatch gradient ascent on the signed clipped minimum, with discounted transition weights and detached truncated GAE. The critic has a separate value entry at each state and uses a tabular TD semigradient with its own trace. Each layer has its own logits. The algorithms use finite clipping widths, no explicit KL term or projection, and no advantage or gradient normalization. The general results allow frozen advantages or simultaneous recomputation from stored paths, with the critic-step bounds ensuring bounded critic values. They allow reshuffling and sampling with replacement with the stated sample-count conventions. Human review is pending.

- **Constant steps.** The exact classification uses one binary decision followed by one-action states with deterministic final payments and finite return support. Last-layer values become exact after all outcomes have been seen, and the root critic still applies a constant-step TD update to each batch. The cutoff for universal zero liminf value gap is within that family. No positive constant step gives universal last-iterate optimality for $K\ge2$, even when the clip is inactive in the limiting rare recursion. Convergence to a wrong corner and recurrent excursions are distinct outcomes.
- **Vanishing steps.** The manuscript assumes positive square-summable, nonsummable actor and critic steps, with their ratio eventually nonincreasing or eventually bounded away from zero. The iterated-logarithm exposure condition gives sufficiency for both traces and both protocols. In the monotone class its failure permits a policy counterexample for $H\ge2$ and both traces below one. For actor trace one the actor uses the full return and the policy still converges. The critic still needs adequate cumulative step weights for a universal tracking guarantee. The comparison also covers the stated decreasing majorants and minorants.
- **Finite time.** At sufficiently small effective steps and a fixed positive critic-to-actor ratio, the analysis controls the mean squared gradient and mean visitation-weighted squared critic error. It uses no lower bound on action probabilities or state visitation. The ratios stay inside the clip by a deterministic step bound. This theorem gives stationarity and tracking for that regime.
- **Fresh rollout speed.** The $K$-fold leading hitting-time improvement uses a deterministic-return example and the same per-update actor step. The wider small-step comparison at matched total actor and critic steps shows the same bounded-time fluid limit. The separate two-Bernoulli lower bound is for value error and charges fresh episodes.

## Lean certificate and handwritten proofs

The pinned certificate records 54 declarations in `ClosedLoop`, including `ClosedLoop.reversal_iff`. It records Lean commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, source SHA-256 `3b909d93464c4c7b74c8b67b23e837ee1dafff6044da746678e0629c0ed12b1c`, and exit code zero. The checked declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](../lean/Solution.lean) · [Replay receipt](verification.json)

### Constant-step algebra and stopped-process bounds

In the headline proposition, `Reversal` is an explicit existential over positive $h,z$ with $h+z\le b$ and a mixture probability $0<q<1$. It requires positive linear return gap, negative rare jump for the better action, and positive opposite rare jump. The jumps use explicit scalar recursions with an active step at equality. This is the two-point law against a deterministic opponent in the limiting model. The equivalence uses strict $t<b$ and $T<Kt$, where a positive recursion reaches upper log threshold $T$ after $0<j<K$ moves. The finite positive lower log threshold $L$ corresponds to $0<\epsilon_-<1$. The prose also handles the case of no lower suppression, the finite-probability equality branches, random stationary baselines for general $B$ and $\beta$, and the actual almost-sure limiting process.

| Declaration | Machine-checked statement |
| --- | --- |
| `ratio_derivative` | Derivative in the log-odds shift of the scalar probability ratio for $0\le p\le1$. |
| `signed_clip` | Strict inactivity is equivalent to crossing the upper ratio with positive advantage or the lower ratio with negative advantage. |
| `two_pass_limit` | Limit for two passes with one rare sample, away from a clipping equality. |
| `rare_branches` | Both signed clipping cases for each outcome of the concrete win/loss fixture, with their finite-probability limits. |
| `wrong_corner` | Exact one-pass gaps and opposite drift signs for two clipped passes, with optimal-direction signs for two unclipped passes. |
| `swing_corner` | Positive mean gap and two strictly positive corner jumps for the swing fixture. |
| `critical_mass` | Existence of a strict value gap with one zero and one strictly positive jump. |
| `two_attractors` | Explicit strict value gap and two negative jumps at asymmetric widths. |
| `unique_cutoff` | Unique positive initial increment reaching a positive upper log boundary at each positive pass index. |
| `positive_cutoff` | Exact criterion for the active-at-equality halted positive recursion to exceed or equal its linear comparison throughout a range. |
| `negative_bound` | Bound on the magnitude of negative moves and a strictly improved second-pass bound. |
| `reversal_iff` | The explicit two-point scalar mixture with opposite drift signs exists exactly past the indicated cutoff. |
| `two_epochs_iff` | The reversal criterion for two epochs reduces to $b>T$. |
| `finite_ratio` | A strict finite-positive-$p$ ratio comparison and a derivative bound when a candidate logit change has a positive upper envelope. |
| `repeated_moves` | The unclipped recurrence exceeds the linear $Kh$ comparison for any nonzero $h$ and $K\ge2$. |
| `log_curvature` | Pointwise quadratic upper bound for $\log(1-z)$ on the truncated Taylor interval. |
| `inverse_curvature` | Pointwise quadratic upper bound for $(1-z)^{-1}$ on the same interval. |
| `critical_block` | Given the finite weighted first- and second-moment hypotheses on truncated displacements, the log potential has strictly negative drift when the supplied lower second-moment scale is positive. |
| `attractive_block` | The reciprocal potential has negative drift given the stated upper second moment and negative first moment. |
| `trap_probability` | A one-step supersolution dominating an exit readout bounds all finite iterates of a locally finitely supported probability kernel. |
| `survival_bound` | A finite-horizon average bound from nonnegative potential and superharmonicity and drift premises. |
| `critical_exit` | The kernel iterates of the nonnegative survival readout tend to zero given a family of such drift inequalities. |

The proof on the actual binary process derives full outcome discovery, rare-event block moment estimates, anti-concentration for the stationary critic, and control of equality branches and block overshoots. It establishes that the kernel and moment comparisons apply, and proves almost-sure attraction and recurrence, the convergence probabilities, and the logarithmic sampling asymptotics. The proof of the inclusive range endpoint and the general random-baseline worst-case comparison also uses the handwritten finite-$p$ dynamics. The one-pass, wrong-corner, critical, recurrent and bistable examples get their trajectory claims from that stochastic argument.

### Layered exploration, convergence and the slow-critic construction

`Row` links actual logits to a drift-only row with a bounded shift and bounded row sum. Its small increments are controlled by the per-action exposure. `Expansion` supplies vanishing remainders, convergent noise, and lower bounds on the actor and value increments. These are premises derived from the batch dynamics, without a premise of convergence to an optimal policy. `Reach` specifies the positive-fraction exposure inequality from each parent action. `ChainRow` imposes the opposite drift direction, small nonnegative time increments and bounded perturbations. The paper constructs these data from the late clamped auxiliary process.

| Declaration | Machine-checked statement |
| --- | --- |
| `normalized_clock` | Each action's increment is the row-time increment times its softmax probability. |
| `inverse_bound` | An inverse drift-logit exponential grows at most linearly in the accumulated normalized clock. |
| `action_log` | Each action's cumulative exposure lower-bounds the logarithm of normalized time up to a positive factor. |
| `state_log` | The converse bound on the log of accumulated row time, from the row sum and inverse exponentials. |
| `exploration` | Per-action exposure lower bound in terms of the log of row time, with then-fixed constants. |
| `all_actions` | Infinite row time implies infinite normalized time and every action exposure. |
| `persistent_gain` | A persistent positive drift proportional to an action's exposure is impossible on an infinite row clock. |
| `no_recrossing` | A bounded scalar path with vanishing increments and convergent perturbations converges under eventual upward movement away from finitely many levels. |
| `policy_energy` | Squared softmax-gradient energy is bounded below when the value stays a positive distance from every action level. |
| `optimal_row` | Under the row expansion and infinite time, value converges to the maximum action level and each strictly suboptimal probability tends to zero. |
| `path_clock` | Iterating the exposure comparison down $k$ edges gives an iterated-log lower bound. |
| `abel_floor` | Endpoint term bounded by the weighted increment sum and initial contribution for nonnegative antitone weights. |
| `critic_clock` | A divergent antitone weighting of the iterated-log lower bound gives divergent critic exposure. |
| `moment_transfer` | Abel comparison for an upper bound between two cumulative paths. |
| `critic_tracking` | Scalar tracking with a converging target and additive converging cumulative noise, when the weights are in $[0,1]$ and their sum diverges. |
| `path_tracking` | The abstract path and critic-clock lemmas give scalar tracking at a reachable row with the required target and noise limits. |
| `chain_inverse` | A lower bound on the inverse logit along a negative-drift row. |
| `rare_bound` | The continue probability times one plus row time stays bounded. |
| `child_ceiling` | Child exposure is bounded by a constant times the log of parent exposure. |
| `slow_critic` | The child-clock upper bound persists under antitone weighting. |
| `root_abandoned` | The continue probability tends to zero if the negative-drift row keeps accruing time. |
| `unreached_target` | The terminal critic remains below a threshold when its actual cumulative weights are bounded by the exposure comparison and the error budget. |
| `chain_cost` | A positive cost below the eventual reward scale makes every permitted sampled trace target negative under the terminal cap. |
| `strict_instance` | An explicit two-action row satisfies the abstract expansion, has divergent row time, and converges in value while losing its strictly suboptimal action. This witnesses the consistency of the row hypotheses. |

The paper derives the conditional batch expansion for signed clipping, controls the martingales and verifies row reachability and backward value/critic induction. It also provides the schedule class extensions, actual infinite sampling, and the converse chain on an event of strictly positive probability. In the converse the actual weights obey the needed bounds and the cap never acts. Those process-level implications are outside the named Lean propositions.

### Stationarity and rollout comparison

The `Field` premises state the sign, alignment and layered-weight relations and a bound on downstream target leakage. The certificate proves a positive potential-drift inequality from these hypotheses and checks the separate telescoping argument. The manuscript supplies the model's realization of those premises.

| Declaration | Machine-checked statement |
| --- | --- |
| `zero_baseline` | An action-independent local baseline cancels in the probability-weighted gradient. |
| `future_error` | Nonnegative downstream leakage is bounded by the visitation-weighted target error under the layer and visitation inequalities. |
| `triangular_drift` | Sufficient layer weighting makes the combined drift dominate a positive multiple of the tracked squared errors. |
| `ratio_envelope` | Logit displacement bounds the multiplicative softmax ratio without a probability floor. |
| `off_diagonal` | The sum of distinct pair products of a centered finite population is minus the sum of squares. |
| `prefix_bound` | A scalar discrete prefix inequality yields an exponential bound. |
| `stationarity` | The assumed per-step potential-drift and noise bounds telescope to the average error bound. |
| `hit_price` | The deterministic hitting transform has derivative $1/[p(1-p)]$. |

The handwritten finite-time proof builds the potential, checks the conditional reused-buffer moments and applies the finite inequalities to both protocols. The extension to all inner iterates, the hitting-time argument with a learning critic, the matched-budget fluid comparison and the fresh-sample information lower bound are also handwritten. The Python verifier checks finite recursions, derivatives, clipping thresholds, trace targets and simulated rollout comparisons. The universal and limiting theorems use the analytical arguments.
