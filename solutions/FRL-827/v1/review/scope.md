# Verification scope

The manuscript analyzes finite-group reinforcement learning with verifiable rewards in explicit shared-policy classes. It classifies persistent learning and eventual loss of coverage, optimizes two specified control classes, and treats entropy laws and exact-zero activation in models with different assumptions. Human review is pending. No priority claim is made.

## Model and quantifiers

| Frozen FRL-827 clause | Result and assumptions |
| --- | --- |
| First-principles entropy–performance law | Theorem 4 rules out an exact interval identity on finite nonconstant affine-softmax rays with positive response lengths. It covers sequence entropy and the two stated length normalizations. Section 10 also gives a different terminal asymptotic for sampled binary dynamics. Section 11 derives an intermediate-scale exponential relation on a truncated radial grid, with explicit approximation error and exponent $\nu/d$. This does not identify a benchmark-wide law. |
| Optimal target entropy under controlled updates | Theorem 3 optimizes expected terminal testing score over history-dependent acceptance masks after a fixed cap forces every informative group to move one grid edge. Its geometric waits give a stochastic entropy path. This analyzes a cap on the step multiplier. General likelihood-ratio clipping, Clip-Cov and KL-Cov have other control classes. |
| Coupled collapse threshold and finite time | Theorem 1 gives an inclusive threshold at pressure one for joint almost-sure success in the binary shared-logit model $X=x+KU$, with finite initial logits, positive iid prompt masses, finite fresh groups and a positive definite $K$ with nonpositive off-diagonals. It characterizes every possible successful subset and exhausts the outcomes almost surely. Theorem 2 and Section 6 give the two-prompt rescue asymptotic, first coverage-loss clock and limiting expected-score crossover. Identical $G,\eta,H_0$ can give distinct outcomes under different feature matrices. The time result is a convergence-in-probability statement in the specified rare regime. |
| Minimax pass-at-one versus pass-at-$k$ | The finite-training frontier is the convex mixture program over target rules at a fixed horizon and cap. The strategy-simplex frontier is a separate optimization over unrestricted terminal weights and includes a tangent lower-bound certificate. Its three-strategy witness achieves zero aggregate price at the prompt-floor optimizer's pass-at-one, while one prompt loses. |
| Positive rare mass and exact zero | The rescue and coverage theorems treat $w=o(1/G)$ with $w>0$. Section 12 gives a conditional-failure discovery identity for that kind of observational event and an exact graph reachability test for opening structural gates. The almost-sure gate extension requires nonnegative interactions and only gated prompts. The polynomial span test assumes always-live logistic sources and the given gate. A permanently masked output remains unreachable. |

A deterministic increase in success on one prompt raises every finite-budget score on that prompt. In the inversion result the scores aggregate over prompts and average over training paths, with repeated testing conditionally independent under the realized policy. No comparison uses a policy averaged before evaluating pass-at-$k$.

## Lean certificate and handwritten proofs

The independent 26 December 2026 replay checked 79 declarations in namespace `Coverage`. The proof source SHA-256 is `e07fbed2715be492ad1bc7e5952bf2f2776f8ab81efa55483bba8c8d6740a9d8`. The replay took 33.0 seconds on macOS arm64, exited zero and produced no stderr or warnings. It used `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean`, Lean 4.24.0 commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Each target type was checked against its declared proposition and uses only `propext`, `Classical.choice` and `Quot.sound`. The independent receipt matched both packaged receipts byte for byte. [Lean source](../lean/Solution.lean) · [Verification receipt](verification.json) · [Replay receipt](../audit_replay.json)

### Group mechanics, signs and persistence

The sign premises model independent renewed finite groups with positive mixed-update multipliers. For example $G=2$ and features $u_1=(1,0)$, $u_2=(-1,1)$ give nonzero interference and critical pressure one. Features $u_2=(-2,1)$ give pressure two with the same determinant. Neither the finite potential-drift estimates nor the clock inequalities assume the signs they help derive.

| Declaration | Machine-checked statement |
| --- | --- |
| `group_update` | The binary standardized group score simplifies to the empirical spread when that spread is positive. The endpoint convention is a model definition. |
| `jump_envelope` | A positive mixed-count step is at least the single-success step and at most the count times that step, under the squared-size identity. |
| `mixed_lower` | With the binary logit substitution encoded by $p(1-p)(1+z)^2=z$, the mixed-group probability is at least $z/2$ for $G\ge2$. |
| `inverse_order` | A coercive finite matrix with nonpositive off-diagonal entries maps a vector into the nonnegative orthant only if that vector is nonnegative. |
| `comparison` | Under the same coercivity and sign conditions, an order between image vectors transfers to their inputs. |
| `column_growth` | If $Kv=\mathbf1$ and $Ku\le m\mathbf1$, then $u\le mv$ on the finite index set. |
| `threshold_row` | A nonnegative Schur row of sum at most one and opponent margins bounded by $M\ge0$ give the scalar lower bound on the focal margin. |
| `obstruction` | Bounds the cumulative multipliers from above when all the supplied Schur-row sums are at most one and the retained and excluded margins satisfy the opposed window bounds. Coercivity and off-diagonal signs of the reduced matrix are premises. |
| `mass_range` | The rescaled integrated potential for each margin takes values strictly between zero and two. |
| `jump_band` | A uniform bound on margin change gives a deterministic two-sided-in-direction comparison for the potential jump, including jumps across zero. |
| `cross_penalty` | The conditional-mean upper envelope controls the excess from replacing one coordinate's exponential factor by another's. |
| `single_move` | One mixed-count update in a specified Gram column satisfies the potential increment inequality from its signed column coefficients and jump bound. |
| `excess` | Sums the off-diagonal excess for a column under its nonnegative coefficients and the identity that they sum to $D-1$. |
| `drift_column` | Bounds a column's potential contribution using the lower and upper mean multiplier envelopes. |
| `small_tilt` | A strictly positive potential tilt can make the explicit drift coefficient no greater than $-l/2$. The move size is fixed separately. |
| `drift` | Combines finite count weights, column signs and mean envelopes to prove a strictly negative weighted drift bound with the indicated tilt. |
| `drift_budget` | A nonnegative potential along a numerical sequence with the given deterministic drift pays a summable cost. Its application to expected potentials is in prose. |
| `signs` | If the margin has bounded jumps and summable exponential charge, it tends to positive or negative infinity. |
| `hazard_budget` | A right-endpoint compensator normalization has a finite prefix sum at most one for monotone nonnegative cumulative hazard. |
| `positive_clock` | Finite telescoping bound for a nonnegative sequence by its supplied positive-increment envelope. |
| `harmonic_compare` | The finite weighted Cauchy–Schwarz inequality underlying the divergent common clock. |
| `critical_hazard` | A finite harmonic-weight sum is bounded by the focal absolute-margin hazard sum under the supplied upper clock and margin conditions. |
| `squeeze_clock` | For a monotone sequence, two surrounding subsequences with asymptotically equal reference times transfer a common normalized limit to the whole sequence. |
| `quota_gap` | Substituting the epoch upper and lower quota forms yields a linear lower bound on the focal margin. |
| `quota_stop` | A focal coordinate below its next quota has the stated upper margin while the other lower quotas hold. |
| `silence_product` | The finite product of no-event probabilities is at least $e^{-2C}$ when each event hazard is at most one half and their sum is at most $C$. |
| `silenced_tail` | A geometric series bounds the sum of the silenced epoch hazards when the diminished pressure remains strictly above one. |

The paper verifies actual probabilities and conditional drifts for its group sampler. It proves the raw-time martingale estimates, logarithmic-density windows, adaptive Bernoulli quota domination, regenerated silenced paths and their positive probabilities. The final exhaustion argument relies on selectively suppressing one supercritical prompt and stopping at the first negative retained margin. The conditional-probability limit rules out infinite unsuccessful updates. Those stochastic statements go beyond the finite inequalities above.

### Rescue exponent and coverage clocks

| Declaration | Machine-checked statement |
| --- | --- |
| `determinant_test` | In the supercritical two-prompt geometry, $0<a<b$ and $b^2<ac$ give $c>b$ and the two strict pressure inequalities. |
| `two_rates` | The displayed two-coordinate inverse applied to ones solves the two linear equations. |
| `race_exponent` | A deterministic margin bound yields the two penalties in the embedded rare-move estimate. Its argument $G$ stands for the log group-size term when applied in prose. |
| `barrier_step` | The decrease in a squared ramp across one bounded move is at most its indicated count-weighted cost. |
| `barrier_cost` | Summing the preceding estimate through a ramp crossing yields the triangular lower bound on total cost. |
| `matching_path` | Increments at least $s$ bound the sum of ramp costs above by the matching triangular term and one initial ramp term. |
| `move_cost` | Under the stated negative sum of margins, the absolute-margin penalty for a rare-only path is bounded by its ramp. |
| `race_tail` | A finite exponential geometric sum is at most $1+1/r$ for $r>0$. |
| `directed_moves` | Either prompt move increases the shared linear progress coordinate by the determinant times its step size, with explicit changes of margin sum and difference. |
| `steering` | A signed scalar quantity stays in its bounded band when steps of bounded size alternate according to its sign. |
| `alignment` | Absolute-margin discrepancy is bounded by either the absolute sum or absolute difference of the margins. |
| `cone_margins` | For positive weights, small discrepancy relative to nonnegative progress gives lower bounds on both margins. |
| `exit_side` | An outward signed step can leave the widening band only from within a jump of the relevant boundary. |
| `outward_budget` | Bounds the sum of hazards with the prescribed decaying exponential envelope before the exit. |
| `rescue_limit` | A two-sided numerical squeeze gives the normalized log-probability limit provided both brackets and the scaled error limits have already been obtained. |
| `coverage_gain` | The mixture of the two endpoint scores minus the baseline equals the scalar gain expression. |
| `single_crossing` | This gain is strictly decreasing on integer budgets when prompt masses and baseline successes lie strictly between zero and one. |
| `calendar_margin` | The rare margin threshold under silence gives the stated easy-margin estimate in terms of $\ell L$. |

The paper proves the embedded hazard ratio from binomial sampling, bounds sums over intermediate easy moves and rare count paths, constructs the matching rescue path, and sums the risk of exiting its cone. It proves the real crossover location and the two sides of the first-passage probability estimate. The limit declaration uses arbitrary positive numerical probabilities obeying its brackets and does not itself construct those probabilities.

### Optimal control and aggregate minimax

| Declaration | Machine-checked statement |
| --- | --- |
| `power_sandwich` | Two derivative bounds sandwich the difference of powers on a nonnegative interval. |
| `power_strict` | The bounds are strict for distinct endpoints and exponent at least two. |
| `budget_peak` | At a positive interior Bernoulli probability satisfying the critical equation, every other probability has strictly larger weighted testing failure for the specified budget. |
| `peak_logit` | The explicit logit critical equation implies this global unique continuous optimizer. |
| `greedy_order` | A unit-step competing path stays behind a nonretreating directed controller until the latter reaches the target, under the stated coupling at ties. The rightward orientation suffices by reflection. |
| `greedy_reward` | The ordering gives terminal reward domination when scores are monotone below the target and the target bounds the competing terminal score. |
| `path_entropy` | For a specified arrival prefix, the indicators and successive entropy increments telescope exactly. The geometric waiting law is in prose. |
| `floor_program` | Exact objective maximum and unique maximizer for the three-strategy floor constraints. |
| `all_budgets` | The alternative strictly improves aggregate success over the baseline at every positive integer budget. |
| `dominates_floor` | The same alternative strictly beats the floor policy at every budget greater than one. |
| `eventual_loss` | The floor policy has strictly greater aggregate failure than the baseline from budget 12 onward. |
| `first_loss` | For the three-strategy fixture the floor policy loses exactly at integer budgets at least 12. |
| `frontier_separation` | Packages the exact pass-at-one values, strict all-budget alternative, strict dominance over the floor policy for larger budgets, and the precise floor loss range. |
| `tangent` | A scalar power tangent gives a lower bound, strict for distinct argument and anchor when the exponent exceeds one. |
| `direction_required` | An improving or equal endpoint with a changed coordinate has strictly positive initial directional gain for the given budget above one. |
| `tangent_price` | A nonnegative mixture of finite-budget tangent lower bounds underestimates the supplied upper price. |
| `derandomization` | The power of the mean failure probability is at most the mean of its power under finite normalized endpoint weights. |
| `omitted_tail` | A positive success floor on the tail yields the stated exponential failure bound. |

The full stochastic coupling, optimal target selection on grids and the law of waiting times are prose arguments. The multi-budget frontier also uses separation, compactness, and a finite active-gradient representation. The all-budget direction test uses a uniform comparison of large powers along a feasible segment, and the sampled path reaching the alternative is constructed separately. For a substantive control example, the exercise computes a two-step optimum with a $1/8$ probability of reaching its target. The floor witness has both a genuine per-prompt loss and strict aggregate gains.

### Support activation and entropy laws

| Declaration | Machine-checked statement |
| --- | --- |
| `fire_positive` | A live logistic or positive-margin gated source has positive step size for a positive allowed multiplier. |
| `first_opening` | Every vertex live after a finite sequence of allowed updates is positively reachable from an initially live vertex. |
| `repeat_fire` | Repeating a positive update from a live source with nonnegative diagonal can make its cumulative movement arbitrarily large along some finite path. |
| `activation_graph` | Finite reachability of a live state is equivalent to graph reachability for the stated deterministic step relation, nonnegative diagonal and nonempty positive multipliers. |
| `fourth_clock` | A fourth-power drift bound follows from the supplied movement envelope, quadratic hazard decay and inverse-margin jump bound. |
| `gated_exponents` | A positive drift sequence with the stated lower power bound cannot be summable when $0<\epsilon<1/12$. |
| `relay` | Along the silenced logistic relay, the second margin is twice the first and the gate stays closed. |
| `triangular_gate` | A unit-triangular finite basis evaluation system with zero evaluations forces every coefficient to vanish. |
| `discovery_bounds` | Finite products for groups of size $G$ obey upper and lower exponential comparisons when individual success probabilities are at most one half. |
| `no_exponential` | The hypothesized large-index entropy and reward envelopes exclude an exact exponential identity with nonzero coefficient along the sampled sequence. |
| `bit_envelope` | Explicit estimates on binary entropy at one coordinate in terms of its contribution to total error. |
| `mean_entropy` | The finite weighted entropy is bracketed by $E\log(1/E)$ plus a linear error using a positive lower weight. |
| `terminal_entropy` | Given those bounds and an accuracy gap asymptotic to $E$, the gap divided by $H/\log(1/H)$ tends to one. |
| `radial_entropy` | The Gibbs entropy equals the log normalizer plus mean radius divided by temperature for the stipulated probability vector. |
| `radial_step` | The centered radial score has the strict mixed-group sign when every winning radius is smaller than every losing radius. |
| `radial_law` | Algebraically eliminates the scale given assumed entropy and radius-moment expansions and retains the multiplicative error terms. |

The gate proof identifies the deterministic path with a finite sequence of positive-probability groups, and uses conditional drift and Borel–Cantelli for the almost-sure result. Prose also supplies the conditional failure-token product identity, the polynomial basis and the degree-limited lattice test. The affine-ray theorem uses analyticity and derives the rare-leaf and reward asymptotics. For the radial law the Riemann approximations, truncation error and moment evaluations establish the hypotheses of the checked algebraic identity. Thus the formal result does not independently attach either entropy law to a transformer training run.

The supplied numerical verifier was rerun from an isolated copy and passed. It checks finite examples and exact or numerical subcomputations, including 4,428 Gram subsets, 12,634 zero crossings in potential jumps, finite rescue brackets, a flow-program comparison, the radius approximation and gate examples. The almost-sure and limiting claims use the arguments in the manuscript.
