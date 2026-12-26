# Verification scope · FRL-835

The [manuscript](../manuscript.md) has SHA-256 `689a4112dd42c34e544576643d5352682dd35ed5aa72c3d58f874abb11e59291`. The [Lean source](../lean/Solution.lean) has 115,519 bytes and SHA-256 `cddc63900f7786c12dd05953daa84aab615ad80705dbf1255bb0b3501f774bb3`. The frozen question has SHA-256 `da30f780b8d8466f46e30320b2086003a9f715f324faea654796de57ef0e5ec0`. [Primary sources and prior art](literature.md)

Human technical review is pending. Priority remains unestablished.

## Model and results

The regret experiment uses iid loss vectors in $[0,1]^K$. The learner acts before each observation and then sees the whole vector. Pure $\varepsilon$-privacy applies to every fixed-input action prefix under replacement of one whole vector. Observations and internal counts are kept private. Gaps are given in sorted order for the definition of the minimax class. The location of the means and their assignment to labels are unknown.

| Clause of the question | Established result and boundary |
| --- | --- |
| Fixed profile at every finite horizon | Theorem 1 characterizes the minimax value up to universal constants in the product model. This case permits ties, all-zero gaps, degenerate means and every positive privacy parameter. The same base mean $p$ is chosen before summing regret over the horizon. The lower benchmark uses inverse temperature $\varepsilon$. The full-block mechanism releases a draw at $\varepsilon/2$. |
| Eventual regret | Theorem 2 gives the rank-weighted formula with the saturation term $H$ for a unique best action. It describes the supremum over horizons for both product and dependent-vector data. Its upper bound works anytime and its lower bound uses product laws. The finite-horizon benchmark and these eventual bounds have different domains. |
| Doubling gaps and the Uniform Hypothesis | Section 10 tests constant-factor balancing of expected mistakes on the proposed sampling scale. The two diagnostics are for that formulation. The full-block Laplace bound gives the worst-case minimum-gap order without a horizon logarithm. Cesari and Colomboni already established that order using a random prefix. |
| Noise families and calibration | Theorem 4 gives constant-factor finite-horizon profile optimality for Gumbel, Laplace and positive exponential selection after Bernoulli conversion. The counterexample for each raw-loss version concerns its finite-horizon competitive ratio. The scale calculation uses whole-vector replacement. |

## Independent replay

**PASS on all 110 stated Lean propositions.** The 26 December 2026 replay used `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean`, exited zero in 68.4 seconds and produced empty stderr. The independent receipt matches both existing receipts byte for byte, with SHA-256 `150cdc857a93309538e22aef2a267f6e85166c4fdaac5eab1d582c04a6a9adf9`. The checked platform is macOS arm64, with Lean 4.24.0 at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The Mathlib manifest SHA-256 is `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`. [Verification receipt](verification.json) · [Replay receipt](../audit_replay.json)

Each theorem was checked against its named proposition. Every reported closure contains only `propext`, `Classical.choice` and `Quot.sound`. The checked file contains no project-specific axiom or admitted proof. Below, every declaration name has the prefix `PrivateExperts.`.

### Private selection and count order

| Declaration | Checked conclusion |
| --- | --- |
| `partition_pos` | The finite exponential normalizer is positive on a nonempty index type. |
| `choice_law` | Gibbs probabilities sum to one and are strictly positive. |
| `tilted_ratio` | Two Gibbs weights have the exact exponential count-ratio identity. |
| `choice_private` | Score changes bounded by one give the factor $e^\varepsilon$ at inverse temperature $\varepsilon/2$. |
| `single_block` | A factor inequality at one block extends to the finite product of point probabilities when all other factors agree. |
| `private_mixture` | Mixing scalar private comparisons with the same nonnegative weights preserves the factor. |
| `likelihood_order` | The cross-multiplied Bernoulli likelihood order includes means zero and one and admissible integer counts. |
| `pair_posterior` | An involution that exchanges two gap functions and orders the paired likelihood yields the unnormalized posterior ordering. |
| `cross_order` | Nonnegative cross-products control the two weighted risks and their normalizers. |
| `swap_bayes` | Ordered posterior costs and count-swap inequalities imply dominance by Gibbs risk at inverse temperature $\varepsilon$. |
| `group_bound` | Changing at most the supplied finite set of rows gives the group factor for a scalar row-private function. |
| `exchange_rows` | Disjoint finite row sets of equal cardinality can be exchanged by a permutation fixing all other rows. |
| `pair_transport` | After a row permutation, the two swapped binary columns disagree only on a set of size equal to the count difference. |
| `orbit_private` | Group privacy compares finite sums over permutations of the two column-pair orbits. Probability conditioning and disintegration over overlaps are in §3. |
| `colder_better` | Increasing inverse temperature reduces Gibbs risk for a cost list increasing in count order. |

The paper proves that a uniformly permuted rank prior gives the stated posterior and conditional string laws. Row symmetry and averaging over overlap give the probability coupling. The kernel certifies finite factors and inequalities. Causal marginalization, the common-location minimax lower bound and the complete online transcript are in §§2–3 and 7.

### Subsets and the high-count tail

| Declaration | Checked conclusion |
| --- | --- |
| `subsample` | The inclusion/exclusion inequalities imply the amplification factor $1+q(c-1)$. |
| `amplification_budget` | For subset fraction at most $1/32$ and $\varepsilon\le1$, the resulting factor is at most $e^{\varepsilon/2}$. |
| `miss_budget` | In the stated count range and at sample-length ratio at least 256, the subset inclusion chance is at most $1/8$. |
| `flip_update` | One flip changes the two averaged probabilities within the displayed additive and multiplicative bounds. |
| `flip_path` | Successive flips with equal starting probabilities give the exponential comparison along the count path. |
| `distant_counts` | The diameter bound on subset counts gives the comparison for a count difference of at least $2n$. |
| `tail_mass` | The low-count pairwise comparisons bound the upper-tail mass. |
| `tail_risk` | The cost comparison holds with an additive upper-tail cost term. |
| `scaled_cut` | The flip and far-count estimates retain sufficient slack at inverse temperature $3\varepsilon/8$. |

The conditional hypergeometric distribution of subset counts, Bernoulli concentration and the upper-tail error proportional to $\bar\Delta$ are in §§4–5. The same sections verify the hypotheses needed by the finite comparison.

### CDF slopes and winner transport

| Declaration | Checked conclusion |
| --- | --- |
| `mix_pos` | Averaging two strictly positive consecutive entries preserves positivity. |
| `ratio_chain` | The adjacent ratio order is transitive for positive arrays. |
| `ratio_mixing` | The adjacent ratio order is preserved by a common Bernoulli averaging step. |
| `average_shape` | Positive decreasing log-concave shape is preserved through iterated Bernoulli averaging. |
| `average_order` | Two Bernoulli parameters in order give the corresponding ratio order of averaged arrays. |
| `binomial_derivative` | The derivative of the averaged array is a count times an adjacent difference of the one-trial-shorter average. |
| `slope_order` | The normalized negative log slope at a fixed threshold is nonnegative and nondecreasing in the success parameter. |
| `slope_integral` | The log difference across parameters is bounded by the upper-end slope times interval length. |
| `average_const` | Constant arrays retain their value under averaging. |
| `average_linear` | Averaging commutes with real linear combinations. |
| `average_compare` | Pointwise order on the finite support implies order of the averages. |
| `increment_average` | Advancing the array index commutes with Bernoulli averaging. |
| `tilt_covariance` | A decreasing weight and an increasing array give the opposite-order covariance inequality. |
| `average_square` | Averaged squared deviation equals squared mean deviation plus the binomial variance. |
| `weighted_shift` | Averaging the count-weighted array reduces to a shift of the shorter average. |
| `mean_shift` | The weighted displacement from the mean has the stated exact normalized-slope form. |
| `excursion` | The positive count excursion has average at most $\sqrt N$. |
| `low_mass` | A sufficiently small normalized slope forces less than half the tilted weight onto the low-CDF entries. |
| `locate_plateau` | A high-CDF array index lies within the displayed slope and square-root displacement below the original mean. |
| `shifted_plateau` | A three-square-root shift or the zero-parameter endpoint forces the averaged CDF to at least $4/5$. |
| `plateau_displacement` | The required parameter shift exists with magnitude at most two slopes plus $5/\sqrt N$. |
| `tail_algebra` | The integrated log comparison gives the explicit constant 13 in the square-root tail estimate. |
| `sharp_slope` | A positive decreasing log-concave array with the two one-step bounds has the explicit lower derivative estimate at a small tail probability. |
| `race_derivative` | Log derivative of the left exponential-race CDF is the stated positive expression. |
| `race_slope` | That log derivative is nonincreasing in its argument. |
| `race_concavity` | The left CDF has the three-point log-concavity inequality at equally spaced points. |
| `race_drop` | A difference of exponential tails admits the stated lower bound from a bounded relative shift. |
| `race_neighbors` | The explicit neighboring exponential terms meet both relative difference conditions on the indicated ranges. |
| `left_conditions` | The lower race array satisfies the shape and sharp-step hypotheses at inverse temperature at least $3/8$. |
| `right_conditions` | The reflected race array satisfies the same hypotheses. |
| `race_isoperimetry` | The two race-tail arrays obey the small-tail derivative lower bound with factor $1/200$. |
| `negative_mgf` | The one-trial negative exponential moment has the stated quadratic upper bound. |
| `mgf_induction` | The one-trial bound extends to the binomial average by induction. |
| `tilted_mgf` | For weights in $[0,1]$, a positive weighted mass gives the displayed exponential-moment bound on its centered count. |
| `rate_optimizer` | Optimizing that scalar bound and using the linear bound yield the minimum of the bulk and saturated tail scales. |
| `centered_derivative` | The weighted centered count equals the negative binomial derivative times $p(1-p)$. |
| `reference_slope` | The reference-array lower-tail derivative has the stated upper bound, with factor 12 on the specified interior parameter interval. |
| `mirror` | Complementary arrays average to complementary masses under reflected Bernoulli parameters. |
| `experiment_smooth` | Each finite averaged array is differentiable in the parameter. |
| `mirror_identity` | Reflection also identifies the derivatives at the complementary parameters. |
| `race_mirror` | The reflected race array is the exact complementary array at the prescribed threshold shift. |
| `scale_gap` | At length ratio at least $6{,}250{,}000$, the race lower slope strictly dominates the reference upper slope. |
| `lower_cross` | At equal CDF values at most $1/2$ the race derivative is strictly more negative. |
| `crossing_slope` | The strict derivative comparison at any common CDF value follows using the reflected upper tail. |
| `downward_crossing` | A continuous scalar function with negative derivative at each zero cannot cross upwards on the tested interval. |
| `binomial_crossing` | For a fixed score threshold, the two CDFs preserve their order as the gap increases in $[0,1/4]$. |
| `strict_averages` | Strict entrywise order is preserved when averaging with a Bernoulli parameter in $[0,1]$. |
| `transported_winner` | Under the specified CDF identities and score minima, the unique race winner's gap is at most the gap of the reference winner. |

The certificate uses a direct fixed-threshold crossing proof. Section 6 of the manuscript states the comparison via an implicitly defined transported threshold. The matching CDF values, independent-uniform coupling and almost-sure absence of score ties establish the probability comparison. The length ratio in Lean is a sufficient explicit constant. The proof needs a positive sample size on the race side and covers a zero-sample reference. For a concrete admissible regime take $n=1$, $N=6{,}250{,}000$, $p=1/4$ and gaps $(0,1/8)$, and use the distributions constructed in §6.

### Block clocks, lower bounds and weighted costs

| Declaration | Checked conclusion |
| --- | --- |
| `block_sum` | Dyadic block upper comparisons over the stated index ranges charge disjoint finite benchmark ranges. |
| `fast_decay` | The size times exponential error is bounded by a reciprocal-size term. |
| `decay_series` | Summing the dyadic error terms has a finite bound uniform in the number of blocks. |
| `log_drop` | The one-step log partition drop is bounded by inverse temperature times the current weighted observation. |
| `privacy_telescope` | These drops sum to the finite privacy-potential inequality for a count path initialized at zero. |
| `second_moment` | The two-point likelihood-ratio second moment is bounded by the stated exponential gap price at interior means. |
| `rare_event` | Weighted Cauchy–Schwarz transfers an event mass and a likelihood-ratio moment to the event probability bound. |
| `rank_price` | The scale condition converts the squared bound into the displayed power of the number of nearby ranks. |
| `useful_scales` | Geometric growth on omitted scales bounds the total charge by the retained scales. |
| `geometric_charge` | All geometric thresholds below one gap charge at most the stated multiple of that gap. |
| `survival_difference` | The difference of successive survival sums equals its weighted gap numerator. |
| `saturation_floor` | The restricted survival ratio gives the one-step lower-charge comparison when retained gaps are at most $7/8$. |
| `perfect_profile` | Beyond time zero only the designated optimum contributes to the unit-gap survival sum. |
| `retained_ranks` | The displayed rank inequality supports the lower bound from many high-gap zero-count labels. |
| `Z_order` | A nonnegative gap list has a nonincreasing partition function. |
| `partition_charge` | An exponential bound on a single weight implies its one-step partition-drop comparison. |
| `partition_gap` | For nonnegative subprobability weights obeying the stated exponential caps, the weighted gap times $t$ is bounded by eight times the sum of the offset and log-partition difference. |
| `two_step_budget` | A sum of two-step differences telescopes with two terms at each end. |
| `log_budget` | The dyadic log-partition differences cost at most $2\log K$ when a zero gap is present. |
| `empirical_weights` | Uniform relative and additive score errors yield explicit upper bounds on normalized empirical weights. |
| `empirical_cost` | Those bounds give a finite dyadic cost at most $16(\log K+\sum_j u_j)$ with the stated errors. |
| `penalty_bound` | The switched penalty changes by at most $2\rho$ when its scalar argument increases by at most two. |
| `switched_private` | The switched probabilities obey the factor $e^{4\rho}$ under the specified whole-vector score bound. |
| `switched_tail` | A gap of at least $2N/3$ in observed totals forces the displayed exponential selection bound. |
| `variance_price` | The squared-temperature error under the stated mean and gap hypotheses fits the weighted exponential budget. |
| `exp_quadratic` | On $[-1,1]$ the exponential is bounded above by the stated quadratic. |

Section 8 supplies the random-rank change of measure and nonprivate survival lower bound. Section 9 supplies the dependent-vector concentration and integrated rank-deviation estimate. These probabilistic ingredients are used in the eventual optimum formula. The Lean cost inequalities have independent numerical hypotheses, such as the pointwise exponential cap, without assuming that formula.

### Perturbation laws and privacy scale

| Declaration | Checked conclusion |
| --- | --- |
| `two_records` | The explicit two-action tail formulas give strict inequalities at score differences 0 and 2 for each positive inverse scale. |
| `exponential_ratio` | The exponential difference-tail formula has the exact factor under a two-unit increase. |
| `sharp_scale` | The Laplace tail formula obeys every two-unit factor comparison exactly when the privacy parameter is at least twice the inverse scale. |
| `peak_order` | The maximum over perturbed true-gap scores is nonincreasing in time. |
| `perturbation_step` | The empirical winner and the score-deviation premises give the deterministic potential-drop comparison. |
| `perturbation_path` | Those comparisons telescope over dyadic blocks with the stated error budget. |
| `reverse_bounds` | The Laplace reverse hazard is positive and lies between the two exponential caps. |
| `level_cost` | The elementary truncated affine inequality gives the relevant hazard-ratio exponent. |
| `laplace_comparison` | The reverse-hazard weights obey the capped Gibbs cross-ratio comparison. |
| `matched_order` | An ordered nonnegative cost list transfers a cross-ratio comparison to a total weighted-risk bound. |
| `laplace_winner` | Normalized reverse-hazard weights at a fixed maximum level satisfy the Gibbs comparison with the displayed factor. |
| `exponential_comparison` | The scalar integral premises for a positive exponential winner imply the stated factor-two Gibbs upper bound. |

The noise-tail formulas and conditional winner densities are derived in §§10–11. The proof checks that the synthetic two-record comparison corresponds to valid whole-vector neighbors. The continuous expectation of the Laplace comparison factor, online action-transcript privacy, the full regret bound and the Uniform Hypothesis and raw-loss counterexamples are in the manuscript. The finite Python verifier checks examples of exchanged count laws, small transcript linear programs, CDF comparisons, rank bookkeeping and noise integrals. Its arithmetic and numerical checks accompany the proof.
