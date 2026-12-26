# Verification scope

The manuscript addresses all three topics in the catalogue under explicit models. The minimax theorem measures average pre-batch stationarity for an unrestricted sample-only optimizer. The sequence-weight comparison is fixed-policy estimation. The last-iterate theorem is for a particular finite-tree family of KL-free group updates. Human review is pending.

## Models and quantifiers

- **Minimax stationarity.** Known positive-support autoregressive policies have \(L\)-Lipschitz token log gradients, bounded length and normalized rewards. The verifier is unknown and observations provide rewards on sampled responses. Conditional prompt independence from the ages and past supports the age filter. The moment bound is conditional on the past before each batch, which includes the declared policy. The four prompt and group regimes give effective sizes \(B,BG,\min(B,G),G\) respectively. The upper bound extends across horizons. The lower bound uses growing dimension, deterministic binary verifiers, binary policies and \(T\ge C\log^3(2+NBG)\). It matches the upper powers up to logarithms in the rollout budget. The staleness lower bound uses an initial prefix drawn from the first snapshot, and the averaging clock charges each pre-batch decision. Fixed-\(K\) fresh batches with an epoch-old snapshot fit a bounded-delay model on the finer clock. The full criterion over all inner iterates on a single reused batch remains open in the generality of the question.
- **Sequence weighting.** The corrected finite-sample covariance and trace variance formulas apply to iid responses and a fixed reward-independent feature. The unbiased special case needs the uncapped full trajectory ratio and the \(G-1\) denominator. Length normalization in geometric weighting acts on the score as well as the ratio. Fixed-policy examples distinguish geometric weighting, a multiplicative score cap and the derivative of the signed clipped minimum. The arbitrary-estimator lower bound compares two rewards at one fixed off-policy shift and charges its stale samples.
- **Fixed points and convergence.** The stale update test gives zero expected one-step drift at a given pair of target and behavior policies. For refreshed independent logits, stationary distributions on the closed simplexes have a single reward on the supported leaves at each positive-mass prompt. The convergence theorem starts at finite logits, assumes fixed \(B,G,K\), independent sampling within groups and iid prompts, fixed positive clip widths, no KL penalty and deterministic positive steps with divergent sum and square-summable squares. Steps are chosen before sampling the current epoch. It allows buffer reuse or fresh groups under the epoch-start snapshot and covers common denominators within prompts or binary rewards with arbitrary lengths. The reciprocal cumulative-step rate concerns an almost-sure last-iterate value gap. Shared parameters and a constant step admit the explicit two-pass reversal. The theorem leaves general many-valued response-length normalization and persistent staleness open.

## Lean certificate and handwritten proofs

The pinned replay checks 70 declarations in namespace `Relative`. Its source SHA-256 is `20fe4f30fce0b9f9cde6b1e3f13b5d777b5636d2c55e3740f90726deb60e371b`. The kernel exited successfully and the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. A separate replay produced the same receipt bytes. [Lean source](../lean/Solution.lean) · [Replay receipt](verification.json)

### Estimators and the upper-bound recursion

The covariance identities are scalar finite-sum statements and can be applied coordinatewise. The tracking certificate acts on squared-error, squared-velocity and objective sequences. `Estimates` requires an initial zero error and velocity, nonnegative errors and velocities, a recursive error bound, per-step ascent and a unit total objective range. Constant objectives and zero sequences satisfy these premises. The inequalities make quantitative statements for arbitrary sequences satisfying them. The manuscript derives the premises for the actual importance-weighted pair estimator, projected tracking and age filter.

| Declaration | Machine-checked statement |
| --- | --- |
| `pair_mean` | The paired difference averaged over two finite draws is a covariance. |
| `paired_correction` | Positive behavior mass and target score centering give the target reward-score expectation after reweighting. |
| `likelihood_mgf` | A pointwise Taylor-type comparison with a normalized target sum bounds the exponential moment. |
| `zero_bias` | Equality for every reward in \([0,1]\) is equivalent to matching centered features on positive mass. |
| `sharp_bias` | Half the sum of absolute values bounds the signed linear functional with zero total mass, attained by a binary reward. |
| `harmonic_bounds` | The harmonic sum and its square and cube are bounded by linear functions of the index. |
| `refresh_budget` | Total scheduled refresh is bounded by the constant refresh budget plus the harmonic sum. |
| `potential_coefficient` | The square of the retained weight is absorbed by the preceding tracking potential coefficient. |
| `tracking_step` | A single error recursion yields the signed potential increment bound. |
| `total_tracking` | Telescoping controls total tracking error by the velocity and refresh budgets. |
| `stationarity_budget` | The ascent and tracking premises bound the sum of squared gradients when the velocity term can be absorbed. |
| `schedule` | The explicit step and refresh width satisfy the positivity, balance and budget conditions. |
| `tracked_rate` | The explicit schedule yields the sum bound \(16A(1+n/q^2)\) given \(q^3=ns\) and the tracking premises. |
| `waiting_budget` | Given the block length and cost inequalities, the mean cost has the claimed average-rate conversion. |

The proof uses bounded log-score moments, local likelihood moments and a conditional martingale calculation to instantiate the finite inequalities. The age process, rollout law and conditional prompt admissions are supplied by those analytical steps.

### Information and the lower-bound construction

The information premises give event bounds under the joint and independent laws and a cumulative information upper bound. The replay checks their finite numerical consequence. For instance, the interface permits identical joint and independent laws with zero information when the allowed risk is large. The pathwise first-hit interface requires agreement until a future hit and restricts positive interpolation weights to adjacent centers. The handwritten proof constructs the transcript coupling and proves its probability bounds.

| Declaration | Machine-checked statement |
| --- | --- |
| `entropy_penalty` | A variational scalar bound for the nonnegative masses in a relative-entropy term. |
| `rare_event` | Binary relative entropy lower-bounds event probability times the log scale minus one. |
| `information_obstruction` | The numeric event, information and cube-size premises force a positive risk lower bound. |
| `snapshot_prefix` | A nonnegative loss with a charged prefix yields the truncated-delay loss bound. |
| `bernoulli_information` | Bernoulli score information equals \(v^2/[p(1-p)]\) and has a uniform bound on the assumed probability interval. |
| `adjacent_cost` | Two complementary interpolation weights have summed squares at most one. |
| `jitter_cost` | Scalar perturbation bounds imply a quadratic bound in the average slope. |
| `transfer_loss` | The stated approximation and exceptional-event budgets transfer a positive loss lower bound. |
| `odd_gap` | An odd integer differs from an even integer by at least one in absolute value. |
| `transverse_bound` | The odd rounded sign sum and small cosine sum imply a nonzero transverse sine energy. |
| `falling_gate` | A small perturbed time derivative with the stated endpoint dichotomy forces the high gate and an interior coefficient. |
| `next_charge` | A hit with positive future weight charges the current or a future center at weight at least one-half. |
| `first_hit` | A later charge and agreement before a future hit imply a current charge in the original path or a future charge in the simulated path. |
| `cell_count` | The shifted-grid product bound follows from \(dx\le1\) for \(x\ge0\). |
| `small_box` | The explicit volume and union-bound factor is at most \(2^m 3^{-d}\) under the stated budget. |

The periodic derivative estimates, policy and deterministic verifier realization, uniform gradient approximation, adaptive likelihood chain, tensorized entropy bound and final minimax packing are in the manuscript. They supply the application of the finite certificate, including the distinction between one latent table per prompt occurrence and one fresh table per response.

### Sequence weights and finite-group variance

`PairLaw` contains finite nonnegative weights of mass one and two centered scalar features. Two equiprobable observations with opposite nonzero values meet these assumptions and give nonzero covariance. The finite recursion tracks the centered numerator with the group size as its coefficient. The proof converts its scalar second moment into trace variance and works out the asymptotics under the product family.

| Declaration | Machine-checked statement |
| --- | --- |
| `numerator_update` | Appending one observed pair updates the centered numerator by the stated innovation. |
| `innovation_square` | The average square after one observation is the old square plus its conditional spread. |
| `spread_step` | The expected one-observation spread change equals twice the crossed-moment term. |
| `accumulated_risk` | The recursion yields the exact mean square after a finite number of observations. |
| `finite_group_variance` | For \(G\ge2\) the normalized scalar mean square equals the two-term finite-group variance expression. |
| `squared_ratio_tilt` | Each binary word's squared-ratio mass is \((3/2)^T\) times its tilted product probability. |
| `offpolicy_barrier` | Common data on an event of probability at least one-half force one of two risks to exceed a fixed fraction of squared target separation. |
| `wrong_direction` | The geometric feature has the stated strictly positive derivative at the behavior mean. |

The sign of the geometric covariance uses binomial concentration and the central limit theorem. The off-policy experiment uses the probability of missing a reward event to supply the common-data inequality. The limit calculations are in the manuscript.

### Whitening, tree dynamics and step schedules

The finite order tests apply to real standardized residuals, with the zero-denominator convention at constant groups. The row and clock lemmas use finite sums, positivity and explicitly supplied increments. Their applications require the recurrence for actual logits, the compact flow limit, reward concentration and the relative-frequency argument for unequal lengths.

| Declaration | Machine-checked statement |
| --- | --- |
| `spread_comparison` | Cross-multiplication of square-root spread terms preserves the stated weak order, including signed residuals. |
| `standard_order` | A standardized residual is nondecreasing with its numerator. |
| `standard_gap` | A positive stabilizer gives strict order for strictly ordered residuals. |
| `support_order` | A positive-mass constant-other-reward component forces strict ordering in the average. |
| `supported_motion` | Equal supported logit velocities with zero sum yield zero supported motion. |
| `common_utility` | If all length-scaled utilities agree and the unscaled weighted mean is zero, each utility vanishes. |
| `row_split` | A sum of logit motions on one action subset equals the cross-subset difference. |
| `highest_drift` | Strict separation across a positive-mass partition gives positive aggregate drift on its higher side. |
| `path_progress` | A positive cost rise along a path with edge mass bounded below forces a large weighted rise on one edge. |
| `row_balance` | A zero-sum row with common mean on supported coordinates and nonpositive remaining entries has nonnegative supported mean. |
| `missing_edge` | A sufficiently negative unsupported coordinate bounds the sum after subtraction of the nonnegative comparison coordinates. |
| `failure_clock` | The supplied exponential decay envelope and weighted time increments bound failure mass times cumulative step. |
| `failure_lower` | An upper bound on reciprocal-mass increments gives the converse mass bound after summing. |
| `response_spread` | Binary reward spread equals the reward gap times \(\sqrt{p(1-p)}\). |
| `conditional_whitening` | A conditional binary frequency gives the stated score-weighted whitening coefficient. |
| `exact_frequency` | At zero stabilizer the binary whitening coefficient reduces to the square-root frequency spread. |
| `whitening_compression` | Standardizing positive binary gaps compresses their relative magnitudes. |
| `shared_flat` | Equal prompt mass with zero stabilizer gives zero whitened drift despite a strict value gap. |
| `shared_wrong` | The specified prompt mixture has positive value slope and negative whitened slope for positive frequency spread. |
| `sample_step` | The proposed group-dependent steps satisfy finite harmonic, mixed-group and squared-step bounds. |

The step counterexample further needs almost-sure convergence of a martingale. The tree result further needs recurrence of conditional exposure and selection relative to the limiting supported reward. The two failure-clock bounds apply after the handwritten proof establishes their hypotheses.

### Two-pass clipping reversal

These targets use explicit numbers for the shared-logit binary example. The finite exit probability is for the mixed-group chain with the stated jump functions and prompt masses.

| Declaration | Machine-checked statement |
| --- | --- |
| `ratio_update` | Probability ratios and their weighted derivatives have closed forms after a logit shift. |
| `exponential_bracket` | Exact rational bounds for the two shift exponentials. |
| `gain_part` | The positive-prompt scale and active clipped fraction obey uniform bounds. |
| `gain_clipped` | The positive-prompt second-pass active fraction is at most \(1/50\) in the two outer probability regions. |
| `drop_unclipped` | The negative-prompt active fraction stays one and its derivative scale is bounded. |
| `two_pass_reversal` | The value difference and one-pass drift are positive, the two-pass uncapped drift is positive, and the two-pass clipped drift is negative in the outer regions. |
| `jump_interval` | The two clipped jumps have explicit bounded intervals and their weighted mean is the clipped drift. |
| `small_exp` | A quadratic-error upper bound for the exponential of a small bounded jump. |
| `discount_drift` | In each outer region the expected exponential jump multiplier is strictly below one. |
| `chance_range` | The sigmoid lies strictly between zero and one and maps the stated logit cutoffs into the outer regions. |
| `crossing_bound` | The bounded-horizon probability recursion for crossing the left threshold is bounded by an exponential. |
| `losses_bound` | A run of negative-prompt jumps lowers the logit by at least a fixed amount per jump. |
| `escape_window` | From the stated compact-region cutoff, forty negative-prompt jumps give a strict bound on crossing back within any finite horizon. |

The manuscript connects the finite recursions to the actual sampled groups, proves infinitely many mixed groups, and uses stopped-process and martingale arguments to derive the three almost-sure limits. The Python verifier checks finite numerical and symbolic instances of the covariance, tracking, geometric construction, whitening and drift calculations. The asymptotic theorems also use the corresponding handwritten arguments.
