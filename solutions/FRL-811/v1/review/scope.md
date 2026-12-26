# Verification scope

FRL-811 asks whether quadratic updates can retain all earlier margins with small online memory and what limiting predictor continual early stopping selects. The manuscript studies exact positive definite projections and continuous gradient flow stopped at a loss threshold. It gives a condition-number boundary under a joint margin, sharp retained bit bounds under a precision model, a fixed-dimensional memory obstruction without a margin promise, and a path description with quantitative error and forgetting comparisons. Human review is pending.

## Model and quantifiers

- **Metric choice.** Every nonempty finite task contains signed rows and unit right-hand sides. The update is the exact projection of the incoming predictor in a positive definite quadratic metric. The current task is visible before the metric is chosen except in the prerevelation comparison. The prerequisite for the sharp condition-number theorem is a unit separator with joint normalized margin $\gamma$ and row norms at most one. The prerevelation lower bound lets an adversary choose a row after seeing the metric.
- **Retained state.** Memory includes the retained predictor. The learner may rescan the current task as a read-only batch. The matching bit statement fixes $D$, uses inputs on a $b$-fractional-bit grid with $b\ge\log_2(1/\gamma)+C_D$, and supplies a dyadic lower estimate of the positive margin within a factor of two. The randomized lower bound permits success probability $2/3$ on every valid stream. The real-coordinate lower bound instead assumes a piecewise analytic state map on the parameter family, with locally fixed discrete control, measurable decoding and independent randomness. These hypotheses allow arbitrary finite encoders in the bit model and distinguish real arithmetic from arbitrary encodings into infinite-precision reals.
- **Stopped flow.** Tasks are finite and jointly strictly separable. The learner uses continuous gradient flow on the sum of exponential or logistic losses and skips any task already below the threshold. With $R=\log(1/\varepsilon)$ the quantitative comparison is in coordinates divided by $R$. A common positive separator and an upper bound on task size give the task-count-uniform estimate. Fixed-stream estimates can depend on the data, and the faster estimate requires the specified relative-interior condition on the selected velocities. The all-starts projection tests with Gram matrices require linearly independent rows. The pointwise normal-cone criterion holds for dependent rows as well.
- **Comparators and recurrence.** The weak-regularization limit takes each task's metric fixed as the penalty tends to zero. The two-sided forgetting examples concern squared hinge deficit and allow unbounded probe feature norms. Both limits in the recurring-task result use a fixed finite jointly separable family, each task visited infinitely often. The geometric block rate for the ideal path additionally requires a bound on revisit gaps. The paper does not classify fixed update budgets or stochastic training.

## Lean certificate

The pinned replay records 85 declarations in `Retention`, Lean commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and source SHA-256 `76592eb76f624f687b823510a27c41aabd21ab4cf35604981d5de9fc4843c5f5`. It exited zero with dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`. The tables below describe the actual propositions and their premises. [Lean source](../lean/Solution.lean) · [Replay receipt](verification.json)

### Metric implementation and conditioning

`MetricForm` requires a symmetric bilinear form that is strictly positive on nonzero vectors. `Fits` requires every margin to be at least one. `Selected` requires feasibility and strict minimization among all distinct feasible competitors in some such metric. Thus selection is stronger than a formal equality on the displacement.

| Declaration | Machine-checked claim and premises |
| --- | --- |
| `linear_metric` | From a strictly positive displacement-normal pairing, constructs the positive definite form (2) mapping that displacement to the chosen normal in dual pairing. |
| `supported_update` | A feasible point with a formerly violated tight current row is a strict metric minimizer. |
| `return_segment` | If each tight row at a feasible candidate was feasible at the center, an initial segment back toward the center stays feasible. |
| `selection_iff` | For a nonzero change, metric selection is equivalent to feasibility and the formerly violated tight-row test. |
| `full_information` | With past feasibility and a direction nonnegative on old rows and positive on current rows, a nonnegative step is feasible for history and selected for the current task. |
| `separator_angle` | Two unit vectors having the stated positive alignment to a common unit separator have mutual cosine at least $2\gamma^2-1$. |
| `normalized_turn` | With the same normalized alignment and the perpendicular decomposition, the old component's norm relative to the new component's is at most $1-2\gamma^2$. |
| `distance_to_line` | A unit displacement with a cosine upper bound has the corresponding distance lower bound to the line of a unit normal. |
| `spectrum_bounds` | The reflected quadratic expression lies between the scalar $(1-r)$ and $(1+r)$ multiples of the squared norm. |
| `metric_of_reflection` | For unit input and target reflection directions and $0\le r<1$, the reflected form is positive definite and has the specified action on the input direction. |
| `obstruction` | A sign choice makes the proposed second-row score at most $-c<0$. |
| `precommit_failure` | A sign choice defeats every positive displacement length for the stated positive first diagonal term. |
| `condition_bound` | The normalized turning inequality is equivalent to the sharp algebraic bound on $k$ for $k\ge1$ and $\gamma>0$. |
| `two_row_witness` | Constructs the unit separator coordinates giving margin $\gamma$ on both rows given the two-row geometry. |

The Euclidean minimum-increment program, its conic decomposition and the full condition-number minimax argument are in the manuscript. It connects the sign lemmas to an adversary and the spectral bounds to a concrete matrix chosen before or after the task. The formal projection relation can be instantiated by a singleton with a violated center, so its nonzero-change branch is substantive.

### Memory, rational geometry and the update state

The query lemmas use the rescaled two-row gadget with a Boolean parameter at each center and a query independent of all those parameters. The witness for each query establishes that the premise of decoder success is realized for every input and index. In the randomized coding argument, $p$ is a finite probability distribution. A real-valued claimed credit for success is bounded above by one and can be positive only when the geometric reply is correct. The proof therefore also covers a usual zero-one correctness indicator.

| Declaration | Machine-checked claim and premises |
| --- | --- |
| `score_formula` | Expands the quadratic chart score at an explicit separator. |
| `separator_witness` | A unit free-coordinate direction gives a witness satisfying the queried center and its two old rows. |
| `separated_witness` | The same witness fits another center's rows whenever their separation is at least eight in the rescaled units. |
| `read_bit` | Feasibility at the queried center forces a positive homogenizing coordinate and recovers the encoded sign by a strict linear comparison. |
| `all_queries` | Pairwise-separated centers give a feasible witness for every Boolean word and query. |
| `code_lower` | Any finite deterministic message and geometric decoder correct on those feasible queries needs at least $2^n$ messages. |
| `whole_law` | The independent Boolean prediction law with match probability $2/3$ sums to one. |
| `billed_mass` | With a finite encoder and predicted-word decoder, the sum of the assigned probabilities is at most the number of possible messages. |
| `bit_budget` | Expected log score meets the stated constant when the weighted success is at least $2/3$ and weights sum to one. |
| `tangent_exponential` | A finite Jensen inequality for the exponential under nonnegative normalized weights. |
| `random_access` | Pointwise randomized success $2/3$ over finite seed and message types forces exponentially many messages. |
| `exponential_base` | The message lower-bound base is strictly greater than one, with cube $32/27$. |
| `classification_memory` | Feasible geometric replies with randomized credit as above imply the exponential message lower bound. |
| `spaced_line` | Explicit arbitrarily long one-dimensional arrays of centers satisfy the spacing premise. |
| `support_test` | A nearby grid site and the two squared-distance bounds imply a support error of at most $(r+1)\delta^2/4$. |
| `sketch_promise` | A known separating margin, a small support error and small coefficient-rounding error preserve a positive chart margin. |
| `neighboring_rounds` | Evaluating the distance quadratic one site to either side changes the rounded value by the stated upper amount. |
| `second_difference` | Evaluating neighbors using the middle-site quadratic bounds the positive second difference. |
| `line_storage` | Endpoint first differences and the bound on each positive second difference bound the total absolute second-difference cost with overhead. |
| `line_recover` | The initial value, initial first difference and subsequent second differences determine the recovered positions. |
| `old_margin_after_round` | Given the margin and interpolation bounds, any previously feasible row becomes strictly feasible after the large-update rounding rule. |
| `segment_floor` | Repair of the deeply violated row gives a lower bound on the interpolation fraction. |
| `preserve_ray` | Small positive-deficit rescaling strictly increases a feasible margin and admits the exact reciprocal representation. |

The dimension-$D$ packing in a bounded cube, dyadic grid precision, unit norm scaling, conversion to the sharp margin exponent, separate $b$ lower bound and aggregation of random tapes into finite tables are handwritten. The exact-real argument uses the rank and local-coordinate proof in the manuscript. The positive algorithm's chart geometry, streaming finite-alphabet search, full bit accounting, two-ray algorithm in $D=2$, and large-update norm and rational-size controls are also handwritten. No Lean statement represents all real encoders or asserts a word limit without a precision model.

### Loss transform and task-count-uniform comparison

`Soft` encodes either a stopped point with the slackened margin floor or a moving softmax mixture with its log relation, entropy budget, and common reference condition. `Hard` encodes rest at feasibility or a normalized nonnegative mixture attaining the minimum score. `Traverse` requires two continuous curves with these pointwise derivative predicates on an interval and common separator and reference inequalities. The manuscript cuts actual trajectories at the finitely many switches and stops to supply these interval hypotheses. The formal `moving_interval` is an explicit positive-length traversal from zero and gives a nonstationary instance of these premises. Even a single logistic row has a nonzero displacement difference at finite $R$ because it stops at $1-\delta_R$, while its hard path stops at one.

| Declaration | Machine-checked claim and premises |
| --- | --- |
| `logistic_transform` | The product expansion gives the sum over nonempty subsets from the transformed logistic objective. |
| `positive_level` | The transformed stop offset before dividing by $R$ lies between zero and the positive tolerance. |
| `capacity` | A cardinality-based exponential charge over the nonempty subsets is at most one for a valid task-size bound. |
| `coding_entropy` | Positive normalized weights with total exponential charge at most one have entropy at most expected charge. |
| `subset_entropy` | Entropy of a positive normalized subset distribution is bounded by expected cardinality times $1+\log n$. |
| `inner_limit` | Passing to two vector limits commutes with inner product. |
| `product_derivative` | Inner-product derivative rule for two differentiable curves. |
| `norm_derivative` | Squared-norm derivative from the curve derivative. |
| `mean_lower` | The normalized nonnegative average of rows inherits any common score lower bound. |
| `entropy_drift` | Softmax log identity and entropy/cardinality hypotheses bound the relevant objective term by separator progress. |
| `soft_radial` | For a softmax mixture, the stated exponential mass bound at the reference implies nonpositive radial drift. |
| `soft_maximum` | The softmax log identity and positive normalized weights bound every hard row score below by the negative smooth objective. |
| `common_ball` | Both velocities point weakly inward relative to the common reference under the stopped predicates. |
| `stopped_comparison` | Bounding three moving/resting combinations gives the pointwise distance-drift inequality in terms of separator progress. |
| `interval_decay` | A continuous scalar curve whose derivative is nonpositive on the open interval does not increase between its endpoints. |
| `potential_derivative` | Differentiates the squared distance with its two separator-progress charges. |
| `potential_continuous` | Continuous endpoint curves give a continuous charged potential. |
| `radius_control` | Nonpositive radial derivatives imply endpoint containment in the initial common-reference ball. |
| `segment_estimate` | On one differentiable traversal interval, each radius and the charged potential are nonincreasing. |
| `stream_invariant` | Finite concatenation from $(0,0)$ preserves both radius bounds and the nonpositive potential. |
| `stream_bound` | The invariant implies $\gamma\|x-y\|\le\sqrt{8(\alpha+1)/R}$ for a unit separator and common reference norm at most $2/\gamma$. |
| `moving_interval` | A single-row positive-length example satisfies the traversal relation for every $R>0$. |

The paper derives the time-change from the original gradient flow, all moving and resting model predicates, and the fixed cutoff so they can be applied with $\alpha=1+\log n$. The finite kernel checks propagate the uniform bound through arbitrary finite concatenations. The moving-data lower bound matching its order, the variant using mean losses, and the fixed-data proof by translated exposed faces are handwritten.

### Active faces, projection comparisons and recurrence

| Declaration | Machine-checked claim and premises |
| --- | --- |
| `minimum_face` | The minimum-norm slope inequalities imply a squared norm comparison against any convex mixture. |
| `new_face_drop` | If the old velocity is still in the new hull and a new row violates its slope test, the new minimum has strictly smaller norm. |
| `face_motion` | A tied row with valid slope stays above the moving envelope, with an equality criterion. |
| `incoming_row` | A row that catches a strictly lower envelope from above has a strictly smaller slope. |
| `hard_contraction` | Two pointwise hard velocities satisfy the nonpositive paired-distance derivative inequality. |
| `affine_motion` | A nonnegative solution to the Gram system with positive coefficient sum yields a normalized minimum-norm mixture and equal active slopes. |
| `inverse_sign` | With nonpositive cross inner products and strictly positive row scores of the combination, its coefficients are nonnegative. |
| `line_score` | A row score is affine along a planar constant-velocity leg. |
| `endpoint_test` | Linear score comparison at the endpoints persists inside, with equality inside forcing equal slopes. |
| `leg_interior` | A declared planar leg using a row or subset sum lies on the lower envelope and below stopping throughout its interior, with the tied-slope test. |
| `nearest_boundary` | A feasible normal step onto a halfspace boundary satisfies the squared-distance projection inequality. |
| `figure_projection` | Exact unit margins, a strict slack constraint, and both projection inequalities for the Figure 6 reconstruction. |
| `figure_exp` | The two exact exponential legs and final margin and slack for that reconstruction. |
| `figure_log` | The three exact logistic legs, including the subset-sum leg, and final margin and slack. |
| `figure_forgetting` | The three old margins and their strict order under squared hinge deficit. |
| `probe_task` | The two signed-list interpretations give the same two legs in the probe task, with the Euclidean comparator certified separately. |
| `probe_reversal` | Exact old margins, skipped probes and squared hinge gaps of both signs for every $M>0$. |
| `finite_deficit` | A bounded nonnegative-deficit perturbation gives the quadratic error bound on its square. |
| `exact_curve` | The exponential two-row scalar ODE and initial condition imply $Y+e^Y=1+X$. |
| `logarithmic_displacement` | The same identity bounds $Y$ between $\log(X/2)$ and $\log(1+X)$. |
| `logistic_coefficients` | Bounds the two-row logistic slope multiplied by $e^Y$ above and below. |
| `logistic_curve` | The scalar logistic ODE gives two affine bounds on $e^Y$ along its trajectory. |
| `distance_drop` | On an interval obeying the hard-path derivative and margin premises, the charged squared distance does not increase. |
| `cumulative_length` | A separator-progress bound on increments and bounded final position control the accumulated endpoint travel. |
| `cyclic_rate` | The block aggregate progress inequality and the deficit-to-distance bound yield the stated contraction algebra. |
| `limit_comparison` | A uniform distance bound persists when both endpoint sequences converge. |

The manuscript proves the global finite path algorithm, the logistic active-set interpretation, the independent-row necessity directions and the rational dependent-row branch search. Inverse sign for weak inequalities under positive definiteness, the endpoint normal-cone criterion, the fixed-metric weak-penalty convergence rate and the strict joint separability of the probe streams are developed in prose. The recurrence proof constructs summable endpoint travel, uses actual infinite visits and closedness, and identifies the limit interchange. The Python verifier checks finite fixtures and numerical trajectories. The general existence, asymptotic and memory claims depend on the indicated mathematical arguments.
