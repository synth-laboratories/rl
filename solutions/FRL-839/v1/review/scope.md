# Verification scope · FRL-839

The [manuscript](../manuscript.md) has SHA-256 `9d24d9734d5f90989516fe5ee5c896b498a61df710481da2924bbb617dbb7ead`. The [Lean source](../lean/Solution.lean) has 104,362 bytes and SHA-256 `8df427669bc97539dbe11dd67a7392abf44d4fa740be5bf3f0327913d868d3f3`. The frozen question has SHA-256 `1015d619295d7df1d3a178e4bb08bf6d20f39087f0e06602585736a10b17b4ec`. The pinned survey PDF has SHA-256 `d31b20ab6f06828ce7c8d3e2969b24554e54f9fc970c014b46a877634e6f6c3c`. [Tsiamis et al., Open Problem 4](https://arxiv.org/pdf/2209.05423v2#page=25)

Human technical review is pending. Priority remains unestablished.

## Model and results

| Clause | Mathematical coverage |
| --- | --- |
| Single fully observed trajectory and unrestricted unknown pair | The controller sees states and actions, the costs $Q,R\succ0$ are known, and process noise is iid Gaussian with $W\succ0$. Causal policies can randomize and can use unbounded inputs. The true Riccati terminal matrix is used in the loss and is unavailable as data. The known-plant benchmark gives the exact expected weighted action-error representation (7). |
| Exact system dependence and some shrinking neighborhood | Theorem 1 gives the leading equivalent at a fixed stabilizable center, including $A=0$ and nonzero singular $F$. The Frobenius norm of the joint matrix perturbation defines the radius. The explicit choice $r=T^{-1/8}$ meets the primary paper’s quantifier. The constant is universal. Stabilization and observation thresholds depend on the fixed problem. |
| Learn the plant without a supplied nominal model | Theorem 2 builds one horizon-dependent policy without a center, radius, known stabilizer or known $W$. Its expected bound is uniform on each fixed compact stabilizable set. The claimed leading constant at zero centers for this single policy uses the stated power-law radii. The general slowly diverging condition in Theorem 1 has a separate local construction. |
| Isotropic and control-oriented experiments | Theorem 3 treats physical residual isotropy, an obligatory white component with vanishing individual normalized variances, and a late predictable Gaussian component. The constant-factor loss for isotropic residuals concerns the residual Gram after fitting the states. Timing necessity is under the diffuse local alternatives used in the lower bound. General changes in adaptive feedback can also generate information. |
| Every positive shrinking radius | Theorem 4 gives comparison constants $1/40$ and $3$ for the explicit radius-dependent design. Theorem 5 identifies coefficients through passive or sequential Gaussian problems at the transitions. The sequential auxiliary problem allows adaptive queries and is distinct from the matrix surrogate used in the bounds. State partial observation, rank-deficient $W$, amplitude limits and uniform plant-conditioning burn-in are outside the established scope. |

These hypotheses admit concrete nondegenerate examples. With $A=1/2$, $B=0$, $Q=W=1$ and $R=\operatorname{diag}(1,9)$, the scalar state is stable, $g>0$, and two allowed inputs exhibit a strict isotropic penalty. At a zero-transition center the state and input matrices may still vary in the joint ball. The rank-one orientation and an independent hidden direction give nonzero quartic cost even at $A=B=0$. The normalized finite information minimum has an explicit centered finite moment witness with a nonzero target. For actual query accounting the ridge start is strictly positive definite, so the identities allow arbitrary histories, including histories with no full-rank state Gram.

## Independent replay

**PASS for all 131 stated Lean propositions.** The 26 December 2026 replay used `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` on macOS arm64, exited zero in 64.7 seconds and produced empty stderr. The result matches both receipts byte for byte, with SHA-256 `653c00a1bf0a7368dbb9ad58d4256067348a70c4eeb3eeccbebea6a1bb17094c`. The toolchain uses Lean 4.24.0 at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, with manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`. [Verification receipt](verification.json) · [Replay receipt](../audit_replay.json)

Each theorem was checked against its named proposition. The reported closures use only `propext`, `Classical.choice` and `Quot.sound`, with no project-specific axioms or admitted proofs. The companion numerical replay also passed. It exercises finite examples of the Riccati derivatives, adaptive likelihood and prefix fits, covariance design, scalar water filling, the zero transition and Gaussian pulse-loss calculations.

## Certified declarations

Every name below has prefix `AdaptiveControl.`. Energy is squared Frobenius norm. In the Lean statements, positivity of a quadratic form and symmetry of its matrix are separate predicates.

### Costs, perturbations and least squares

| Declarations | Checked conclusions |
| --- | --- |
| `quad_sum`, `quad_comp`, `quad_split` | Quadratic forms distribute over the weight, respect composition and split a sum with both cross terms under symmetry. |
| `cost_balance`, `performance_difference` | The given Riccati and stationarity identities cancel the mixed terms and yield the exact one-step action-deviation cost, also specialized to another gain. |
| `invisible_dynamics`, `invisible_riccati`, `invisible_gain` | The invisible plant perturbation has response $D(u-Kx)$. Given the two Riccati identities and stationarity, the perturbed value difference and gain satisfy exact finite equations at common nominal closed-loop dynamics. |
| `energy_entries`, `energy_nonneg`, `zero_energy`, `energy_gram` | Energy is the sum of entry squares and the trace of either Gram. It is nonnegative and is zero exactly for the zero matrix. |
| `gram_nonneg`, `strict_nonneg`, `strict_id` | Gram quadratic forms are nonnegative, strict positivity implies nonnegativity, and identity is strict. |
| `gram_under`, `gram_sum`, `gram_symmetric` | The Gram of a left product is a congruence, the Gram of a sum includes both cross products, and all Grams are symmetric. |
| `normal_inverse`, `normal_unique`, `schur_excess`, `normal_minimum` | An invertible normal matrix gives a unique fit. Under the normal equations and symmetry the loss splits into the Schur residual and a quadratic remainder, giving the trace minimum with a nonnegative normal matrix. |
| `ridge_identity`, `sample_decomposition`, `sample_energy` | The ridge loss is residual Gram plus penalty. The ordinary fit splits the empirical error at any proposed fit in both matrix and trace form. |
| `next_state`, `noisy_account`, `state_regret` | The dynamics split into nominal feedback and action deviation. The single-step potential identity with explicit noise has a cross term. The finite weighted version cancels it under the stipulated averaged orthogonality. |

The stochastic telescoping of (7), existence and differentiability of the stabilizing Riccati solution, the stable convolution and state Gram concentration are manuscript arguments in §§1–3.

### The finite sequential experiment

| Declarations | Checked conclusions |
| --- | --- |
| `leverage_scalar`, `leverage_positive`, `leverage_row` | The one-column leverage is a real scalar. If $Ap=x$ and $A$ is nonnegative, the update denominator is at least one. With symmetric $A$, the updated row becomes that denominator times $x^\top$. |
| `recursive_normal`, `response_row`, `rescale_step`, `residual_step` | The rank-one updated fit solves the new normal equations. The transposed response row and rescaling identity yield the precise increment of the residual matrix. |
| `query_energy`, `strict_det`, `strict_add`, `strict_scale` | Normalizing the observation by the square root yields the exact query Gram scale. Strict positivity gives invertibility and survives addition of a nonnegative form and positive scaling. |
| `inverse_strict`, `inverse_symmetric`, `inverse_solution` | The specified symmetric positive matrix has a strict inverse. Inversion preserves symmetry and solves the indicated finite linear system. |
| `cross_next`, `reg_next`, `reg_symmetric`, `reg_strict` | Cross products and the ridge normal matrix update by one sample, preserving the stated symmetry and positivity. |
| `fit_normal`, `dvar_positive`, `fit_step` | The defined ridge fit solves the normal equations at each prefix. Its predictive variance factor is positive and its update is the recursive fit above. |
| `residual_information`, `query_residuals`, `minimum_experiment` | The scaled sum of predictable query Grams is the ridge Schur residual. Adding the fitted deviation gives the full loss. Taking the trace gives the attained least experiment cost among fits. |
| `changed_fit`, `rescaled_mean`, `simulate_measurement` | Replacing the response by a linear shift changes its fit by the corresponding linear shift. Rescaling and adding a supplied innovation gives the exact algebraic predictive observation. |
| `query_law_and_cost`, `past_cross`, `predictable_query` | One explicit query sequence obeys both the reconstruction identity for arbitrary parameters and innovation values and the finite Gram account. The prior cross products need only the past and the current query needs only the data through that action. |
| `full_ridge_loss`, `projection_cost` | The finite sum of original residual Grams plus ridge penalty equals the normal-form loss. The trace loss splits into query energy and fitted deviation. |

These are pathwise identities. Gaussian nuisance integration, equality of the simulated and actual laws, clipping and the transition limits require §§9–11.

### Balanced designs and finite moment witnesses

| Declarations | Checked conclusions |
| --- | --- |
| `balance_error`, `balance_remainder`, `optimal_metric`, `metric_value` | Expanding the inverse-weighted square yields the excess over $2cm$, with equality precisely at $cI$. For $c>0$ this value is attained among strictly positive symmetric designs. |
| `sandwich_strict`, `sandwich_symmetric`, `alignment` | The specified metric congruence preserves strict positivity and symmetry, and $FDF=cI$ is equivalent to $D=c(F^2)^{-1}$ for the invertible metric factor. |
| `physical_cost`, `efficient_design`, `pos_trace` | Physical and metric-normalized objectives agree. Their common sharp bound and equality condition identify the optimal physical design under the positivity assumptions. A strict matrix on a nonempty index set has positive trace. |
| `scalar_inverse`, `spherical_cost`, `scalar_balance`, `spherical_value` | Positive scalar multiplication rescales the inverse. The scalar ray has a two-term trace cost. Completing a square gives its attained optimum. |
| `scaled_ray`, `spherical_equality` | A physical scalar design maps to the ray through the cost metric. The trace-product factor is at least the dimension and reaches equality exactly at a positive scalar metric. |
| `floor_mode`, `floor_design` | The scalar minimum of $x+1/x$ with a lower floor is at $\max(1,f)$, and summing gives the exact finite separable optimum. |
| `avg_quad`, `avg_trace`, `avg_rotate`, `avg_scalar` | Finite weighted sums commute with the indicated congruence, trace, right multiplication after transpose, and scalar multiplication. |
| `column_gram`, `rotation_variance` | The specified covariance entry conditions give a scalar row Gram. That moment identity yields the trace factor for the rotated target. |
| `avg_translation`, `centered_risk`, `scaled_energy` | A deterministic translation adds just its Gram or squared norm under centered weights of mass one. Scaling a matrix scales its energy quadratically. |
| `target_moment`, `normalized_risk`, `information_balance` | The explicit finite moment formula includes target scaling and a deterministic offset. In normalized coordinates it gives the trace inverse risk, and adding a residual charge yields the stated inverse-weighted excess less the specified ridge slack. |
| `atoms_centered`, `atoms_covariance`, `covariance_witness` | Signed atoms have zero mean. The mass-size condition gives their covariance, and a genuine finite nonnegative law realizes a Gram covariance. |
| `sharp_moment_cost`, `moment_attainment` | The finite normalized risk and information cost are at least $2m$, with equality at identity information and zero offset. The finite covariance witness attains the value for nonzero target. |

The Gaussian posterior covariance and control-to-variance scaling, leading minimax bound, attaining pulse policies, white-floor covariance estimates and shape limits are in §§3–6. The finite witness provides the exact second moments needed for the algebraic statement.

### Prefix necessity and covariance decision algebra

| Declarations | Checked conclusions |
| --- | --- |
| `tail_cross`, `tail_product`, `energy_sub`, `tail_bound` | Combining prefix and full normal equations identifies the tail cross Gram. Testing it against fit change yields a product identity, a squared-distance expansion and its finite lower bound. |
| `split_factor`, `prefix_penalty`, `prefix_residual` | The scalar split coefficient and the stated state Gram bounds give a penalty for changing the fit. The exact tail-cost decomposition follows under the joint normal equations. |
| `reciprocal_chain`, `squeeze_deficit`, `prefix_efficiency` | A reciprocal chain reaches every positive fraction from one. An eventual deficit squeeze with multiplier greater than one implies convergence. The chain propagates it given the stated hypotheses. |
| `image_quad`, `image_nonnegative`, `image_symmetric` | Covariance transport is a quadratic congruence and preserves the indicated nonnegativity and symmetry. |
| `observation_strict`, `observation_symmetric` | Adding the identity to the transported covariance gives strict positivity under the stated premise and preserves symmetry. |
| `bias_noise`, `bayes_decomposition`, `linear_fit_value`, `linear_fit_unique`, `posterior_nonneg` | Separates linear-fit bias from identity-noise risk and completes the square at the finite covariance fit, including singular prior covariance. The specified optimal fit is unique and the remaining posterior matrix is nonnegative. |
| `score_remainder`, `score_risk` | The fixed error-score cross Gram and positive score Gram give the matrix prediction remainder, trace lower bound and equality condition. |
| `inv_variation`, `inv_order` | Completes the inverse quadratic variational identity and gives the trace inequality under the stated positive-matrix order. |
| `weak_scale`, `scaled_information`, `target_scale`, `design_lower` | Nonnegative scaling, relative prior-precision comparison and quadratic target scaling yield a finite information lower bound under the stipulated score, target and cost conditions. |
| `sign_means`, `sign_pair`, `sign_overlap` | The opposite invisible plants have an exact mean separation. A squared-error pair identity and the overlap of finite probability weights lower-bound their two-point risk. |
| `shared_radius`, `bilinear_fraction`, `unit_to_ball`, `hidden_scale`, `hidden_quarter` | Splitting one nonnegative radius budget gives the quarter product, attained at equal shares. Homogeneity turns an attained unit-sphere bound into the shared-ball maximum, including the displayed hidden matrix product. |

The posterior martingale and Gaussian tail arguments establish the premises of the prefix implications in §6. Likelihood differentiation and integration, van Trees, minimax interchange, local Gaussian limits, stabilizer search and the universal all-radius comparison use the manuscript proofs. [Prior art and remaining scope](literature.md)
