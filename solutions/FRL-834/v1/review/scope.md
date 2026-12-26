# Formal-to-informal correspondence and scope audit · FRL-834

This audit compares the [manuscript](../manuscript.md), SHA-256 `1eb4f900d7ba25439605a520ac183cd54ca3abe54a5e44b8f68ad8e1eabdef40`, and [Lean source](../lean/Solution.lean), 89,839 bytes, SHA-256 `dddb217816a65987a24ed898a05b8654214e1dac848d326042231eb2f8b24650`, against the frozen question, SHA-256 `55c77326f618cd61ecabaa7b50380ad75beed821d7e68ee3af46dd7780ce546f`. The pinned four-page PMLR PDF has SHA-256 `bde9d5340ce7157eb45e569430033c3a204074099040f2dec2735bd9c8b26155`. [Ge et al., §2.2 and Eqs. (2)–(3)](https://proceedings.mlr.press/v99/ge19b/ge19b.pdf#page=3)

*Human technical review is pending. Priority remains unestablished.*

## Independent replay

**PASS for all 60 stated Lean propositions.** The independent 26 December 2026 replay ran `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` under the common lock on macOS arm64 and exited zero with empty stderr in 30.8 seconds. The resulting JSON matched both receipts byte for byte, with SHA-256 `6e23c3fc500754f2ee3128b14baaa36483b9544ed3397ee6e6cefdb3bc94708a`. [Verification receipt](verification.json) · [Replay receipt](../audit_replay.json)

- Lean 4.24.0 at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, with Mathlib manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`.
- Each checked theorem has an explicit example with its named `_stmt` type. The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The reported source checks found no admitted proof or project-specific axiom.
- The original Python verifier also exited zero on macOS in an isolated copy, using `python3 -B` and one numerical thread. It exercises 98,304 streaming paths, 42 Chebyshev/deformed partial-fraction checks, 11,900 momentum impulse rows, 600 block determinant cases, and 45 rational-filter gains, among other finite tests. The uniform stochastic limits and variational proof are in the manuscript.

## Frozen question and result scope

| Clause | Mathematical coverage | Lean coverage |
| --- | --- | --- |
| Predetermined scalar linear-span queries | The upper bounds use one horizon-independent scalar array and count every call. The principal quadratic lower bounds also allow precommitted full matrices, offsets and independent seeds with almost surely finite entries. The proof starts with the actual queried points $w_t$. | Finite recursion `play`, response and loss identities, and an unconditional finite no-floor obstruction for arbitrary deterministic scalar arrays. The finite mixture version has explicit seed weights and exact noise moments. |
| Nonsmooth time penalty | Known queried-averaging rates hold in unconstrained space with bounded trajectory second moments, and a composite class supplies those moments. Centered variance and radius alone give no finite uniform benchmark. The argument does not address constrained projections or exact nonsmooth minimax constants. | Strongly convex cancellation, integer bound and the final composite moment substitution. The online-to-batch argument, stochastic conditioning and the noiseless sign construction are mathematical proofs in §9. |
| Streaming least squares with Eq. (3) | With a **common** fourth-moment envelope, Theorems 1–2 give the positive-floor square-root penalty and the no-floor $t^{-2/3}$ rate. The floor uses $\kappa=\min(L,R^2/d)/\mu$, fixed dimension. A single law forces the stated positive-floor lower and the no-floor unbounded ratio. The no-floor polynomial lower concerns a supremum of cumulative costs and can use a different law for each horizon. | Rational damping and the explicit finite grid for scalar actual queries, the mode response and algebra for the two-state bound, and epoch impulse identities. Gaussian information bounds, wider seeds and matrices, fixed-law quantile and prefix arguments and covariance limits are in §§2–7. |
| Gradient norm with Eq. (2) | Quadratic squared-gradient models have the $t^{-4/5}$ uniform order without a floor and the square-root penalty with a floor in fixed dimension. The leading upper has a factor $d$ under general conditional trace control. The first-moment lower uses deterministic affine arrays and Gaussian tests. General smooth nonlinear objectives remain outside these claims. | The finite grid includes $p=2$; the energy and restart estimates also cover this case. The Gaussian norm comparison and statistical normalizations are manuscript arguments. |
| Sharp positive-floor constant | Theorem 3 equates the stated asymptotic infima with a weighted planar extremal value for scalar arrays, and for full matrices when all tuples are admissible. A fixed covariance envelope is required in Model 2. Rational class data admit converging bracketing certificates. | Finite determinant factorization, coefficient energy identity, feedback fraction and cutoff calculations, and an abstract maximization implication. The quadrature domain, Jensen integrals, profile continuity, stable rational approximation, stochastic realization and certificate convergence use §§10–15. |

## Certified declarations

All 60 names have prefix `Queries.`. Section references are to the [manuscript](../manuscript.md). The rational grid implements §5’s argument with different poles.

| Declaration | Checked statement and correspondence |
| --- | --- |
| `row_payment` | Each new squared row energy, after damping, is bounded by a decrease of squared weights times $y^2$ for $y>0$. §4.1. |
| `prefix_credit` | The finite squared action sum plus the unused endpoint term is bounded by the squared weighted input. §4.1. |
| `damped_action` | Drops that nonnegative endpoint term to bound the weighted causal action by $y^2$ times the weighted input. §4.1. |
| `mixed_sum` | Finite Hölder comparison for nonnegative functions, positive sum bounds and exponent in $[0,1]$. §4.1. |
| `interpolate` | The Frobenius norm at the entrywise interpolated positive diagonal weight is at most the geometric interpolation of the two supplied positive bounds. §4.1. |
| `damped_seed` | The damped Frobenius norm of a strictly triangular table is bounded by the square root of its row energy. §4.1. |
| `damped_left` | Left multiplication by the causal action costs at most $y$ in the damped Frobenius norm. §4.1. |
| `gain_step` | A response of the form $B=C+qTB$ costs at most $\|C\|/(1-qy)$ for $q\ge0$, $y>0$, $qy<1$. §§4.1–4.2. |
| `remove_pole` | The blend weighted by $q$ splits into the pole-deleted blend and the original blend times the removed pole. §4.2. |
| `zero_mass` | Residues on a finite distinct set of at least two poles sum to zero. §4.2. |
| `partial_fractions` | The finite residue sum is the scalar product transfer away from the poles, for a nonempty set. §4.2. |
| `response_eq` | The recursively defined causal response satisfies $R_q=T+qTR_q$. §§3–4.2. |
| `test_recursion` | Removing a pole gives the corresponding recursion for the blended table on sets with at least two poles. §4.2. |
| `rational_damping` | Bounds the damped Frobenius norm of the rational test by $\sqrt{\mathrm{cost}}\,F(y)/y$ when $0\le q$ and $qy<1$. §§4.1–4.2. |
| `constant_response` | The test on a constant sequence plus the weighted finite biases equals $F(1)$ in every specified row. §4.2. |
| `response_tradeoff` | Converts that identity into a Frobenius and bias inequality for weights in $(0,1]$. §§4.2–4.3. |
| `rational_barrier` | Interpolates the prescribed positive damped and undamped norm bounds to force a finite sum of biases. The growing-node and seed arguments are in §4.3. |
| `smooth_barrier` | If the damped test bound is at most half the damped constant response, the finite sum of biases pays at least $F(1)\sqrt N/2$. §5. |
| `odd_mass_bound` | The product of squared half-integers times $2m+1$ is bounded by $(m!)^2$. Rational grid. |
| `spacing_bound` | The appropriate factorial spacing product is at least twice the squared half-integer product. Rational grid. |
| `spacing_product` | Evaluates the product of the distance and summed-index factors as $(m-1-j)!(m+j)!$ for $j<m$. Rational grid. |
| `grid_residue` | Bounds the normalized residue at node $j$ by $2/(2j+1)$ times the transfer at one. Rational grid. |
| `grid_decay` | The transfer at $1/2$ is at most $2^{-m}$ times its value at one when $m>0$. Rational grid. |
| `grid_threshold` | For nonnegative energy and $16E\le m$, the explicit damping threshold holds for every natural $m$. Rational grid. |
| `odd_sum` | The finite sum of squares of reciprocals of positive odd integers is at most 2. Rational grid. |
| `grid_obstruction` | Every causal table has cost $>m/16$, or its unweighted squared grid biases total at least $N/32$. Rational grid. |
| `weighted_grid` | For $m,p>0$, $N\ge m(4m^2)^p$, the top energy and a gain-weighted bias sum cover $m$. Rational grid. |
| `finite_minimax` | For finite seed weights, a common upper $B$ on mean energy and on each mean grid loss implies $m\le80B$. Rational grid. |
| `play_eq` | The actual scalar query unfolds as the weighted sum of earlier noisy gradients. §1. |
| `query_response` | The same reference array represents actual scalar queries at every real gain, target and noise sequence in a finite prefix. §3. |
| `grid_query_loss` | Each noiseless target-one grid experiment has exactly the weighted squared-bias cost. §5. |
| `anchor_query_loss` | The noisy top gain has cumulative squared cost exactly equal to its response energy under identity noise second moments. §5. |
| `query_minimax` | The finite mixture implication is about actual scalar queries, with a common upper $B$ and the specified noise moments. §5. |
| `fair_moments` | Uniform Boolean sign paths have total mass one and identity second moments on the prefix. §5. |
| `hard_queries` | Every scalar array has an actual top-gain or noiseless-grid cumulative query loss strictly above $m/81$ when the finite horizon condition holds. §5 and [exercise](../exercise.md). |
| `momentum_identity` | Three exact energy identities for the scalar momentum-one recurrence. §7.1. |
| `restart_identity` | Telescopes the restart sum to the difference of two displacements. §7.1. |
| `restart_bound` | Unit initial error and zero displacement give a bounded query and a restart sum controlled by $u^{-1/2}$ for $0<u\le1$. §7.1. |
| `impulse_energy` | The weighted squared future-query response plus final energy is bounded by one for a unit impulse. §7.1. |
| `impulse_bounds` | Bounds finite sums of squared impulse responses with weights $1,u,u^2$, including both endpoints. §7.1. |
| `restart_scaling` | The scalar restart pair of envelopes, including the raw-error bound, implies a quarter contraction after rescaling, plus the explicit remainder. §7.3. |
| `lyapunov_diagonal` | The scalar entries of the $2\times2$ Lyapunov equation admit a solution for positive trace and determinant, and its top diagonal has the displayed formula. §6.1. |
| `shifted_covariance` | Specializes that equation and its normalized top diagonal to the half-shifted two-state model. §6.1. |
| `affine_gain` | Under the positive parameter and gain relation, proves positive shifted trace and determinant and gives the affine variance bound. §6.1. |
| `tuning` | The specified parameters satisfy those trace, determinant and variance conditions and give $k/2+\sqrt k/2+1/4$. §6.1. |
| `pooled_gain` | Sums the mode bound under the mean eigenvalue cap. The moment-envelope proof supplying the cap is in §§1 and 6. |
| `two_pivots` | A finite complex determinant identity under the two supplied inverse relations. §10.1. |
| `spectral_transfer` | The local determinant reduces to a determinant of an affine matrix pencil when the reference pencil has determinant one and the stipulated inverses. §10.1. |
| `local_determinant` | Derives that local determinant factorization from strict triangularity and an invertible finite source matrix. The angular integrations and Frobenius estimates in (15) use the manuscript proof. |
| `coefficient_sum` | The weighted coefficient sum is the current partial sum times its index minus the history sum. §13. |
| `coefficient_energy` | A finite weighted coefficient sum of squares equals squared deviations of the partial sums around their common mean. The infinite Parseval and Fejér steps are in §13. |
| `feedback_fraction` | Verifies the inverse-gain fractional transform away from its two excluded poles. §§13–14. |
| `approximation_error` | Exact difference of the two feedback fractions for nonzero denominators. §13. |
| `pole_density` | The reciprocal chart rewrites the weighted area density with its fourth-power Jacobian factor. §10.2. |
| `design_optimum` | The stated diagonal identity, dominance, affinity, one-sided continuity and maximizer imply the corresponding saddle inequality. Existence and profile continuity are proved in §§11–12. |
| `floor_penalty` | A nonnegative reference contribution can be removed from a positive-mass mixture by division by $1-\eta$. §12. |
| `cutoff_mass` | The radial mass interpolant has the endpoint values, radial derivative relation and derivative asserted for the lower certificate. The distributional source and rational enumeration are in §15. |
| `integer_cap` | The integer coefficient $t(t+1)/(t^2+3)$ is at most $14/13$. §9. |
| `weighted_cancellation` | The specified Young parameter for $t>1$ is positive and gives the two exact coefficients used in the strong-convexity cancellation. §9. |
| `composite_moments` | Substitutes the supplied moment bounds to obtain the composite constant. The cancellation, conditional centering and averaging arguments are in §9. |

## Nonvacuity and boundaries

- **Query lower bound.** The curvature grid is explicit, with $0<1-q_j<1$, target one and no noise. The top gain has target zero and genuine fresh signs. For example $m=2$ gives gains $1/16,9/16$ and needs $N\ge32$ at $p=1$, $N\ge512$ at $p=2$. The strict conclusion has no premise supplying difficult responses or assuming the lower bound. Arbitrary deterministic arrays enter through their actual query recursion.
- **Streaming and benchmarks.** The common fourth-moment envelope permits isotropic and mixed direction designs by finite coordinate sampling. The Gaussian residual supplies a positive lower covariance, and affine arrays can have arbitrary finite prefixes. Separate-output minimax constants use the positive noise and radius budgets, and the far probes in Model 2 use the unconstrained domain. Equation (3) alone permits rare designs for which the uniform minimax risk does not decay.
- **Sharp variational problem.** A positive uniform reference component is feasible by moving one inverse gain and leaving the other coordinates at their floor. For example $d=2,\mu=1,L=4,R^2=6$ gives an admissible $(4,1)$ curvature tuple while $(4,4)$ exceeds the budget. The exact scalar formula covers this binding budget. The full matrix sharp value under that restriction is open. The large-condition leading numerical constant has no asserted closed form.
- **Nonsmooth and gradient norm.** Positive $G,D$, a known $\mu>0$ in the strongly convex rule, and a Lipschitz perturbation of a quadratic give genuine examples. A uniform conditional total variance bound may allow time-varying covariance and does not by itself imply the sharper fixed-covariance bound. Neither projection rules nor general nonlinear smooth gradient-norm objectives are covered.
- **Formalization.** The finite stochastic calculation in `hard_queries` is the actual unit-scale scalar experiment. The positive-floor fixed-law result, the unrestricted covariance argument, the epoch-level stochastic limit and the exact variational optimum have manuscript proofs with the component checks identified above. [Literature review](literature.md)
