# Verification scope · FRL-618

The [manuscript](../manuscript.md) has SHA-256 `341e2b49e22a3581c2705aa7834ad07a657a6855608309f13f2cceb37c767dc7`. The [Lean source](../lean/Solution.lean) has 71,294 bytes and SHA-256 `9efecef9b737f6e57580da04608abb6443646ee60d549f3e9dcf13f8f88bc71c`. The frozen question JSON has SHA-256 `8fc335c9bde86242ee55b84e6ebea7ca454c451e294a7acbd60220cbdcc41823`. The review uses the three pinned source versions and the journal version of Rowland et al.'s quantile temporal-difference analysis. [Primary sources and prior art](literature.md)

*Human technical review is pending. Priority remains unestablished.*

## Independent replay

**PASS on all 54 stated propositions.** The 26 December 2026 replay used `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` and exited zero after 22.2 seconds with empty stderr. Both receipts match the independent receipt byte for byte, with SHA-256 `4506b7a9f45c92a324385d98fc466de796184708e185921e0f58954629453a10`. The checked platform was macOS arm64. Lean 4.24.0 was pinned at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The Mathlib manifest SHA-256 is `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`. [Verification receipt](verification.json) · [Replay receipt](../audit_replay.json)

Each theorem was checked against its named `_stmt` proposition. The reported dependency closures contain only `propext`, `Classical.choice` and `Quot.sound`. The source has no project-specific axiom or admitted proof. The statement-by-statement inventory below describes the actual hypotheses and conclusions.

## Coverage of the question

| Question | Manuscript result | Formal scope |
| --- | --- | --- |
| Exact law updates under unique optimality or ties | Theorem 1 gives a pathwise action-record criterion for exact and categorical mixtures. With mean preservation, a strict true action gap stabilizes the policy. Section 3 gives stochastic and population counterexamples with optimal ties, including a fixed priority and a population path with no finite-time ties. | `filtered_test` checks the abstract row-weight contraction criterion. The proof in probability supplies compact-support Wasserstein comparisons, martingale convergence, action-record cluster operators and the examples of §3. |
| Categorical fixed grid and clipping | Theorem 4 gives a counterexample with a strict true action gap on every uniform grid of at least three atoms. It covers deterministic population nonconvergence and harmonic-step polygons for the stated synchronous and single-row schemes. Two atoms give a positive result even with clipping. | `clipped_control` and `fifty_one` certify legal deterministic population paths with nonconverging means. The almost sure escape proof, the polygon limit and the two-atom contraction are mathematical arguments in the manuscript. |
| Quantile projection and sampled losses | Theorems 5–6 give separate constructions for literal law mixing, averaging locations and using actual pinball or Huber scores. The single-quantile results distinguish these updates. | `quantile_control` proves deterministic population nonconvergence for either averaging rule at resolution at least two. The score targets check bounds, local interval and drift identities, and the plateau obstruction with supplied oscillatory noise. The construction and analysis of the stochastic processes use §§6–8. |
| Asynchrony and point versus set convergence | Theorem 7 proves convergence to one random quantile-inclusion solution for fixed policies and for single-coordinate hard greediness under predictable coordinatewise Robbins–Monro steps. Theorem 8 explains common-step convergence of fixed-policy quantile law mixtures and counterexamples under serial and even nearly equal steps. | `point_convergence` assumes bounded paths and convergent accumulated noise with one-sided drift inequalities. `common_clock` checks the CDF comparison under supplied coupling and blend hypotheses. `serial_divergence` checks nonconvergence of the mass sequence for the alternating serial order. |

## Lean declarations

All names below have prefix `HardControl.`.

| Declaration | Checked conclusion and correspondence |
| --- | --- |
| `harmonic_steps` | The schedule $1/(n+2)$ has positive steps, divergent sum and summable squares. §§3–5. |
| `mixed_step` | The exact simultaneous three-coordinate map with fixed tie priority preserves the mixed sign pattern and gives the lower bound $(1-r)S+r$ on the new absolute-value sum. §4. |
| `persistent_radius` | Iterates of that map stay mixed, with radius at least the smaller of the initial radius and one. §4. |
| `descent_impossible` | An eventually lower-bounded real sequence cannot decrease by at least each ensuing step of a nonnegative divergent clock. §4. |
| `opposite_limits` | For the driven scalar damped recursion, a nonzero limiting successor forces a strictly opposite limiting sign if the coordinate also has a limit. §4. |
| `relay_diverges` | A mixed start under the stated synchronous scalar recurrence has no joint limit for positive common steps in $(0,1]$ with divergent sum. No stochastic or fluid premise enters. §4. |
| `available_grid` | The balancing equation has an admissible probability for every top parameter $M\ge2$ and $0<\gamma<1$. In the grid interpretation $M$ is an integer. §5. |
| `true_optimum` | The all-$A$ scalar value is strictly above one and satisfies its discounted equation. Identification of the expected-return Bellman fixed point is in the manuscript. §5. |
| `endpoint_rounding` | Gives the weight on $M-1$ at zero, clipping to $M$ for inputs at least one, and the lower bound confining successful backups to the top bin. §5. |
| `backup_valid` | The concrete three-mass projection of a valid successor row gives nonnegative normalized weights and the invariant zero mass $1-p$. §5. |
| `projected_choice` | Under the invariant zero-mass condition, the normalized backup gap is the negative of the chosen successor sign. Greedy ties choose $A$ in the definition. §5. |
| `no_fixed_point` | Excludes three valid compressed rows solving the circular projected equations for that fixed tie convention. The strict comparisons in §5 extend the conclusion to every pure selection at a tie. |
| `row_step` | A convex mixture keeps the row in the invariant form and satisfies the deterministic normalized scalar gap update. §5. |
| `legal_trajectory` | The chosen deterministic clipped initialization remains legal along the synchronous recursion. §5. |
| `grid_recurrence` | The three normalized categorical gaps start mixed and obey the exact scalar cycle recurrence. §5. |
| `clipped_control` | For every admissible grid parameter and common positive divergent clock, the concrete synchronous categorical population path is legal and its three means fail to converge jointly. Also checks the strict all-$A$ value comparison. §5. |
| `fifty_one` | For every $0<\gamma<1$, specializes to $M=50$ and provides a harmonic, square-summable clock with legal nonconvergent means. §5. |
| `quantile_optimum` | The success probability times the success reward plus discounted continuation at one is strictly below one. This is the true Bellman comparison for the population quantile example. §6. |
| `level_bounds` | Every valid midpoint has positive level. The last is the specified top level, and all others are below the terminal zero-mass threshold. §6. |
| `top_crossing` | Places the last quantile strictly between the required pre- and post-jump CDF levels. §6. |
| `pre_jump` | Below the chosen upper target, the model CDF contains only the terminal zero contribution, under a proper positive tail. §6. |
| `hits_level` | At the upper target the model CDF exceeds the last midpoint level strictly. §6. |
| `all_quantiles` | Reads the lower quantile for every midpoint from the concrete CDF built with a positive tail. The tail supports arbitrary finite convex combinations in the representation. §6. |
| `q_drive` | The normalized projected top atom has the prescribed opposite gap sign and unit size. §6. |
| `q_step` | Either tail-law mixing or location averaging preserves the positive-tail formulation and gives the exact scalar mean update. §6. |
| `proper_qrun` | The explicit population paths have proper tails at all iterations under the common clock. §6. |
| `q_recurrence` | The three quantile gaps are mixed initially and satisfy the coupled recurrence for either population rule. §6. |
| `quantile_control` | Under either population rule the three table means fail to converge jointly, with proper finite tails and the strict scalar Bellman comparison. Resolution is at least two. §6. |
| `no_upcrossing` | Vanishing increments, a convergent noise path and eventual downward comparison above a threshold exclude a positive excursion beyond it. Assumes the stated recurring upper and lower values. §8. |
| `no_downcrossing` | The lower-threshold version gives the companion excursion bound under its one-sided inequality. §8. |
| `inner_bounds` | An oscillating coordinate's limsup lies below its lower solution endpoint at the limsup vector, and its liminf lies above the upper endpoint at the liminf vector. Boundedness and the specified drift and noise properties are hypotheses. §8. |
| `point_convergence` | The finite vector path satisfying `Scores` converges componentwise. This statement supplies the deterministic contraction step. Stochastic boundedness and membership of the limit in the solution set are established in §8. |
| `threshold_lock` | A real averaging recursion stays above a threshold once the old value and every fresh input lie above it. §9. |
| `paired_threshold` | Two ordered scalar blends with a common clock and cross-time ordering of the fresh inputs cannot repeatedly straddle the threshold in the forbidden order. §9. |
| `common_clock` | Given `TargetPath` with bounded quantile locations, ordered CDFs, a common blend clock and the supplied threshold coupling inequality, the locations converge. §9 derives those assumptions from the operator and identifies the limiting law. |
| `residual_step` | The exact residual initialization weight under the harmonic schedule, with positivity and strict decrease. §9. |
| `first_median` | The first midpoint is 0 or $\gamma$ according to the order of the two residual weights in the explicit fork CDF formula. The proposition is an algebraic lower-quantile test. §9 supplies valid probability weights. |
| `upper_fork` | At each higher midpoint the same fork CDF reads the terminal atom at 2 under the valid residual bounds. §9. |
| `first_order` | The actual first midpoint in the deterministic alternating blocks follows their parity. §9. |
| `order_identity` | The exact averaging identity between epoch endpoints for the root mass at zero. Each epoch multiplies its cumulative clock by four. §9. |
| `serial_divergence` | The prescribed serial mass path has no real limit. The correspondence with a three-row evaluation problem is in §9. |
| `phi_value` | The specified golden ratio is greater than one and satisfies $\varphi^2=\varphi+1$. §4. |
| `backward_error` | In the positive backward Fibonacci recurrence, the absolute error mode grows by a factor $\varphi$ per backward index. §4. |
| `golden_ratio` | Backward positivity forces the unstable backward error mode to vanish identically. The limiting switch recurrence is obtained analytically in §4. |
| `face` | Along the specified open segment, the driving signs, radius and endpoint ratios follow the switch formulas. The construction and complete classification of fluid paths are in §4. |
| `tracks_upper` | A divergent weighted average eventually lies below any strict upper margin of an eventual input bound. §2. |
| `filtered_test` | Nonnegative error sequences with the given finite row averages and contraction comparison tend to zero together. The law-valued comparison, martingale remainder and cluster interpretation are in §2. |
| `score_bounds` | The normalized pinball or Huber score stays in the stated range and has known saturated values beyond the width. §7. |
| `plateau_comparison` | Scores in the two-reward example are bounded by the corresponding centered two-point increment on the specified sides of the plateau. §8. |
| `regression_diverges` | Any score trajectory satisfying the nonnegative-step hypothesis and whose weighted two-point noise has unbounded excursions in both directions fails to converge. The probability-one excursion event for the specified steps is proved in §8. |
| `rank_geometry` | The model's positive restoring slope, interval fraction bounds and balance equation are exact. §7. |
| `high_drift` | The supplied affine CDF on the high strip gives the stated conditional score drift after the Huber offset. Distribution integration and eventual localization are in §7. |
| `uniform_interior` | Under the stated bounds on shift, width and location, the Huber neighborhood lies inside a low-success uniform interval. §7. |
| `summed_score` | The supplied affine location scores give the exact normalized mean-gap drift with an additive error proportional to the low-location deviation. The proof realizes and localizes the scores in §7. |

The main conditional results have substantive witnesses. The grid and clock are constructed in `available_grid` and `harmonic_steps`, and an explicit grid of three points has $p=8/15$ and $\gamma=15/28$. Resolution two and $\gamma=1/2$ give a valid population quantile witness. The manuscript constructs actual CDF and score paths satisfying the comparison hypotheses for the corresponding positive regimes. The pure selector and explicit initializations are part of the deterministic Lean counterexamples.

## Limits of the result

- **Models and steps.** The cycle constructions have three decision states and a terminal convention. Their discount range is $0<\gamma<1$. Their stochastic claims use fresh conditional samples with the specified synchronous or uniform single-row sampling schemes. The population obstruction allows any stated positive common divergent clock, whereas the polygon conclusion uses harmonic scaling. Zero discount removes the successor input and leaves estimation from the fixed reward laws.
- **Algorithm variants.** Categorical results concern projected mixture updates on probability masses. The tabular quantile semi-gradient uses current hard-greedy targets. Likelihood gradients on categorical logits, deep function approximation, target networks and replay-buffer algorithms are outside these theorems. The population analysis keeps literal law mixing and location averaging distinct.
- **Limits and selections.** Point convergence, distance to a solution set and exact fixedness under a prescribed quantile endpoint or action priority are separate properties. The almost sure point theorem concerns quantile or Huber solution intervals under its stated policies and steps. In the cycle examples a nonzero radius and the polygon describe subsequential limits of normalized gaps.
- **Numerical evidence.** The separate Python replay checks exact arithmetic for categorical targets, projected quantiles, local expected scores and symbolic switching identities. Its finite sampled categorical trajectory illustrates the behavior. The eventual escape from the origin, the almost sure cluster set and the probability-law convergence theorems are established in the manuscript.
