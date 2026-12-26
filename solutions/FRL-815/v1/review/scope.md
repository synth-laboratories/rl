# Formal-to-informal correspondence and scope audit · FRL-815

This audit compares the [manuscript](../manuscript.md), SHA-256 `936a4eadff54b0540065572fbfcbe24f60b3edf1aa45a16286b2ed0a887e25fc`, and [Lean source](../lean/Solution.lean), 46,483 bytes, SHA-256 `6a4c27f563c5b1d4a41691f4e90eb8f0d131a70195381d65adb79d2f05787662`, against the frozen question, SHA-256 `9e8d1314aea81c868036e9884a9829d1d5e4d434457f32a3878adcd62829277e`. Wen, Precup, Van Roy and Singh's 26-page arXiv v1 PDF has SHA-256 `e4c766a61dbf2ac3d340bd7d257fcf6d40417ed06f2da7926451b5d075a7b29e`. [Pinned primary paper](https://arxiv.org/pdf/2507.21479v1)

*Human technical review is pending. Priority remains unestablished.*

## Independent replay and proof hygiene

**PASS for the 40 stated Lean propositions.** The 26 December 2026 replay ran `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` on macOS arm64 and exited successfully after 26.5 seconds with empty stderr. Its JSON matched both existing receipts byte for byte, with SHA-256 `f853ecd0d7735e7d4f50a4697d3c1f4bc3284ed7750765f7df0168fba968aaf6`. [Verification receipt](verification.json) · [Replay receipt](../audit_replay.json)

- **Pinned dependencies.** Lean 4.24.0 at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, with Mathlib manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`.
- **Statement checks.** Each named theorem was checked against its named `_stmt` proposition. The only axioms in the reported closures are `propext`, `Classical.choice` and `Quot.sound`. The source has no project-specific axioms or admitted proofs.
- **Figure 7 arithmetic.** The integer interval procedure in manuscript §7.5 gives the enclosures. Its replay checked the rounded matrix solves, positive pivots, rate and threshold comparisons, both ends of each tabulated nonzero gap, and the 60- and 80-bit allocation intervals. Floating-point sanity tests exercise additional examples. The proof of the matrix and entropy inequalities is needed to interpret the integer checks.

## Correspondence with the frozen question

| Requirement | Manuscript result | Lean scope |
| --- | --- | --- |
| Necessity for zero incrementality loss, including singular gains | Theorem 1 gives the necessary and sufficient support precision test for every transition, with nonsingular observation innovations. It supplies a Gaussian implementation and a strict quantitative two-time bound against arbitrary standard Borel memories. For ambient invertible gains this gives the necessity of the paper's equation (14) for equality. | Hilbert-space contraction factorization, scalar inverse-precision identity and trace comparison, and scalar log-volume conversion are checked. The conditional entropy inequalities, Gaussian posterior calculus and matrix compressions are proved in the manuscript. |
| Necessity for linear-Gaussian optimality | Propositions 2 and 2A exhibit exact Gaussian optima with positive excess. Proposition 2A gives a compact convex program under stated two-time sufficient hypotheses, including a family where gains are invertible and equation (14) fails. | Checks cover the early-storage exponential bound, the rate-split recovery and the explicit two-time precision comparison. The conditional entropy converse, model covariance computations and Gaussian construction are in the manuscript. |
| Exact coupled low-capacity value and strategy | Theorems 3–4 give an attaining posterior-law program and finite two-sided approximation for Gaussian prediction. Theorems 5–8 give the stable long-run value, a zero-gap criterion, a shared-memory allocation theorem and quantitative Figure 7 bounds. | Checks cover finite coupling realization, resampling, change of input law over finite alphabets, phase-budget averaging, scalar threshold identities and conditional tangent certificates. The general optimizer, steady limit and numerical certificates use the separate arguments above. |
| Active continual control with actions affecting transitions and information | Theorem 9 gives the exact action-inclusive flow formulation with attainment for finite POMDPs and the specified coercive Gaussian setting. Section 8.2 gives finite approximation for finite POMDPs. Theorems 10–11 give solved vector and scalar control regimes and an information-price separation. | Checks cover finite compression and erasure identities, a scalar entropy telescoping implication, fixed-point recurrences, Riccati-square algebra and an abstract inner-product obstruction. The controlled history model, entropy power inequality, vector log-det optimization and limiting strictness proof are in the manuscript. |

## Certified declarations

All 40 names have the prefix `Retained.`. Hypotheses in the right column describe the scope of the individual checked statements.

| Declaration | Checked conclusion and correspondence |
| --- | --- |
| `support_factor` | A squared-norm domination between linear maps is equivalent to a contraction factoring the dominated map through the first. The intermediate space is a finite-dimensional real inner-product space. §2.4. |
| `scaled_noise` | For an active variance $s>c>0$, the gain and precision are positive and rescaled additive noise has variance $(1/c-1/s)^{-1}$. §2.4. |
| `trace_comparison` | For $s\ge0,c>0,d\le1$ and $p=\min(1,c/s)$ on the positive modes, the scalar trace comparison holds using the inactive branch $p=1$ also at $s=0$. The diagonal summation is in §2.1. |
| `left_tail` | On $0<z\le1$, $(1-z)^2\le2(z-1-\log z)$. §2.3. |
| `log_displacement` | Two scalar one-sided bounds on $\log z$ in terms of $\phi(z)=z-1-\log z$ for $z>0$. §2.3. |
| `aggregate_logs` | Sums both one-sided log bounds over a finite family of positive eigenvalue parameters. Interlacing for matrix compressions is in §2.3. |
| `invert_volume` | Inverts the scalar square-root comparison between the log defect and the two nonnegative costs. §2.3. |
| `two_time_gap` | Derives the normalized lower bound from two spectral slack bounds and the log-volume comparison with one information slack. The entropy and interlacing inputs are hypotheses. §§2.1–2.3. |
| `strict_defect` | A positive log defect and nonnegative subspace dimension give a strictly positive squared gap expression. §2.3. |
| `early_storage` | The exponential excess comparison for $0\le x\le y$ and $z\ge1/2$ is nonnegative. The rate interpretation and loss calculation are in Proposition 2. |
| `disintegrate` | A nonnegative joint array with specified row masses has stochastic rows realizing it, with a legal row on null events. The output alphabet is finite and nonempty. §3. |
| `implement_compression` | The finite row and column mass equations and posterior barycenter equation are equivalent to existence of a stochastic compression array with the same output masses and posterior moments. Standard Borel disintegration and runtime induction are in §§3 and 8.1. |
| `bin_resampling` | A uniform rowwise $\ell^1$ error remains an upper bound after averaging with a probability mass function. Binning, transitions and rounding are in §§4 and 8.2. |
| `erase_after_observation` | The proposed clipped erasure probability lies in $[0,1]$ and either erases certainly or leaves the scalar leakage bound at most the budget. The action disclosure and survivor law are established in §8.2. |
| `gibbs` | Nonnegativity of finite KL for a nonnegative first probability and strictly positive reference probability. §5.2. |
| `trial_marginal` | Finite-sum identity decomposing the average trial-marginal log expression into the information expression and an output marginal term. Its unconstrained algebraic statement uses Lean's total real logarithm. The probability use supplies the domain conditions. §5.2. |
| `change_input` | For a finite stochastic channel with positive reference output masses, domination of input probabilities bounds the resulting mutual information by the same multiplier of the reference information. The continuous-law argument is in §5.2. |
| `phase_budget` | A permutation of nonempty phase indices preserves the phase-average charge bound, and mixing with the stated independent weight pays the averaged startup charge. The construction of the process and the density bound are in §§5.2–5.4. |
| `all_paired` | A strictly decreasing secant of the tilted convex cost gives a range on which all-bits-to-pairs strictly beats a positive scalar allocation. §7.2. |
| `some_scalar` | A strictly increasing secant gives, at and beyond its upper endpoint, a strictly improving positive scalar allocation. §7.2. |
| `schur_two` | The two-dimensional quadratic-form criterion with strictly positive leading diagonal is equivalent to nonnegative determinant. §7.1. |
| `stein_determinant` | Under the stated first-column norm and ratio upper bound, the two-coordinate precision test is equivalent to the displayed determinant polynomial inequality. §7.1. |
| `critical_root` | With nonzero coupling and the stated strict slope condition, the stable formula for the first root lies in $(0,1)$ and solves the quadratic. §7.1. |
| `stein_threshold` | Nonzero coupling and squared Frobenius norm below one give the exact precision-ratio threshold on $[0,1]$. §7.1. |
| `level_threshold` | Converts the ratio threshold to the exact water-level threshold when both modes are active and the eigenvalues are ordered. §7.1. |
| `tangent_correction` | An abstract Hilbert-space quadratic remainder pays for a tangent correction with an explicit squared-norm penalty under the stated pairing sign. §7.5. |
| `scalar_tangent` | The scalar capped minimizer gives a tangent lower bound with an added $\phi$ term. §7.4. |
| `two_multiplier_bound` | Combines two nonnegative multiplier slacks, a supplied strong tangent inequality and a pairing sign to bound cost. The actual matrix Hessian, witnesses and positive-definiteness checks are outside this declaration. §§7.4–7.5. |
| `allocation_width` | Converts an objective bracket and positive multiplier of scalar $\phi$ into a logarithmic allocation bound. §7.5. |
| `eightieth_bit_bracket` | Gives the outer gap bracket from assumed trial-value, penalty and optimum comparisons. Integer interval arithmetic supplies the numerical premises. §7.5. |
| `recover_split` | The saturation and cap in Proposition 2A preserve feasibility of the scalar directional comparison, achieve the determinant product and weakly lower the first cost. Gaussian channel realization is in the manuscript. |
| `invertible_failure` | For $y>1$, the explicit piecewise transferred precision lies strictly above $y-1$ and at most $y^2-1$. The Kalman example, check of actual gain rank and identification of these quantities are in §2.6. |
| `entropy_telescope` | Sums two supplied scalar inequalities to give a finite bound on total defects and action leakage. Establishing the entropy inequalities for the controlled process is separate. §8.3. |
| `variance_envelope` | The stable affine lower recurrence has the displayed fixed-point envelope, including its transient term. §8.4. |
| `unstable_envelope` | At or above unit recurrence multiplier and positive noise, the envelope rises at least linearly. This is a scalar statement. §8.4. |
| `control_square` | Algebraic scalar square completion under the Riccati and gain identities on the real cost inputs. The relation to conditional means and residuals is in §8.4. |
| `priced_gain` | The positive-cost scalar Riccati and gain relations imply nonzero gain, nonzero closed-loop coefficient and its strict stability. §8.4. |
| `price_obstruction` | Given linear relations, fixed error and noise norms and indicated orthogonalities in a real inner-product space, the two mean vectors cannot be orthogonal. The near-optimal sequence and limiting joint law produce these hypotheses in §8.4. |
| `log_sum_tangent` | Scalar lower supporting inequality for a log-ratio term at positive arguments. §§2.1 and 5.2. |
| `finite_processing` | Finite KL data processing for strictly positive input probabilities and output marginals of a stochastic matrix. Conditional differential-entropy processing uses the manuscript argument. §§2.2 and 7.3. |

The substantive premises have concrete instances. The two-time examples have nonsingular observation innovations and strict directional defects. The convex program in Proposition 2A always permits independent memories and the exhibited explicit model satisfies its recovery hypothesis. Finite compression allows nontrivial posterior merges with positive mass and legal zero-mass rows. The Figure 7 interval procedure verifies strictly positive multipliers and the matrix correction independently of the checked real-arithmetic implications. The scalar control contradiction uses $a\ne0$, positive process noise and action price, and $0<e^{-2B}<1$ in the stabilizable regime.

## Scope boundaries

- **Prediction.** The finite-horizon theory assumes Gaussian exogenous dynamics and nonsingular innovations. It permits singular filtered means and singular or changing water-filling gains. The benchmark criterion concerns equality with the relaxed optimum. General Gaussian optimality when there is a positive gap remains open.
- **Computability.** The finite grid is exhaustive and can grow rapidly. Its guarantee uses computed Gaussian tail and cell-integral bounds for fixed computably specified inputs. The long-run result uses Schur stability, positive definite process and observation noise, a Gaussian start and the unconditional per-time bound. The staggered schedule and its budget averaging are part of the construction.
- **Allocation.** The split theorem uses independent streams with one group attaining its relaxed curve at all budgets, and tracks marginal charge for that group and conditional charge for the other. The Figure 7 gap concerns total squared error per time over 300 coordinates. Its allocation intervals allow coupled encoders and report the total rate for the paired group.
- **Active control.** The charge includes past actions, and the fully observed vector formula assumes unrestricted additive actions and zero action penalty. The additive noisy observation extension concerns stabilization. General positive-action-cost retained values and efficient methods for large partially observed systems remain open.
- **Evidence.** The kernel certificates cover the declarations above. Conditional entropy and KL arguments for continuous laws, posterior-law compactness, weak limiting arguments for control and the numerical enclosures are established through the [manuscript](../manuscript.md) and its described interval procedure. [Literature review](literature.md)
