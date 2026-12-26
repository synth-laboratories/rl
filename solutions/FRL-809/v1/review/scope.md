# Formal-to-Informal Correspondence and Scope Audit · FRL-809

This audit compares the 25 target declarations in namespace `H19_01` with the frozen `questions/FRL-809/v1/question.json` (SHA-256 `9cf5504af53ca1f91a8262f29d41ee47adb384f39bda8d51696b1f9b3d102f45`). It also compares the manuscript with the source's Eq. (6), Eq. (10), Lemmas 3, 9, 12 and 13, and Theorems 1–2. *Human technical review is pending. This work makes no priority claim.* [Pinned source PDF](https://arxiv.org/pdf/2610.25469v1)

## Independent Replay and Hygiene Verdict

The declaration review examined hypotheses, definitions and conclusions independently of the source derivation. Lean replay and its axiom report are supplied in the package verification evidence. The proof file defines `iidProb` as a product of probabilities and `iidExpect` as the complete finite sum. The risks in A1 and B0 use the last coordinate of an extended independent history to sample the current loss. Removing a specified coordinate preserves the product law. The tree risk statements instead take an explicit weighted evaluation of every loss at the endpoint.

An independent rerun of the original seven-check numerical script in an isolated copy returned exit 0. Check 5 emitted a possible-inaccuracy warning at $T=24$ in the single-trajectory relaxation. Runs sampled $\{2,4,8,12,16,24\}$ for that relaxation and $\{2,3,4,5\}$ for the binary formulation. The separate pathwise energy runs used $\{2,4,6,8,10,12\}$ and the deletion-vector square runs used $\{2,4,6,8,10\}$. The Python results support finite computations. The claims in the manuscript that require universal quantifiers use mathematical proofs.

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause | Evidence | Audit verdict |
| --- | --- | --- |
| Constant $0<\eta<2/\beta$ and interpolating i.i.d. convex losses | A1 quadratic and B0 smooth finite-law models assume a normalized nonnegative probability law and self-adjoint positive Hessians or smooth first-order convexity. B0 requires every component gradient to vanish at the common point. | Exact within the finite-support formal model. The written expectation argument gives the analogous measurable-law statements. |
| Quadratic and affine $O(1/T)$ baseline | A1 proves $O(R^2/(\eta\delta^2t))$ and at greedy step specializes to $\tfrac{1+\sqrt5}4\beta R^2/t$. | Improves the original quadratic stability factor and greedy constant. Affine and normalized residual consequences use the source reductions. |
| Sharp exponent as $\eta$ approaches $2/\beta$ | A1 and A3 give exponent one for a uniform distance-decrease bound and bracket the quadratic risk exponent between $3/2$ and $2$. A2 matches exponent one on commuting Hessians. A4 matches the displacement lemma's exponent one. | Partial answer to the risk clause, with exact exponents only for the named subclass or auxiliary quantities. |
| Is $O(1/T)$ universal for smooth fixed-step interpolating SGD? | Zhong and Zhou's independently published December v2 supplies a matching logarithmic lower bound at the greedy step on actual finite i.i.d. instances. B3 proves separate facts about the specified scalar inequalities. | The general universal claim is false by the external theorem. The package does not claim its log example as a new smooth-SGD lower bound. [Zhong and Zhou, Theorem 2.3 and Corollary 2.4](https://arxiv.org/pdf/2611.14811v2#page=4) |
| Is $O(1/k)$ universal for convex POCS or margin-one classification forgetting? | B0 gives a sufficient distance-decrease criterion. B2 refutes a deterministic extension of quadratic Eq. (10) on homogeneous half-spaces. The margin-one sets are polyhedra. | Open on the reviewed evidence. The ordered counterexamples concern proof inequalities; the external general-loss lower bound does not construct squared-distance losses. |
| Average iterates, regularization, sampling and class restrictions | The formal upper bounds are for i.i.d. samples, fixed steps and last iterates. The lower-bound laws in A3 can depend on the horizon. | Covers the stated i.i.d. branch. One-pass sampling without replacement and changing regularization schedules are separate settings. |

## Certified Lean Declarations (`25` Targets, Namespace `H19_01`)

| Declaration | Formal conclusion and hypotheses |
| --- | --- |
| `theoremA1_spectral_identity` | Polynomial identity and nonnegativity for $0\le\mu\le b<2$, with $b>0$. It does not assume a matrix inequality. |
| `theoremA1_one_step_interpolation` | Three inequalities for an explicit linear step in a real inner-product space. Self-adjointness and both quadratic-form bounds on $H$ are inputs. |
| `theoremA1_eq10_quadratic` | Recursively defined quadratic trajectory and deletion sum for every word of length $t$. Proves the squared norm bound from the pathwise recurrence and one-step inequality. |
| `theoremA1_young_cancellation` | The algebraic identity when $\lambda=\kappa/(2-b)$. The real distance placeholders can be arbitrary. |
| `theoremA1_quadratic_last_iterate` | Three inequalities for fully defined finite i.i.d. quadratic SGD, $t=m+1$. The law, Hessian assumptions, stability and $x_1,x^\star$ are explicit. Bounds average over the actual finite history, with no assumed risk estimate. |
| `corollaryA1_greedy_golden_ratio` | Coefficient identities and strict comparison at $\eta=1/\beta$. The statement does not quantify over Kaczmarz matrices or forgetting processes. |
| `theoremA2_scalar_upper` | Deterministic eigenvalue envelope under $0\le\lambda\le\beta$ and $t\ge1$, with refined second inequality for $t\ge2$. |
| `theoremA2_commuting_upper` | Bounds an explicit diagonal-coordinate risk expression with a finite probability law. The coordinate formulation is the input; the paper argument supplies simultaneous diagonalization and the i.i.d. recurrence. |
| `theoremA2_1d_matching_lower` | Strict lower bound for the highest-curvature scalar quadratic at $\lceil1/(2\delta)\rceil$ with $0<\delta\le1$. The Lean statement correctly requires $x_1\ne x^\star$. |
| `theoremA3_tree_hessians_valid` | Self-adjointness, nonnegative quadratic form, and upper bound $\beta I$ for each matching operator, absorbing variants and leaf operator. |
| `theoremA3_part1_distance_decrease` | Unit initial vector, normalized finite law, and two lower bounds on $d_T-d_{T+1}$ at $T=1+\lfloor1/(2\delta)\rfloor$. Explicit tree trajectories are part of the statement. |
| `theoremA3_part2_supercommuting_risk` | For each qualifying horizon and $0<\delta\le1/16$, gives a normalized finite law, unit initialization and an expectation lower bound with constant $e^{-9}/(8\sqrt{2\pi})$. It evaluates full population risk at the endpoint. |
| `theoremA3_part2_plateau` | The scalar case for $1\le T\le2L$ and an actual finite-law tree at each intermediate horizon. It gives uniform constants for these horizon ranges. |
| `theoremA4_halfspace_properties` | Unit normals, Fréchet derivative, Lipschitz gradient, first-order convexity, common minimizing zero, and starting risk $\beta/2$. |
| `theoremA4_1d_limit_recurrence` | Exact mean absolute displacement and its Jensen comparison to the second moment for the auxiliary binary recurrence. The auxiliary process is not used as a jointly interpolating instance. |
| `theoremA4_lemma3_sharpness_2d` | Exists a positive angle below $\pi/4$ at every allowed $\delta$ and $\beta$, with the stated expectation lower bound after exactly $\lfloor1/\delta\rfloor$ draws. The conclusion is about the actual two-dimensional dynamics. |
| `propositionB0_universal_reduction` | Explicit finite i.i.d. trajectory and two unconditional consequences of convexity, smoothness, interpolation and the schedule assumptions. No $1/t$ distance-decrease estimate is assumed or concluded. |
| `theoremB2_halfspace_refutation` | Unit normals and loss hypotheses for the $3m$-step construction, exact endpoint and deletion-vector sum square, and violation of unit bound for $m\ge5$. The evaluation follows the supplied deterministic order. |
| `theoremB2_2d_t2_witness` | The aggregate difference of two squared endpoint distances equals $(1+\sqrt2)/2$ and exceeds one. The asserted inequality concerns energy, separately from Eq. (10). |
| `theoremB3_lemma9_sum` | The explicit scalar risk sum is bounded by $R^2/\eta$, strictly below the source's sum bound under the stated positive parameters. |
| `theoremB3_lemma12_pointwise` | The constructed scalar gradient second moment satisfies the source's sharper interpolation self-bound at each index. |
| `theoremB3_eq6_discrete` | Suffix-regret inequality for every starting index and the chosen end $T$ on the explicit scalar pair. |
| `theoremB3_multiscale_h_half` | Uniform prefix average and lag-sum bounds on the constructed scalar sequences. Nonnegative subinterval restrictions and the combined normalization used in the manuscript follow by elementary comparison. |
| `theoremB3_log_sharpness` | Exact scalar endpoint identities and two explicit finite logarithmic bounds on the harmonic expression. The manuscript derives its finer leading coefficient by integral comparison. |
| `theoremB3_orabona_optimality` | Algebraic coefficient expansion and the unique equality case for minimizing the average-risk coefficient under nonnegativity of the earlier-risk coefficients and terminal normalization. It does not assert simultaneous minimization of every gradient coefficient. |

## Kernel Results, Paper Derivations, and Open Claims

- A1 and B0 pass hypotheses to finite-product expectations directly. Their extension in prose to arbitrary measurable laws uses i.i.d. marginalization and pointwise inequalities. The identification of $x-\max(0,\langle a,x\rangle)a$ as a metric projection onto a unit-normal half-space is an elementary geometric step in the manuscript.
- The formal commuting upper bound covers the explicit coordinate-risk expression. The spectral identification with commuting matrix random dynamics and the Kaczmarz and forgetting reductions are written proofs or applications of the source paper.
- For B3 the checked inequalities have real sequences as inputs and outputs. They do not assert existence of a stochastic trajectory with those marginals. The reported numerical SDP values and multiplier are absent from the theorem list.
- The exact risk exponent for noncommuting quadratics and the projection-specific logarithm question remain open. The broad greedy-step smooth-SGD logarithm result is external. The paper by Zhong and Zhou is cited for that conclusion and does not form an assumption for any of the 25 targets.

[Manuscript](../manuscript.md) · [Literature and related results](literature.md)
