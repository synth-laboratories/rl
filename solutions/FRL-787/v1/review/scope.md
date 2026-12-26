# Formal-to-Informal Correspondence and Scope Audit · FRL-787

This review checks the published question revision against the mathematical manuscript and the 21 readable Lean theorem targets in namespace H17_01. The verdict is **pass for the stated partial mathematical result**. The general exact bit–value law remains open.

*Human technical review is pending. No priority claim is made.*

---

## Independent Replay and Hygiene Verdict

- **Primary source.** The inspected arXiv:2611.03414v1 PDF has 42 pages and its SHA-256 digest matches the revision pinned in the question. The paper's one-stage and summed formulas were identified independently. [Primary paper](https://arxiv.org/pdf/2611.03414v1).
- **Lean target audit.** The readable source was reviewed statement by statement and passed the pinned diagnostic compilation. The release replay and axiom record bind the final Lean file. The table below records exact statement scope.
- **Independent Python replay, 26 December 2026.** The six original checks and all six reviewed checks exited zero in separate scratch copies. The reviewed checks add a rational joint-diameter counterexample bound, use integer arithmetic for all $131{,}072$ deterministic five-position triples, and distinguish all-label from tail-only Fano witnesses. Gridded value iteration, floating-point linear-system solves and FFT comparisons are numerical corroboration. Those methods do not certify the global optima of unrestricted FSC classes.

## Clause-by-Clause Correspondence Against the Public Question

| Public question clause | Result | Scope |
| --- | --- | --- |
| Trace the tight rate-distortion law $D_e(B)$ for general finite discounted POMDPs | Exact high-cost curve in the controlled active-probe family, exact exogenous-reveal curve, nondivisible tracking obstruction, and noisy tracking bounds. | **Partial.** General controlled models and the full noisy tracking curve remain open. |
| Construct a predictive-quantization or recurrent-summary FSC without $\gamma\Lambda_\delta<1$ | Hilbert predictive controller with exact Bayes, $\tau\le1$, and conditional support closure. An explicit $O(2^{-B/d})$ upper bound follows for positive transitions and the stated initial-belief class. A two-trajectory residual bounds a fixed surrogate and FSC update. | **Partial.** A small support-closed codebook with low error can fail to exist at a prescribed budget. The upper bound does not match a general lower law. |
| Match the decision-witness converse without filter contraction | The nonuniform cardinality bound is exact for relaxed one-stage decoding. It matches the actual exogenous-reveal curve, while the high-cost active-probe curve uses a separate recursion-sensitive dual argument. | **Partial.** A fixed witness can have zero frequency for some controller choices. Unrestricted stagewise encoders can fail recursive implementability. |
| Go beyond action-independent noiseless beacon cycles and filter-stable windows | The action-dependent probe changes the observation law on a persistent hidden rule. Multi-erasure scores and quotient shifts treat $p>0$. The five-position obstruction is a conditional finite recursion followed by discounted summation. | **Exact scope.** Claims are specific to the stated model families. |

## Certified Lean Declarations (21 Declarations, Namespace H17_01)

| Lean declaration | Kernel statement | Analytical step outside the statement |
| --- | --- | --- |
| prop1_regularized_threshold | Lower bound on the regularized sensitivity expression from a finite observation law, including $\delta=1/50$ and the necessary threshold when discounted sensitivity is less than one. | Identification with equation (5) of the primary source. |
| prop1_exact_impossibility | Tube sensitivity is at least twice the number of feasible observations, under the stated pointwise denominator hypothesis. | Extracting this hypothesis from the source's tube condition. The target says nothing about divergence of exact Bayes from the presence of a zero likelihood. |
| prop1_vacuity_threshold | Lower bound on a bias that majorizes all point-mass smoothing errors, and when its discounted term exceeds the trivial cap. | A state-independent observation makes the actual bias majorize these errors. |
| lemma1_exact_bayes_nonexpansive | Matched observation feasibility, matched corrected support, and nonexpansiveness of the finite-support likelihood update. | Interpretation as correction of true and stored predictive priors. |
| lemma1_tv_le_tanh_hilbert | Sharp-form upper inequality for positive normalized finite vectors and the linear upper estimate. | Restriction to the shared support and explicit binary sharpness example. |
| lemma1_birkhoff_contraction | Common output support and nonexpansiveness for nonnegative stochastic prediction, and a stronger Birkhoff bound for positive inputs and a strictly positive matrix. | The positive-matrix bound on equal-support boundary inputs follows by continuity. |
| lemma1_qstar_span_bound | Finite-vector span estimate and an abstract greedy comparison from assumed action-value Lipschitz control. | Representing $Q^\star$ by a supremum over affine continuation returns establishes the assumed Lipschitz estimate. |
| theorem1a_hilbert_recap | Discounted summability, the $\tanh$ comparison and the linear bound given a nonnegative distance sequence and a scalar recurrence. | Support-closed FSC construction, pathwise recurrence, planner truncation, and performance-difference bridge. |
| theorem1b_ais_bellman_residual | Span–TV pairing bound and telescoping of two bounded scalar sequences satisfying the displayed recursions. | Building the recursions from the two POMDP policy laws and allocating slots to pooled modes. |
| corollary1_1_joint_projective_diameter | Cross-action bound for predictions under positive rows, uniform coordinate-error-to-oscillation estimate, and a concrete pair of different rank-one transition models. | Construction and counting of the midpoint grid, the initial-prior condition, and the positive zero-bit value gap of the worked model. |
| theorem2a_renewal_and_stopping_time | Renewal series, scalar convex combination inequality for a fixed time, and full-value benchmark algebra. | Exogenous reset law, independence before probing, and conditioning on the first probe time. |
| theorem2a_dual_certificate_and_regime1 | Discounted lower bound under explicit per-label probe, guess, and capacity inequalities, with the multiplier attaining one at high cost. | Deriving those inequalities for a general randomized FSC and implementing the achieving policy. |
| theorem2a_four_regimes_and_sandwich | Geometric policy values and pairwise inequalities on positive tails, with the bound ratio. | The two policy-table constructions for re-probing and keeping the readout active. No exact four-regime optimum is part of the theorem. |
| theorem2b_multi_erasure_converse | Finite convolution decoding probability at most $2^B/n$ for a uniform input and stochastic channel. | Conditioning on the erasure count, independence from the erased increments, and the full-history value. |
| theorem2b_symmetric_circular_unimodality | Every projected convolution power has a maximum at the specified cumulative shift. | The link between coset mass and closed-loop quotient success, and evaluation of the resulting discounted interval. |
| prop2_z5_nondivisibility_obstruction | The first three stage accuracies are at most $2/5$, and their weighted deficits give at least the stated $1/45$ contribution for randomized finite tables. | The identification of those tables with induced FSC updates on the odometry-only events and the rest of the stagewise bound. The sharper single-stage ceiling $17/45$ and the attaining table are established in the manuscript. |
| theorem3a_opt_partition_lp_duality | Top-mass error, an attaining threshold certificate, and the cardinality lower bound for randomized encoders and subprobability decoders. | Conditioning on the POMDP witness and applying the Bellman action margin along a trajectory. |
| theorem3b_kmedians_lp_dual | A feasible dual certificate lower-bounds the integer action-set objective. A weighted threshold attains the separate weighted-tail optimum. | Finite LP strong duality for the fractional relaxation and its derivation from Bellman losses. |
| theorem3a_fano_ba_chains | Information inequalities and explicit admissible channels for both the mutual-information and alphabet-cap comparisons. | Controller- and witness-conditioned formulation, and the scope of the joint infima. |
| theorem3a_incomparability_witness | Uniform four-label MI relaxation and positive Hamming lower bound, and the 1023-label spiked example in the other direction. | A balanced two-code partition makes the actual alphabet-capped Fano expression zero on the uniform example. |
| theorem3c_uniform_and_exogenous_reveal | Uniform and two-tier entropy and tail identities, balanced summary construction, and discounted tail summation. | The recurrent reveal FSC and exact value argument. Fano vanishing is for the all-label witness. |

## Honest Scope Boundaries

1. **Controller and probability semantics.** The kernel statements work with finite functions, matrices, distributions, and real sequences. The manuscript supplies trajectory laws, conditional independence, observation times, admissible controller tables and the bridge to $D_e(B)$. No target assumes the end-to-end POMDP value statement it is used to support.
2. **The coverage conditions matter.** An unavailable budget-feasible support codebook leaves the Hilbert controller bound inapplicable. The explicit grid rate also assumes positive transitions. For the pooled static mode construction, identical operational kernels and identical conditional initial operational laws are needed to justify replacing rewards by a fixed prior average.
3. **Exactness belongs to identified subproblems.** The top-mass error is exact for single-stage classification with a free encoder. The general action-loss LP relaxes an integer selection problem and the integer action set relaxes recursive memory. The active-probe equality holds for $c\ge1+\beta$ and parameter points where lower and upper bounds agree. The noisy quotient formulas evaluate specific controllers. The nondivisible example establishes strict loss on $\mathbb Z_5$, without a classification of all nondivisible cycle sizes.
4. **Fano predictions depend on the witness.** A two-tier law can make the all-label Fano expression vanish while a narrower tail witness gives a positive bound. The manuscript states which witness produces each comparison.
