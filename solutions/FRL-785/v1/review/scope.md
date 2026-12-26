# Formal-to-Informal Correspondence and Scope Audit · FRL-785

This document compares the frozen specification, SHA-256 **7d72d98e91ebf97160868c04999fc6ddeb55f4b64e4e3323e717aa7b8303ca2d**, with the manuscript and the twelve public targets in **H16_10**. The audited Lean source is **173,130 bytes**, SHA-256 **9baf71d66d8a96891e7e76c9b3ad4834d88483ab44e5eb4bda9f81218b280aee**.

*Human technical review is pending. No priority claim is made.*

---

## Independent Replay and Hygiene Verdict

The mathematical scope audit supports the explicit separation families, obstructions, and fixed-controller characterization in the manuscript. The Lean source ends with twelve statement-ascription checks and twelve axiom-report directives. The referee inspected the statements independently of the numerical suite. The kernel replay receipt governs compilation, toolchain identity, and axiom conclusions.

The six numerical suites were replayed on macOS arm64 under Python 3.12.13 and NumPy 2.5.1 from an unchanged copy of the verifier, SHA-256 **00c2f3a9e1d8c75e8249efcf62614816a11e6bc2ed3ad3376f78297dd19bac6d**. All assertions passed. These are float64 finite-matrix checks with a threshold tolerance and a guard near $2^{48}$. They supply reproducible examples. In particular, a large output close to the exponent guard does not establish the exact integer median.

---

## Clause-by-Clause Correspondence Against question.json

| Frozen clause | Established result | Audit verdict |
| --- | --- | --- |
| Finite tabular MDP and off-policy primitive values | The controller selects among primitive actions and available options, and executes a primitive Markov policy during a call. Intra-option credit tracks the executed primitive samples. Section 2.4 gives an ε-greedy sampling comparison whose exploitation uses a primitive Q table. | Matched as a visitation theorem with precomputed options. |
| Covering length defined by a marginal half-probability threshold | Section 1 defines the frozen marginal event with worst-case decision-state start. The original Liu–Brunskill joint event is also treated, with explicit decision-block and primitive-clock conversions. | The metrics have the same polynomial versus superpolynomial classification for the proved families. They can have different finite values. |
| A small set of broad SR or Laplacian eigenoptions collapses an exponential primitive baseline | A two-action birth–death witness has two options from the signed leading right-SR mode, an exponential primitive baseline, and $O(S)$ marginal primitive coverage. The SR and task discounts are distinct from the option-policy discount, which can depend on the chain. | Constructive class, for the right-SR definition and intra-option credit. |
| Point-initiation covering options fail in the same setting | The first bidirectional point pair on the center path starts at the combinatorial Fiedler extrema. On a path with $r$ wells **every** set of options with initiation union smaller than $r$ leaves a well uncovered. | Matched as a separation on specified MDP families. |
| Characterize spectral and initiation-set conditions | Section 3.1 gives an equivalence via avoidance spectral radii for fixed precomputed options under a stationary controller, and Sections 3–4 give sufficient tests and counterexamples. The multiwell and comb thresholds are statements of optimal attainable budgets on those families. | Exact for the fixed controller with the stated clock hypotheses. A general classification from the unaugmented eigenspectrum remains open here. |
| Polynomial PAC relevance | Repeated decision blocks give simultaneous visit counts and support primitive empirical planning with explicit cost conditions. | Sampling and empirical-planning guarantee. The fixed-step-size adaptive learner in Fig. 9 has no general convergence rate here. |
| Graph-cover, point-shortcut optimization, and termination-count exclusions | The comparisons use action-level credited visits on executed option trajectories. Graph-state cover time appears only for the literature comparison. | Boundary respected. |

---

## Audited Lean Declarations (12 Declarations, Namespace H16_10)

| Declaration | Asserted mathematical content | Process argument in the manuscript |
| --- | --- | --- |
| **lemma1_clock_equivalence** | Marginal clock inequalities from supplied finiteness, submultiplicativity and coupling/tail bounds. The expectation-to-median component is stated for its decision survival family. | Establishes block conditioning and duration coupling, treats either physical clock, and adds the joint-event conversion. |
| **lemma2_bd_intertwining** | Difference operator intertwines the finite birth–death matrix and a tridiagonal edge operator, with kernel characterization. | Identifies the lowest edge eigenvalue with the leading nonconstant transition mode. |
| **lemma2_sr_monotonicity** | Positive detailed-balance weights. A real strictly increasing transition eigenvector, its resolvent mapping given an inverse, monotonicity of the scalar mapping, and strict monotonicity up to sign for a nonconstant eigenvector at the constructed eigenvalue. | Gives the full second-eigenvalue ordering and the discounted stopping-policy construction. |
| **theorem1a_center_attractor** | Concrete birth–death eigenmode, ratio and harmonic bounds, survival-based lower-bound transfer, median bound $16$ from uniform two-decision survival at most $11/12$ and three applications of the survival squaring inequality, and extrema of the specified cosine function. | Implements the two-action process and proves $\Theta(\rho^m)$ for the primitive baseline, the two-decision bound for the sweeps, and the point-option lower bound. The original mean bound was discarded after a counterexample in review. |
| **theorem1b_sawtooth_separation** | Concrete monotone eigenmode, disjoint well interiors and a center in a well that misses the initiation union when $k<r$; median lower bound conditional on a survival estimate. | Supplies the survival estimate from the untouched excursion law and the constructive sweep upper bound. |
| **theorem2a_literal_sufficient** | Path likelihood arithmetic, conversion from a supplied survival tail to a covering bound, and logarithmic-radius inequality. | Supplies the call-and-return trial and expected cost derivation. |
| **theorem2b_interruptible_and_scaled** | Interruption retention, target selection and scaled weight arithmetic. | Supplies reachability, conditional trials, and the primitive-time budget. |
| **corollary2c_azuma_hoeffding_pac** | Bernoulli Hoeffding MGF inequality and deterministic implications between the scalar MGF and failure bounds. | Supplies the conditional MGF iteration, visit-count union bound, primitive duration and learning interpretation. |
| **theorem3a_teleportation_barrier** | Matrix distance-stratum bound and conditional median transfer, plus scalar arithmetic for the three-action path. | Verifies those matrix premises for actual option sampling and proves the two path comparisons. |
| **theorem3b_decoy_flower_lock_constancy** | Constancy given the SR and combinatorial Laplacian lock-row identities, antisymmetric petal row identities, Bellman continuation-versus-reset comparison, and a distance-stratum survival transfer. | Supplies spectral ordering, the dimension count, option process and the consecutive advancing-draw bound. |
| **theorem3c_comb_termination_dichotomy** | Untouched arm, hard-proper deterministic iterate obstruction on an initiation state, conditional survival transfer, and upper-bound arithmetic. | Extends the cycle argument to reachable active states, constructs the excursion bound and the tip-targeting policies. |
| **theorem4a_initiation_phase_transition** | Center-set cardinality, untouched well and conditional survival-median implications. | Supplies the center-only sweep trials and their primitive-time bound, without needing the formal tail constant. |

---

## Honest Scope Boundaries

The Lean statements take survival families or row equations as explicit mathematical data. They do not define a full option-enabled MDP probability space or instantiate all process hypotheses. In particular, the principal separation uses a manuscript proof for the optimal stopping policy, excursion probabilities, retry costs, and availability of the point options. The conditional target assertions are usable as algebraic lemmas under their named premises. The manuscript separately proves the avoided-process estimates it uses.

The main theorem uses right SR eigenvectors on a reversible weighted path. The decoy example uses ordinary right eigenvectors and the combinatorial Laplacian. Bespoke weighted exploration, SR singular vectors, learned start sets and adaptive option discovery are separate variants. The positive construction counts primitive actions during the options; the interruption and scaled-weight bounds also state exactly when decision-only credit suffices.
