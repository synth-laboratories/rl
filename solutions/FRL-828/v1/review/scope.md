# Verification scope for FRL-828

The contribution addresses fixed-behavior population stability and linear clipped target iteration. The formal evidence is in [Solution.lean](../lean/Solution.lean). The [manuscript](../manuscript.md) gives the model correspondence and the analytic arguments. Human technical review is pending.

| Frozen question | Result and remaining scope |
| --- | --- |
| When does zero ridge suffice for off-policy linear TD and Q-learning? | Exact spectral and semialgebraic criteria for the unconstrained fixed-behavior reduced evaluation ODE and exact fitted evaluation recursion. The finite-ratio criterion is Hurwitz stability of the coupled mean ODE, with specific sharp examples. Fixed-behavior control has a sufficient common quadratic condition and a scalar obstruction. A necessary-and-sufficient condition for general control and the projected stochastic algorithms, including changing behavior, remains unresolved here. |
| Is the clipped projected Bellman fixed point unique and does the algorithm converge almost surely? | General uniqueness fails. A unique-fixed-point example cycles under exact iteration from zero and gives almost-sure nonconvergence with fixed positive step size and fixed inner length. With a contraction, the exact iteration converges geometrically and a continuing stochastic run converges almost surely under the stated increasingly accurate block schedule. The varying-schedule counterexample tracks the cycle on an event of positive probability. |
| Can finite-sample neural DQN use SGD without Bellman completeness or an exact ERM oracle? | The package makes a linear contribution. Prior restricted affirmative neural results and the broader unresolved scope are recorded in the [literature review](literature.md). |

## Formal statements

Declarations use the namespace `H20_08`. The following descriptions follow the statements themselves.

| Declaration | Scope |
| --- | --- |
| `theorem1a_basis_invariance_and_real_crossing` | Matrix identities for the basis transformation and invariant-subspace reduction, and determinant identities for eigenvalues $+1$ and $-1$. |
| `theorem1c_nonnormal_lyapunov_identity` | Lyapunov matrix and quadratic-form identities and strict real-part bound for complex eigenvalues given positive definiteness. |
| `lemma2_1_segment_convex_combination` | Finite positive convex combination of policy derivatives along a Bellman segment. Dissipativity and uniqueness of a control equilibrium under a common quadratic inequality. |
| `witness_1a_eta_zero_fails` | Exact evaluation matrices and strict scalar threshold, a positive pencil root at every positive time-scale ratio, and the positive-cone control coefficients. |
| `witness_1b_polyak_vs_hard_separation` | Exact matrices and disjoint zero-ridge decisions for the scalar reduced and fitted dynamics. |
| `witness_1c_baird_audit` | Kernel vector, real generalized eigenvalue formula, disconnected ridge condition, pencil-root reduction to the cubic and trivial roots, Hurwitz bounds below the critical ratio for nonzero pencil roots, and an imaginary pencil root at the critical ratio. |
| `witness_1d_full_rank_reentrant` | Exact feature determinant, Gram matrix, and formula for the trace and determinant of $M_\eta$, with the exact disconnected ridge condition. |
| `witness_2a_three_fixed_points` | Three distinct fixed points, local affine formulas around them and opposite greedy actions, and the zero-reward spurious fixed point reaching the clipping limit. |
| `witness_2b_unique_fp_attracting_2cycle` | Uniqueness, interior cycle with opposite greedy actions, exact trapping inequalities and multiplier, geometric parity bounds from zero, and strict separation from the fixed point at every positive exact-iteration time. |
| `theorem3a_c_contraction_and_error_bounds` | Weighted $\ell_\infty$ contraction, existence and uniqueness, geometric iteration bounds and an error bound. The $D$-norm branch checks contraction, uniqueness and rate and error bounds conditional on a fixed point. The pointwise supremum-norm residual inequality is also formalized. |
| `theorem3b_krasnoselskii_1d_and_ex41_typo` | Concavity and ratio arguments for scalar uniqueness, a global scalar bound under the negative-slope condition, and the $3\gamma/5$ slope calculation. |
| `witness_2c_error_and_norm_separation` | Realizable two-state Bellman identity and approximation residual at a specific input. Three-state unweighted row-sum obstruction, $D$-norm contraction bound, and weighted $\ell_\infty$ contraction with an attaining vector. |

## Analytic evidence

- The spectral equivalences for the exact dynamics, the general semialgebraic conditions and finite-ratio perturbation argument, the equilibrium existence and decay for the control ODE, and the model correspondence are in the manuscript. The Baird declaration concerns pencil eigenvalues of the mean ODE. The $7\times8$ model has an unidentifiable coefficient direction at zero ridge.
- The complete outer pieces in the multiplicity example, the broader exact-cycle basin, the fixed- and varying-schedule stochastic counterexamples, and the continuing-run almost-sure convergence argument are analytic. The source of the positive stochastic bound is Chen, Clarke and Maguluri's Appendix B.2, Eq. (16), with the sufficient condition $\alpha(t_\alpha+1)\le\lambda(1-\gamma)^2/130$ required here for the underlying Markovian approximation theorem. We do not infer this product bound from the condition on $\alpha$ alone in Theorem 3.1. [Chen, Clarke and Maguluri, arXiv v2](https://arxiv.org/pdf/2203.02628v2)
- General weighted $\ell_p$ contraction, Banach existence for the $D$-norm branch, the ordered extremal iterations, and the stochastic and approximation-domain arguments are analytic extensions of the formal statements. Realizability belongs to the zero-reward maximal-bias example and the positive contraction example, while the cycle example uses nonrealizable positive rewards.
