# Formal-to-Informal Correspondence and Scope Audit · FRL-080

This document records the exact formalization scope and clause-by-clause audit of `Solution.lean` (`17,493` lines, `1,051,198` bytes, SHA-256 `66abac8f6b0cdd7af260c31d8e6d8ace31ed531329ec2287c60359b132b3c6d3`) against the frozen specification `questions/FRL-080/v1/question.json` (SHA-256 `c55e3ac618e0dec1fc962762bcd1ea596f9b5a479cb0395aa949457a640faa0c`).

*Human technical review is pending; no priority claim is made.*

---

## Independent Replay and Hygiene Verdict

**PASS (byte-for-byte replay parity with `verification.json`; hygiene and boundary checks clean; release size pin noted).**

- **Replay API:** Independent call to `publication.certificates.compile_file` and `publication.certificates.document` on `Solution.lean` and `targets.json`.
- **Toolchain & Libraries:** Pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), platform `macOS arm64`, binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`.
- **Command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (elapsed `214.12 s`, `exit_code = 0`, `stderr = ""`).
- **Receipt parity:** `audit_replay.json` agrees **byte for byte** with `verification.json` across every field (`source_sha256`, `command`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`, and pinned revisions; `diff_keys = []`).
- **Target ordering:** All `42` declarations in `targets.json` match the `42` `example` / `#print axioms` checks at lines 17410–17493 of `Solution.lean` in exact source order.
- **Axioms:** Exclusively `["propext", "Classical.choice", "Quot.sound"]` across all `42` certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 51); zero other `set_option` directives (zero `maxHeartbeats` overrides).
  - Zero `/-` / `-/` block comments (`--` line comments only).
  - Zero occurrences of disallowed tokens (`sorry`, `admit`, `unsafe`, `axiom`, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, `csimp`) outside comments; `#` occurs exclusively in the `42` terminal `#print axioms` directives.
  - Zero `_stage/*.olean` leftovers.
  - **Release pin note:** `Solution.lean` is `1,051,198` bytes (`> 256,000`-byte default asset cap), so public release requires pinning `(1051198, "66abac8f6b0cdd7af260c31d8e6d8ace31ed531329ec2287c60359b132b3c6d3")` in `quality/boundary.py` (`ANTIGRAVITY2_PROOFS`).

---

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Finite-dimensional $\mathbb{R}^d$, contractive stationary mean $T$ in some norm $\|\cdot\|_c$ with fixed point $\theta^*$, one-sided directional derivative $H$ at $\theta^*$ | `Vec d := EuclideanSpace ℝ (Fin d)`, `EquivNorm (Vec d)` (line 479), `PosHomContractive H` (line 646), `directionalExt`, and `lemma1_1_directional_properties` (line 706) proving directional limit and positive homogeneity + global $\gamma$-contractivity of $H$. | **Exact match.** |
| Possibly singular long-run noise covariance $\Sigma_h \succeq 0$ | `IsSymmPSD Sig` (symmetric positive semidefinite matrix, allowing arbitrary rank / singularity) is used throughout all general theorems (`prop1_5_realizability`, `lemma3_1_*`, `lemma3_2_*`, `theorem3_5_*`, `theorem4_1_*`, `prop4_2_*`, `corollary4_3_*`, `prop4_4_*`, `prop5_3_*`). `IsSymmPD Sig` is used only where positive definiteness is mathematically required (Fokker–Planck uniqueness, Gaussian/Helmholtz densities). | **Exact match.** |
| Prelimit-to-SDE identification of $\lim_{\alpha \downarrow 0} (\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha} = m(H, \Sigma_h)$ and realizability | `lemma1_2_pathwise_contraction`, `lemma1_2_ou_comparison`, `theorem1_4_coupling_induction`, `theorem1_4_dct_drift_error`, `prop1_5_realizability`, `theorem1_4_scaling_bias`, and `theorem1_4_basis_change_bias` formalize the deterministic ODE contraction, coupling induction, DCT drift error, finite-state i.i.d. realizability converse, and scaling/basis-change mean identities. The stationary SDE law $\pi_{H,\Sigma_h}$ and its Basic Adjoint / support / equivariance / linear-semigroup properties are parameterized cleanly by the typed structure `SteadyStateSDE` (line 1643); see Scope Boundaries below. | **Exact match within explicitly documented SDE/prelimit interface.** |
| Checkable structural necessary conditions on $(H, \Sigma_h)$ in the nonlinear $H$ regime | `V_inv` (proved equal to the finite $d$-step stabilization `reachableStep H Sig d`), `K_inv`, `kalmanSubspace`, `C_var`, `W_lin`, `IsCongruentSubspace`, `QuotientFixedByAut`, `M_adm`, and `theorem3_5_universal_necessary` prove **(N1)**, **(N2)**, and **(N3)**; `prop3_6_sep1`–`prop3_6_sep6` separate every level. | **Exact match.** |
| Exact necessary-and-sufficient characterizations in 1D, one-sided dominated $H$, asynchronous Q-learning, reversible/Helmholtz, and feedforward regimes | `theorem2_1_dim1_formula`, `theorem2_1_dim1_iff`, `theorem4_1_one_sided_domination_iff`, `prop4_2_finite_basis_check`, `AsyncQLearningData.corollary4_3_qlearning_iff`, `AsyncQLearningData.corollary4_3_qlearning_nonneg_bias`, `prop4_4_dual_subdiff_sufficient`, `lemma5_1_reversible_potential`, `theorem5_2_helmholtz_polar_formula`, `theorem5_2_helmholtz_iff`, and `prop5_3_feedforward_formula`. | **Exact match.** |
| Global-cancellation no-go obstructions in $d \ge 2$ | `theorem6_1a_zero_bias_curve` + `theorem6_1a_zero_bias_sde`, `theorem6_1b_open_cap_nonlocal` + `theorem6_1b_open_cap_sde`, `theorem6_1c_feedforward_algebraic_curve`, `theorem6_1d_gaussian_asymmetric_d_ge_3`, `prop3_4_existence_large_P`, `theorem6_1e_zero_gauss_nonzero_bias`, and `theorem6_1e_nonzero_gauss_zero_bias`. | **Exact match (with minor regularity/edge-case notes below).** |

---

## Certified Targets (`targets.json`, Exact Source Order — 42/42)

All declarations live in namespace `FrontierRL.SqrtBias080` and are verified against their matching `*_spec` declarations in exact source order:

| # | Lean Declaration (`FrontierRL.SqrtBias080.*`) | Manuscript Result | Mathematical Content Verified |
| --- | --- | --- | --- |
| 1 | `lemma1_1_directional_properties` | Lemma 1.1 | Directional limit of $T$ along all $y \in \mathbb{R}^d$ and `PosHomContractive` for `directionalExt G`. |
| 2 | `lemma1_2_pathwise_contraction` | Lemma 1.2(2) | Pathwise exponential contraction $\|Y_t - Y'_t\|_c \le e^{-(1-\gamma)t}\|Y_0 - Y'_0\|_c$ via Dini monotonicity. |
| 3 | `lemma1_2_ou_comparison` | Lemma 1.2(3) | Pathwise Ornstein–Uhlenbeck comparison bound for $\Delta_t = Y_t^0 - O_t$. |
| 4 | `theorem1_4_coupling_induction` | Theorem 1.4(1) | Coupling recurrence $D_{k+1} \le (1 - (1-\gamma)\alpha) D_k + \alpha a + b \implies D_k \le \frac{a}{1-\gamma} + \frac{b}{(1-\gamma)\alpha}$. |
| 5 | `theorem1_4_dct_drift_error` | Theorem 1.4(1) | Dominated Convergence limit $\int \|\Delta_\alpha(y)\|_c^2\,d\pi \to 0$ as $\alpha \downarrow 0$. |
| 6 | `prop1_5_realizability` | Proposition 1.5 | Finite $2d$-state i.i.d. SA construction realizing arbitrary `(H, Sig)` with exact mean, covariance, Lipschitz/boundedness, directional derivative, and contraction. |
| 7 | `theorem1_4_scaling_bias` | Theorem 1.4(3) | Scaling identity $m(H, \lambda \Sigma_h) = \sqrt{\lambda}\, m(H, \Sigma_h)$ given the pushforward law identity. |
| 8 | `theorem1_4_basis_change_bias` | Theorem 1.4(3) | Linear basis-change identity $m(H^P, \Sigma_h^P) = P\, m(H, \Sigma_h)$ given the pushforward law identity. |
| 9 | `theorem2_1_dim1_formula` | Theorem 2.1(1) | Exact 1D formula $m(H, \sigma^2) = \frac{\sigma}{\sqrt{\pi}}((1 - a_+)^{-1/2} - (1 - a_-)^{-1/2})$ for all $\sigma \ge 0$. |
| 10 | `theorem2_1_dim1_iff` | Theorem 2.1(2) | Exact 1D IFF: for $a_+ \neq a_-$, $m(H, \sigma^2) \neq 0 \iff \sigma^2 > 0$. |
| 11 | `lemma3_1_support_in_Kinv` | Lemma 3.1(1) | $\pi(K_{\mathrm{inv}}^c) = 0$, $\operatorname{supp}(\pi) \subseteq K_{\mathrm{inv}}$, and $m(H, \Sigma_h) \in K_{\mathrm{inv}}$. |
| 12 | `lemma3_1_linearity_on_support_iff` | Lemma 3.1(2) | Linearity on $V_{\mathrm{inv}}$ iff a.s. linearity on $\operatorname{supp}(\pi)$, forcing $\operatorname{supp}(\pi) = K_{\mathrm{inv}} = V_{\mathrm{inv}} = \mathcal{K}(A, \operatorname{im}(\Sigma_h))$ and $m = 0$. |
| 13 | `lemma3_2_mean_in_M_adm` | Lemma 3.2 | Universal admissible-mean inclusion $m(H, \Sigma_h) \in \mathcal{M}_{\mathrm{adm}}(H, \Sigma_h)$. |
| 14 | `prop3_4_gaussian_iff` | Proposition 3.4(1) | Homogeneity-splitting IFF: $\pi = \mathcal{N}(0, P)$ iff $y^\top P^{-1} R_P(y) = 0$ everywhere and $D = 0$ a.e. |
| 15 | `prop3_4_dim1_linear` | Proposition 3.4(2) ($d=1$) | In $d = 1$, $y^\top P^{-1} R_P(y) = 0$ forces $H(y) = A_P y$ linear. |
| 16 | `prop3_4_dim2_linear` | Proposition 3.4(2) ($d=2$) | In $d = 2$, radial orthogonality and vanishing angular derivative force $R$ linear skew-symmetric. |
| 17 | `prop3_4_impossibility_small_P` | Proposition 3.4(2) ($P \preceq \frac{1}{4}\Sigma_h$) | Impossibility of any $\gamma$-contractive $H$ satisfying $y^\top P^{-1} R_P(y) = 0$ when $P \preceq \frac{1}{4}\Sigma_h$. |
| 18 | `theorem3_5_universal_necessary` | Theorem 3.5 | Universal checkable necessary conditions **(N1)**, **(N2)** (including non-oddness and $W_{\mathrm{lin}} \neq \{0\}$), and **(N3)**. |
| 19 | `prop3_6_sep1` | Proposition 3.6(1) | Nonlinear $H$, $\Sigma_h \neq 0$, linear ($0$) on $V_{\mathrm{inv}}$. |
| 20 | `prop3_6_sep2` | Proposition 3.6(2) | Nonlinear contractive odd $H$ in $d = 2$. |
| 21 | `prop3_6_sep3` | Proposition 3.6(3) | Non-odd $C_3$-equivariant contractive $H$ in $d = 2$ with $m = 0$. |
| 22 | `prop3_6_sep4` | Proposition 3.6(4) | Non-odd contractive $H$ in $d = 2$ with $\operatorname{Fix}(\operatorname{Aut}) \cap W_{\mathrm{lin}} = \{0\}$ and $m = 0$. |
| 23 | `prop3_6_sep5` | Proposition 3.6(5) | 3D contractive $H$ with quotient $C_3$-symmetry on $U = \operatorname{span}\{e_3\}$ forcing $m = 0$. |
| 24 | `theorem4_1_one_sided_domination_iff` | Theorem 4.1 | Exact IFF under one-sided domination (4.1) for arbitrary PSD $\Sigma_h$: $m \neq 0 \iff H|_{V_{\mathrm{inv}}}$ nonlinear $\iff \exists y \in \mathcal{K}(A, \operatorname{im}(\Sigma_h)),\, H(y) \neq Ay$. |
| 25 | `prop4_2_finite_basis_check` | Proposition 4.2 | Finite basis test on any spanning set $\{b_1, \dots, b_r\}$ of $\mathcal{K}(A, \operatorname{im}(\Sigma_h))$ under subadditivity. |
| 26 | `AsyncQLearningData.corollary4_3_qlearning_iff` | Corollary 4.3(1) | Exact IFF for asynchronous tabular Q-learning with arbitrary PSD $\Sigma_Q$: $m \neq 0 \iff \exists s, a_1, a_2 \in A^*(s),\; e_{s,a_1} - e_{s,a_2} \notin \mathcal{K}(L_{\pi_0}, \operatorname{im}(\Sigma_Q))^\perp$. |
| 27 | `AsyncQLearningData.corollary4_3_qlearning_nonneg_bias` | Corollary 4.3(2) | Entrywise maximization-bias sign guarantee $c_Q \ge 0$ via Neumann series. |
| 28 | `prop4_4_dual_subdiff_sufficient` | Proposition 4.4 | Basis-invariant singular-noise sufficient condition via dual $K_{\mathrm{inv}}$-sub/supergradients. |
| 29 | `lemma5_1_reversible_potential` | Lemma 5.1 | Uniqueness $U(y) = \frac{1}{2} y^\top \Sigma_h^{-1}(y - H(y))$, degree-2 homogeneity, and strict quadratic lower bound $U(y) \ge c_U \|y\|^2$. |
| 30 | `theorem5_2_helmholtz_polar_formula` | Theorem 5.2(1)–(2) | Gibbs density $p(y) = Z^{-1} e^{-2U(y)}$ and exact spherical Gamma-ratio bias formula (5.3). |
| 31 | `theorem5_2_helmholtz_iff` | Theorem 5.2(2) | Exact Helmholtz IFF: $m \neq 0 \iff \int_{\mathbb{S}^{d-1}} \omega\,\tilde\psi(\omega)^{-(d+1)/2}\,d\sigma \neq 0$. |
| 32 | `prop5_3_feedforward_formula` | Proposition 5.3 | Invertibility of $I - A_1, I - A_2$, zero top-block bias, and exact lower-block formula $(I - A_2)^{-1}\mathbb{E}[\phi(Y_{\infty,1})]$. |
| 33 | `theorem6_1c_feedforward_algebraic_curve` | Theorem 6.1(c) | Explicit 3D feedforward formula (6.2), algebraic zero-bias curve, **(N1)**, $e_3 \in \mathcal{M}_{\mathrm{adm}}$, and failure of Gaussian-(N3). |
| 34 | `theorem6_1d_gaussian_asymmetric_d_ge_3` | Theorem 6.1(d) | In every $d \ge 3$, asymmetric nonlinear contraction with $\operatorname{Aut} = \{I_d\}$, $W_{\mathrm{lin}} = \mathbb{R}^d$, $\mathcal{Q} = \{\{0\}, \mathbb{R}^d\}$, $C_{\mathrm{var}} = \mathcal{M}_{\mathrm{adm}} = \mathbb{R}^d$, yet exact steady state $\mathcal{N}(0, \frac{1}{2}I_d)$ and $m = 0$. |
| 35 | `prop3_6_sep6` | Proposition 3.6(6) | Strict separation of Gaussian-(N3) from **(N1)** + full **(N2)** in every $d \ge 3$. |
| 36 | `prop3_4_existence_large_P` | Proposition 3.4(2) ($P \succ \frac{1}{4}\Sigma_h$) | Existence of asymmetric nonlinear contraction satisfying (3.9) for every $d \ge 3$, $\Sigma_h \succ 0$, and $P \succ \frac{1}{4}\Sigma_h$. |
| 37 | `theorem6_1e_zero_gauss_nonzero_bias` | Theorem 6.1(e)(1) | For every $\varepsilon \in (0, \frac{1}{20}]$, $\mathbb{E}[H(Z)] = 0$ identically while $m_1 > 0, m_2 = 0$. |
| 38 | `theorem6_1e_nonzero_gauss_zero_bias` | Theorem 6.1(e)(2) | For every $\varepsilon \in (0, \frac{1}{20}]$, $m = 0$ identically while $\mathbb{E}[H(Z)]_1 < 0, \mathbb{E}[H(Z)]_2 = 0$. |
| 39 | `theorem6_1a_zero_bias_curve` | Theorem 6.1(a) | Continuous zero-bias curve $c : (0, t_0) \to (0, \infty)^{d+1}$ in every $d \ge 2$ with pairwise distinct weights, $\|c\|_1 < 1$, $F_{6a}(c(t)) = 0$, **(N1)**, $\operatorname{Aut} = \{I_d\}$, $W_{\mathrm{lin}} = \mathbb{R}^d$, $\mathcal{Q} = \{\{0\}, \mathbb{R}^d\}$, $C_{\mathrm{var}} = \mathcal{M}_{\mathrm{adm}} = \mathbb{R}^d$, and non-Gaussian potential. |
| 40 | `theorem6_1a_zero_bias_sde` | Theorem 6.1(a) | SDE bridge: $F_{6a}(c) = 0 \implies m(H_c, I_d) = 0$. |
| 41 | `theorem6_1b_open_cap_nonlocal` | Theorem 6.1(b) | In every $d \ge 2$, for every nonempty open $U \subset \mathbb{S}^{d-1}$ and $\gamma \in (0, 1)$, existence of $\gamma$-contractive $H_1, H_2 \in C^\infty(\mathbb{R}^d \setminus \{0\})$ with reversible potentials agreeing outside $\mathbb{R}_+ U$, nonzero polar bias integral for $U_1$, and zero polar bias integral for $U_2$. |
| 42 | `theorem6_1b_open_cap_sde` | Theorem 6.1(b) | SDE bridge: nonzero polar integral for $U_1$ and zero polar integral for $U_2$ imply $m(H_1, I_d) \neq 0$ and $m(H_2, I_d) = 0$. |

---

## Honest Scope Boundaries and Formalization Notes

1. **Explicit typed SDE/PDE/prelimit interfaces (zero custom axioms):** Mathlib 4.24.0 does not yet provide continuous-time Itô SDE existence/uniqueness, elliptic Schauder Dirichlet regularity (Gilbarg & Trudinger Theorem 6.13), or the prelimit Markovian $W_2$-universality of Zhang & Xie (2026, Propositions 1 & 4). Rather than introducing custom `axiom` declarations, `Solution.lean` abstracts these analytic bridges as explicit typed hypotheses:
   - `SteadyStateSDE H hH Sig hSig` (lines 1643–1676): packages the stationary probability measure `π`, second-moment integrability, first/second-order BAR identities (`bar_first`, `bar_second`, `bar_test`), closed convex cone support (`support_cone`), quotient equivariance (`quotient_equivariance`), and linear-SDE semigroup decomposition (`linear_semigroup`).
   - `FokkerPlanckUnique H hH Sig hSig sde` (lines 1679–1687): packages Lemma 3.3 distributional uniqueness for $\Sigma_h \succ 0$.
   - `GaussianIBP` (line 3882) and `HelmholtzIBP` (line 6389): package the two-step $W^{1,\infty}_{\mathrm{loc}}$ / $C^{1,1}$ integrations by parts for $\mathcal{L}$ against the Gaussian and Gibbs densities (alongside the fundamental lemma of calculus of variations hypothesis `_hfl_zero` in `prop3_4_gaussian_iff_spec` and `theorem3_5_universal_necessary_spec`).
   - `theorem1_4_scaling_bias_spec`, `theorem1_4_basis_change_bias_spec`, and `theorem6_1c_feedforward_algebraic_curve_spec` take the pushforward/marginal law identities (`_hlaw`, `_hgauss1`) as explicit hypotheses.
   Every theorem downstream of these interfaces—including all algebraic, control-theoretic, variational, polar-integral, implicit-function, spectral, and counterexample proofs—is completely proved from Lean's core logic and Mathlib with zero custom axioms.
2. **Regularity nuance in `prop3_4_dim2_linear_spec`:** The Lean spec assumes `HasDerivAt h 0 θ` everywhere on $\mathbb{R}$ ($C^1$ angular profile), whereas `manuscript.md` states the $W^{1,\infty}$ a.e.-zero derivative version (which reduces to constant $h$ by absolute continuity).
3. **Curve regularity in `theorem6_1a_zero_bias_curve_spec`:** The Lean spec proves continuity `ContinuousOn c (Set.Ioo 0 t0)` via Mathlib's strict-derivative Implicit Function Theorem (`HasStrictFDerivAt.implicitFunction`), whereas `manuscript.md` notes real-analyticity via the real-analytic IFT. All algebraic, geometric, symmetry, variational-cone, and non-Gaussianity conclusions of Theorem 6.1(a) are fully machine-checked.
4. **Nonlinearity edge case when $U = \mathbb{S}^{d-1}$ in `theorem6_1b_open_cap_nonlocal_spec`:** The Lean spec proves exact agreement of $H_1, H_2$ outside $\mathbb{R}_+ U$, $C^\infty$ smoothness on $\mathbb{R}^d \setminus \{0\}$, $\gamma$-contractivity, reversible gradient potentials, nonzero polar bias integral for $U_1$ (which automatically forces $H_1$ to be nonlinear), and zero polar bias integral for $U_2$. While $H_2$ is also automatically nonlinear whenever $U$ omits an antipodal pair $\pm \omega^*$ with $\omega_1^* \neq 0$ (and in `manuscript.md` shrinking the $d$ disjoint bump caps ensures an antipodal pair outside $\bigcup_j U_j$ even when $U = \mathbb{S}^{d-1}$), `theorem6_1b_open_cap_nonlocal_spec` does not include a separate explicit nonlinearity conjunct for $H_2$.
5. **Separating examples `prop3_6_sep1`–`prop3_6_sep5`:** The Lean specs verify the concrete operators `sep1_H`–`sep5_H`, their `PosHomContractive` witnesses, and their defining separating properties (`sep1`: global nonlinearity + linearity on $V_{\mathrm{inv}}$; `sep2`: global nonlinearity + oddness; `sep3` & `sep4`: non-oddness + `biasMean = 0`; `sep5`: `biasMean = 0` via quotient $C_3$-symmetry on $U = \operatorname{span}\{e_3\}$). Full auxiliary verifications of $\operatorname{Fix}(\operatorname{Aut})$ and $W_{\mathrm{lin}}$ for `sep3`–`sep5` are detailed in `manuscript.md` (while `prop3_6_sep6` and `theorem6_1d_gaussian_asymmetric_d_ge_3` certify `M_adm = Set.univ`, `Aut = {I_d}`, `W_lin = ⊤`, and `Q = {⊥, ⊤}` in full).
6. **External review status:** Human technical review is pending; no priority claim is made.
