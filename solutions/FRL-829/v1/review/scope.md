# Formal-to-Informal Correspondence and Scope Audit · FRL-829

This document records the exact formalization scope, compiler replay receipt, and clause-by-clause audit of `lean/Solution.lean` (`1,623` lines, `87,883` bytes, SHA-256 `70e26b72559765a30e38eba4a8fb7fb0accd4fa9f34d02ee9b045af539ad1f15`) and `manuscript.md` against the frozen specification `questions/FRL-829/v1/question.json` (SHA-256 `79baa860dd9a2f99295eb76c1ec5c231ead31e9345870be6eebf724a6d35f504`).

*Human technical review is pending; no priority claim is made.*

---

## Independent Replay and Hygiene Verdict

**PASS (byte-for-byte replay parity with the recorded verification document; hygiene and boundary checks clean; well within the 250 KiB asset size limit).**

- **Toolchain & Libraries:** Pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), platform `macOS arm64`, binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`.
- **Command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (`exit_code = 0`, `stderr = ""`, `231.43 s` CPU time; `802.86 s` wall-clock under heavy unrelated host contention at load average ~32, which caused `compile_file`'s 600 s wall-clock timeout to trigger prior to extending the subprocess timeout).
- **Receipt parity:** The canonical JSON emitted by `publication.certificates.document` (SHA-256 `0d935bb952714364d045427e0932d4fb567d5f950b903c3f327f33a23fe5de7e`) agrees **byte for byte** with the prior compilation receipt across every field (`source_sha256`, `command`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`, and pinned package revisions).
- **Target ordering:** All `16` declarations match the `16` `example` / `#print axioms` checks at lines 1592–1623 of `Solution.lean` in exact source order.
- **Axioms:** Exclusively `["propext", "Classical.choice", "Quot.sound"]` across all `16` certified declarations.
- **Hygiene & asset bounds:**
  - Zero `set_option` directives (zero `maxHeartbeats` overrides).
  - Zero occurrences of disallowed proof escapes (`sorry`, `admit`, `unsafe`, `axiom` declarations, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, `csimp`).
  - `Solution.lean` is `87,883` bytes (`<= 256,000`), passing `quality.boundary.check_content` cleanly alongside all editorial files.

---

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Analytical counterpart in `manuscript.md` | Audit verdict |
| --- | --- | --- | --- |
| **Setup:** $K$-step semi-gradient TD $\theta_{t+1} = w_{t,K}$, $w_{t,k+1} = w_{t,k} - \alpha\nabla_w H(\theta_t, w_{t,k})$ from $w_{t,0} = \theta_t$; $H(\theta, w)$ $F_w$-strongly convex and $L$-smooth in $w$, $F_\theta$-Lipschitz gradient in $\theta$, $\kappa = F_w/L$, $\eta = F_\theta/F_w < 1$, $\sigma_K = \sqrt{(1-\kappa)^K(1-\eta^2)+\eta^2}$. | `gdStep` (line 499), `gdIter` (line 504), `tau` (line 509), with Fréchet gradient coupling `HasFDerivAt (H θ) (innerSL ℝ (gradW θ z)) z`, strong convexity, $L$-smoothness, and $F_\theta$-Lipschitz target sensitivity in arbitrary real inner product space `E`. | Section 1.1–1.2 (exact match, plus two minor source precision notes on $F_\theta = \|M_\theta\|_2$ and the 1D inequality direction). | **Exact zero-vacuity match (Lean-checked).** |
| **Open Question I:** Whenever $\eta = F_\theta / F_w < 1$, does vanilla semi-gradient TD monotonically decrease $\|\nabla_w H(\theta_t, \theta_t)\|$ at every step? | `descent_lemma`, `baillon_haddad`, `nesterov_cocoercivity`, `lemma1_grad_contraction`, `theorem1a_alg1_residual_descent` ($K = \infty$, rate $\eta$), `theorem1b_alg2_residual_descent` (all $K \ge 1$, all $\alpha \in (0, \frac{2}{L + F_\theta})$, rate $\tau_K(\alpha) < 1$), `theorem1b_strict_tightening_prop5` ($\sigma_K^2 - \tau_K(1/L)^2 = (1-\kappa)^K(1-(1-\kappa)^K)(1-\eta)^2 > 0$), `theorem1c_param_contraction`, `prop1_similarity_cancellation`, and exact rational boundary witnesses `theorem2_stepsize_blowup_witness`, `theorem3b_onpolicy_k2_kinf_mspbe_witness`, `theorem3c_offpolicy_tabular_witness`. | Section 2 (Lemma 1, Theorem 1(a)–(d), Proposition 1, Theorems 2–3). Also proves Theorem 1(d) attainment, general 3-state Theorem 2, and Theorem 3(a) on-policy $K=1$ energy bound analytically. | **Completely resolved & Lean-checked in full nonlinear Hilbert-space generality.** |
| **Open Question II:** Multi-dimensional condition on feature matrix $\Phi$ and off-policy sampling distribution $D$ ensuring $\eta < 1$ (and systematic identification of $D$). | `theorem5c_excessive_polytope` (general $n$-state $\gamma^2$-excessive emphatic polytope strict $D$-norm contraction), `theorem5c_numerical_radius_vs_opnorm_witness` (exact $2 \times 2$ separation $w_{\mathbb{R}} = \frac{1+\sqrt{5}}{4} < 1 < \frac{\sqrt{5}}{2} = \|\gamma P\|_D$ for $d = 1$ vs. $d \ge 2$), and `theorem5d_dspec_nonconvex_witness` + `schur_cohn_2x2_roots_lt_one` (3-state rational Schur–Cohn proof that $\mathcal{D}_{\mathrm{spec}}(\Phi)$ is non-convex). | Section 3 (Theorems 4, 5, 6): basis-whitening optimality $\inf_{T \in \mathrm{GL}(d)}\eta(\Phi T, D) = \eta_{\mathrm{wh}}(\Phi, D)$, convex spectrahedral LMIs for $\mathcal{D}_{\mathrm{force}}$, $\mathcal{D}_{\mathrm{wh}}$, $\mathcal{D}_{\mathrm{sym}}$, universal $d = 1$ vs. $d \ge 2$ spectrahedra, SVD Bellman-contractive subspace dimension $n_+(P, \gamma, D)$, and $d \ge 2$ distribution-agnostic rigidity. | **Completely characterized analytically; core $n$-state emphatic contraction, $d=1$ vs. $d\ge 2$ separation, and $\mathcal{D}_{\mathrm{spec}}$ non-convexity Lean-checked.** |
| **Open Question III:** Does the $\sigma_K$ contraction extend to stochastic and Markovian $K$-step minibatch updates? | **Not formalized.** | **Not addressed (explicitly out of scope).** | **Open / out of scope.** All results in this submission analyze deterministic (population-gradient) updates. |
| **Open Question IV:** Can $F_w$-strong convexity be replaced by non-convex PL or neural conditions to prove convergence of Deep TD? | **Not formalized in `Solution.lean`.** | Section 4 (Theorem 7): affirmative under non-convex $\mu$-PL ($\eta_{\mathrm{PL}} = F_\theta/\mu < 1$) for $K = \infty$ (nearest minimizer / gradient flow) and finite-$K$ target-network TD ($K > K_0$ via discrete KL telescoping), contrasted with explicit 1D smooth non-convex $\mu$-PL failure at $K = 1, \alpha = 1/L$ across all $\eta_{\mathrm{PL}} \in [0, 1)$. | **Resolved analytically under $\mu$-PL (not yet Lean-formalized; verifying $\mu$-PL globally for specific neural architectures remains separate).** |

---

## Certified Declarations (`lean/Solution.lean`, Exact Source Order)

| # | Lean Declaration (`H20_09.*`) | Target Prop (`H20_09.*`) | Mathematical Content Verified |
| --- | --- | --- | --- |
| 1 | `descent_lemma` | `descent_lemma_stmt` | First-principles $L$-smooth Descent Lemma in any real inner product space `E`. |
| 2 | `baillon_haddad` | `baillon_haddad_stmt` | First-principles Baillon–Haddad co-coercivity theorem for convex smooth functions in `E`. |
| 3 | `nesterov_cocoercivity` | `nesterov_cocoercivity_stmt` | First-principles Nesterov Theorem 2.1.12 co-coercivity for $F_w$-strongly convex $L$-smooth functions (`0 < F_w ≤ L`, including `F_w = L`). |
| 4 | `lemma1_grad_contraction_of_cocoercive` | `lemma1_grad_contraction_of_cocoercive_stmt` | Lemma 1 (co-coercivity form): $\lVert g(x - \alpha g(x))\rVert \le \max(\lvert 1-\alpha F_w\rvert, \lvert 1-\alpha L\rvert)\lVert g(x)\rVert$ for all $\alpha > 0$. |
| 5 | `lemma1_grad_contraction` | `lemma1_grad_contraction_stmt` | Lemma 1 (end-to-end strongly convex smooth form in `E`). |
| 6 | `theorem1a_alg1_residual_descent` | `theorem1a_alg1_residual_descent_stmt` | Theorem 1(a) (Open Q I, $K = \infty$): exact update $\nabla_w H(\theta_t, \theta_{t+1}) = 0$ contracts residual at rate $\eta = F_\theta/F_w < 1$ without $L$-smoothness. |
| 7 | `theorem1b_alg2_residual_descent` | `theorem1b_alg2_residual_descent_stmt` | **Main theorem** — Theorem 1(b) (Open Q I, $K \ge 1$): unconditional monotonic Euclidean residual contraction at sharp rate $\tau_K(\alpha) < 1$ for all $K \ge 1$ and $\alpha \in (0, \frac{2}{L + F_\theta})$. |
| 8 | `theorem1b_strict_tightening_prop5` | `theorem1b_strict_tightening_prop5_stmt` | Exact squared gap $\sigma_K^2 - \tau_K(1/L)^2 = (1-\kappa)^K(1-(1-\kappa)^K)(1-\eta)^2$ and strict inequality $\tau_K(1/L) < \sigma_K < 1$. |
| 9 | `theorem1c_param_contraction` | `theorem1c_param_contraction_stmt` | Theorem 1(c): sharpened parameter-distance contraction $\lVert \theta_{t+1} - \theta^\star\rVert \le \tau_K(\alpha)\lVert \theta_t - \theta^\star\rVert$. |
| 10 | `prop1_similarity_cancellation` | `prop1_similarity_cancellation_stmt` | Proposition 1: exact non-normal similarity cancellation $(A - B)M_K(A - B)^{-1} = P_\alpha^K + BA^{-1}(I - P_\alpha^K)$ for all $n, K$. |
| 11 | `theorem2_stepsize_blowup_witness` | `theorem2_stepsize_blowup_witness_stmt` | Theorem 2 witness: 2-state on-policy MRP ($F_w = L = 1, F_\theta = 1/2$) with $R_1(4/3) = -1$ and $R_1(3/2) = -5/4$. |
| 12 | `theorem3b_onpolicy_k2_kinf_mspbe_witness` | `theorem3b_onpolicy_k2_kinf_mspbe_witness_stmt` | Theorem 3(b) witnesses: on-policy $K = 2$ Euclidean ratio $50519781/50500000 > 1$, $K = \infty$ Euclidean ratio $81$ vs. exact $(9/10)^2$ MSPBE contraction, and $K = 1$ MSPBE ratio $161749/142500 > 1$. |
| 13 | `theorem3c_offpolicy_tabular_witness` | `theorem3c_offpolicy_tabular_witness_stmt` | Theorem 3(c) witness: convergent off-policy tabular 2-state MRP with exact powers of $M_w^{-1}M_\theta$ ($\rho = 4/5$) and $R_1$ ($\rho = 44/45$) yet Euclidean ratio $3232/2025 > 1$. |
| 14 | `theorem5c_numerical_radius_vs_opnorm_witness` | `theorem5c_numerical_radius_vs_opnorm_witness_stmt` | Theorem 5(c) $d = 1$ vs. $d \ge 2$ witness: exact $w_{\mathbb{R}}(T) = (1+\sqrt{5})/4 < 1 < \sqrt{5}/2 = \lVert \gamma P\rVert_D$ with both upper bounds and attainment certified. |
| 15 | `theorem5c_excessive_polytope` | `theorem5c_excessive_polytope_stmt` | Theorem 5(c)(3): general $n$-state $\gamma^2$-excessive emphatic polytope strict $D$-norm contraction $\lVert \gamma P v\rVert_D^2 < \lVert v\rVert_D^2$. |
| 16 | `theorem5d_dspec_nonconvex_witness` | `theorem5d_dspec_nonconvex_witness_stmt` | Theorem 5(d): 3-state rational non-convexity of $\mathcal{D}_{\mathrm{spec}}(\Phi)$ certified via exact Schur–Cohn complex-root lemma (`schur_cohn_2x2_roots_lt_one`) and explicit unstable real eigenvalue $> 1$ at the midpoint. |

---

## Honest Scope Boundaries and Formalization Notes

1. **Deterministic scope (Open Question III excluded):** Neither `Solution.lean` nor `manuscript.md` settles Open Question III of Asadi et al. (stochastic and Markovian $K$-step minibatch noise). That clause of `FRL-829` remains open.
2. **Boundary between Lean-checked and analytically proved results:**
   - **Lean-checked:** All of Open Question I in full nonlinear real-Hilbert-space generality (Theorems 1(a)–(c), Lemma 1, first-principles co-coercivity, Proposition 1, and exact rational witnesses for Theorems 2, 3(b), 3(c)), plus three key Open Question II theorems/witnesses (general $n$-state $\gamma^2$-excessive polytope contraction, $d = 1$ vs. $d \ge 2$ numerical-radius separation, and 3-state Schur–Cohn non-convexity of $\mathcal{D}_{\mathrm{spec}}(\Phi)$).
   - **Analytical manuscript only (`manuscript.md`):** Theorem 1(d) linear-TD attainment, general 3-state Theorem 2, Theorem 3(a) on-policy $K = 1$ energy bound, Theorem 4 (whitening optimality), Theorem 5(a)–(b) and converse of 5(c)(1–2) (Schur-complement LMI equivalences and top-singular-pair construction), Theorem 6 (SVD subspace dimension $n_+$ and $d \ge 2$ distribution-agnostic rigidity), and Theorem 7 (Open Question IV: non-convex $\mu$-PL $K = \infty$ and target-network $K > K_0$ stabilization plus $K = 1$ failure witness).
3. **Non-convex $\mu$-PL vs. specific neural architectures:** Theorem 7 relaxes $F_w$-strong convexity to the non-convex $\mu$-PL inequality, allowing non-convex losses and non-singleton minimizer manifolds. Proving that a particular finite-width deep neural network architecture satisfies $\mu$-PL globally along TD trajectories remains a separate architectural question.
4. **Zero-vacuity verification of `Solution.lean`:** Every Hilbert-space theorem binds `gradW` to `H` via Mathlib's `HasFDerivAt (H θ) (innerSL ℝ (gradW θ z)) z`; `gdIter` iterates the exact $K$-step semi-gradient map from $w_{t,0} = \theta_t$; `schur_cohn_2x2_roots_lt_one` proves `‖μ‖ < 1` over all `μ : ℂ`; and all matrix-inverse witnesses prove `A * A⁻¹ = 1` explicitly.
5. **External review status:** Human technical review is pending; no priority claim is made.
