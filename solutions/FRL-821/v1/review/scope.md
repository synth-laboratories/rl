# Formal-to-Informal Correspondence and Scope Audit · FRL-821

This document records the exact formalization scope and clause-by-clause audit of `Solution.lean` (`2,460` lines, `122,502` bytes, SHA-256 `8dda7bd7081def2cfe03028f810c4e4a9ad9fecbe42365f244824ceff9d7e583`) and `manuscript.md` against the frozen specification `questions/FRL-821/v1/question.json` (SHA-256 `2d4c4104a976d4a1898357a642b419a4f3ba1b548fae334927049b2e9f8252f5`).

*Human technical review is pending; no priority claim is made.*

---

## Independent Replay and Hygiene Verdict

**PASS (byte-for-byte replay parity with `verification.json`; zero warnings; standard axioms only; boundary and asset size checks clean).**

- **Replay API & Environment:** Independent invocation of the pinned Lean 4.24.0 binary with the exact `quality.horizon.environment()` and `publication.certificates.FLAGS`, validated with `publication.certificates.document` and `quality.boundary.check_content`.
- **Toolchain & Libraries:** Pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), platform `macOS arm64`, binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`.
- **Command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (`exit_code = 0`, `stderr = ""`, elapsed `749.276 s` wall / `230.41 s` user + `10.84 s` sys under host load average ~30–32 from concurrent Lean processes; note that the default 600 s wall timeout in `publication.certificates.compile_file` was exceeded solely due to host CPU contention, whereas the exact pinned command with extended wall timeout completed cleanly with zero warnings and identical output).
- **Receipt parity:** The `publication.certificates.document` output agrees **byte for byte** with the certified `verification.json` across every field (`source_sha256`, `command`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`, and pinned package revisions; `diff_keys = []`).
- **Target ordering:** All `14` declarations in `targets.json` match the `14` terminal `example` / `#print axioms` checks at lines 2433–2460 of `Solution.lean` in exact source order.
- **Axioms:** Exclusively `["propext", "Classical.choice", "Quot.sound"]` across all `14` certified targets.
- **Hygiene & asset bounds:**
  - Zero occurrences of disallowed proof-bypass tokens (`sorry`, `admit`, `unsafe`, `axiom`, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, `csimp`, `set_option`); zero `maxHeartbeats` overrides.
  - Standard Lean docstrings (`/-! ... -/` and `/-- ... -/`) are used for section headers and structure/theorem documentation; `#` appears outside docstrings exclusively in the `14` terminal `#print axioms` directives.
  - `Solution.lean` is `122,502` bytes (`<= 256,000`), passing `quality.boundary.check_content` directly with generous margin.

---

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart (`Solution.lean`) / Manuscript counterpart (`manuscript.md`) | Audit verdict |
| --- | --- | --- |
| Composite problem $\min_x F(x) = f(x) + \Psi(x)$ with $L$-smooth non-convex $f$ and proper closed convex $\Psi$ | `CompositeProblem E` (lines 57–73) in any real inner product space `E`: nonempty convex `dom`, `ConvexOn ℝ dom ψ`, Fréchet differentiability `hf_deriv`, `L`-Lipschitz gradient `hgrad_lip` (`0 < L`), infimum `Fstar` via `IsGLB` (without requiring attainment), and proximal minimizer existence `hprox` (automatic for proper closed convex $\Psi$ in a Hilbert space). Uniqueness of the proximal minimizer proved in `isProxStep_unique` (line 178). | **Exact match (strictly more general: any real inner product space, no attainment assumed).** |
| Proximal step $x^+$, gradient mapping $G_L(x) = L(x - x^+)$, proximal-PL functional $\mathcal{D}_L(x) = -2L \min_y q_{L, x}(y)$, and interlacing chain | `quadModel`, `proxStep`, `gradMap`, `proxPL` (lines 80–106). Interlacing bounds `‖G_β(x)‖^2 ≤ P_β(x) ≤ ‖s‖^2` and `P_β(x_β) ≤ (1 + L/β)^2 ‖G_β(x)‖^2` proved in `lemma_1_2_interlacing` (line 646), plus two-sided smoothness descent bounds in `lemma_1_3_smoothness_bounds` (line 661) and step-size scaling / universal ceiling `μ_PL ≤ L` in `lemma_1_4_step_scaling_and_ceiling` (line 676). | **Exact match.** |
| Forward direction: proximal-PL $\implies$ Xiao's strong gradient-mapping domination ($\frac{1}{2}\|G_L(x)\|_2^2 \ge \mu_{\mathrm{GM}}(F(x^+) - F^\star)$) | `PPL` (line 122), `SGMD` (line 118), and `theorem_1_1a_ppl_implies_sgmd` (line 689): proves `PPL L μ_PL → SGMD L (μ_PL / 4)` for all `μ_PL > 0`, and boundary case `PPL L L → ∀ x ∈ dom, F(x^+) = Fstar`. | **Exact match.** |
| Converse direction: Xiao's strong gradient-mapping domination $\implies$ proximal-PL ($\frac{1}{2}\mathcal{D}_L(x) \ge \mu_{\mathrm{PL}}(F(x) - F^\star)$) | `theorem_1_1b_sgmd_implies_ppl` (line 725): proves `SGMD L μ_GM → PPL L (L * μ_GM / (L + 3 * μ_GM))` for all `μ_GM > 0`, and limiting case `(∀ x ∈ dom, F(x^+) = Fstar) → PPL L (L / 3)`. | **Exact match.** |
| Exactness / non-vacuity of constants (ruling out slack bounds or toy models) | `theorem_1_1a_witness_exact` (line 1152, `witness1Problem`), `theorem_1_1b_witness_exact` (line 1447, `witness2Problem`), and `theorem_1_1b_witness_infty_exact` (line 1582): explicit 1D $C^{1,1}$ composite problems with `P.L = L` proving attainment of `μ_GM = μ_PL / 4`, `μ_PL = L μ_GM / (L + 3 μ_GM)`, and `μ_PL = L / 3` AND strict negation for every strictly larger constant `μ'`. | **Exact match (zero vacuity verified).** |
| Equivalence with $\mathrm{KL}_{1/2}$ and arbitrary step sizes $\beta > 0$ | `KLHalf` (line 126) and `theorem_1_2_three_way_equivalence` (line 1639): proves full 3-way equivalence (`PPL β → KLHalf`, `KLHalf → SGMD β`, `SGMD β → PPL β`), optimized single-step `β* = L√(1 + μ̃/L)` strictly improving two-step composition, and step-size invariance for all `β₁, β₂ > 0`. Unconstrained (`Ψ ≡ 0`) refinements proved in `theorem_1_2_unconstrained_refinements` (line 1844). | **Exact match.** |
| General exponent $\theta \in (0, 1]$ trichotomy (separating critical $\theta = 1/2$ from Xiao's weak GMD at $\theta = 1$ and sub-critical $\theta < 1/2$) | `PPLThetaOn`, `KLThetaOn`, `GMDThetaOn`, `sublevel` (lines 131–145), `theorem_1_3_forward_all_theta` (line 2028), `theorem_1_3_sublevel_converse` (line 2059, including exact $\theta = 1$ WGMD bound $\frac{L c_{\mathrm{GM}}}{(3\sqrt{c_{\mathrm{GM}}\Delta}+\sqrt{L})^2}$), and `theorem_1_3_counterexamples` (line 2289, `quadProblem` $F(x) = \frac{L}{2}x^2$). | **Exact match.** |
| Parallel question: quantitative finite-horizon variational gradient-dominance inequality for non-stationary policy classes $\Pi = \Pi_0 \times \cdots \times \Pi_{H-1}$ (Bhandari & Russo OR 2024) | Proved analytically in `manuscript.md` Part II (Lemmas 2.1–2.2, Theorem 2.1 closed classes for $\gamma \in (0, 1]$, Theorem 2.2 non-closed KGS global degree-1 and factor-$e$ local degree-2 PL, Theorem 2.3 matching $\Omega((1-\alpha)^{-(H-1)})$ and $\Omega((\gamma\Lambda)^{H-1})$ lower bounds, and Example 8 smooth inventory control), verified symbolically and numerically. **Not formalized in `Solution.lean`.** | **Manuscript-verified (outside Lean scope; documented transparently below).** |

---

## Certified Lean Targets (`targets.json`, Exact Source Order)

| # | Lean Declaration (`H20_01.*`) | Target Spec (`H20_01.*`) | Mathematical Content Verified |
| --- | --- | --- | --- |
| 1 | `lemma_1_1_prox_subgrad` | `spec_lemma_1_1_prox_subgrad` | Proximal subgradient inequality $G_\beta(x) - \nabla f(x) \in \partial\Psi(x_\beta)$, $v_\beta \in \partial F(x_\beta)$, and $\|v_\beta\| \le (1 + L/\beta)\|G_\beta(x)\|$ without sum rules or constraint qualifications. |
| 2 | `lemma_1_2_interlacing` | `spec_lemma_1_2_interlacing` | Interlacing bounds $\|G_\beta(x)\|^2 \le P_\beta(x) \le \|s\|^2$ ($\forall s \in \partial F(x)$) and $P_\beta(x_\beta) \le (1 + L/\beta)^2\|G_\beta(x)\|^2$. |
| 3 | `lemma_1_3_smoothness_bounds` | `spec_lemma_1_3_smoothness_bounds` | Two-sided smoothness descent bounds on $F(x) - F(x_\beta)$ for arbitrary $\beta > 0$ and $\beta = L$. |
| 4 | `lemma_1_4_step_scaling_and_ceiling` | `spec_lemma_1_4_step_scaling_and_ceiling` | Step-size scaling $P_{\beta_1}(x) \le P_{\beta_2}(x) \le (\beta_2/\beta_1)P_{\beta_1}(x)$ and universal ceiling $\mu_{\mathrm{PL}} \le L$ for non-constant $F$. |
| 5 | `theorem_1_1a_ppl_implies_sgmd` | `spec_theorem_1_1a_ppl_implies_sgmd` | Theorem 1.1(1): $\mathrm{PPL}(L, \mu_{\mathrm{PL}}) \implies \mathrm{SGMD}(L, \mu_{\mathrm{PL}}/4)$, and $\mu_{\mathrm{PL}} = L \implies F(x^+) \equiv F^\star$. |
| 6 | `theorem_1_1a_witness_exact` | `spec_theorem_1_1a_witness_exact` | Exactness Witness 1: for all $0 < \mu < L$, 1D $C^{1,1}$ composite problem attaining exact $\mu_{\mathrm{PL}} = \mu$, $\mu_{\mathrm{GM}} = \mu/4$, and $\tilde{\mu} = \mu$. |
| 7 | `theorem_1_1b_sgmd_implies_ppl` | `spec_theorem_1_1b_sgmd_implies_ppl` | Theorem 1.1(2): $\mathrm{SGMD}(L, \mu_{\mathrm{GM}}) \implies \mathrm{PPL}(L, \frac{L\mu_{\mathrm{GM}}}{L+3\mu_{\mathrm{GM}}})$, and $F(x^+) \equiv F^\star \implies \mathrm{PPL}(L, L/3)$. |
| 8 | `theorem_1_1b_witness_exact` | `spec_theorem_1_1b_witness_exact` | Exactness Witness 2: for all $L, \mu_{\mathrm{GM}} > 0$, 1D $C^{1,1}$ + interval indicator problem attaining exact $\mu_{\mathrm{GM}}$ and $\mu_{\mathrm{PL}} = \frac{L\mu_{\mathrm{GM}}}{L+3\mu_{\mathrm{GM}}}$. |
| 9 | `theorem_1_1b_witness_infty_exact` | `spec_theorem_1_1b_witness_infty_exact` | Exactness Witness 2 ($\mu_{\mathrm{GM}} = \infty$): for all $L > 0$, attains $F(x^+) \equiv F^\star$ and exact $\mu_{\mathrm{PL}} = L/3$. |
| 10 | `theorem_1_2_three_way_equivalence` | `spec_theorem_1_2_three_way_equivalence` | **Main composite equivalence theorem:** Full 3-way equivalence $\mathrm{PPL}(\beta) \iff \mathrm{KL}_{1/2} \iff \mathrm{SGMD}(\beta)$ for all $\beta > 0$, optimized single-step $\beta^\star = L\sqrt{1 + \tilde{\mu}/L}$ strictly beating two-step composition, and step-size invariance. |
| 11 | `theorem_1_2_unconstrained_refinements` | `spec_theorem_1_2_unconstrained_refinements` | Theorem 1.2(6): Sharpened unconstrained ($\Psi \equiv 0$) constants $\frac{L\mu_{\mathrm{PL}}}{L - \mu_{\mathrm{PL}}}$ and $(1/\sqrt{L} + 1/\sqrt{\mu_{\mathrm{GM}}})^{-2}$. |
| 12 | `theorem_1_3_forward_all_theta` | `spec_theorem_1_3_forward_all_theta` | Theorem 1.3(1): Global forward chain $\mathrm{PPL}_\theta(c) \implies \mathrm{KL}_\theta(c) \implies \mathrm{GMD}_\theta(c/4)$ for all $\theta$. |
| 13 | `theorem_1_3_sublevel_converse` | `spec_theorem_1_3_sublevel_converse` | Theorem 1.3(3): Sublevel-set converse on $\mathcal{S}_\Delta$ for $\theta \in (1/2, 1]$ and exact Weak GMD ($\theta = 1$) bound $\frac{L c_{\mathrm{GM}}}{(3\sqrt{c_{\mathrm{GM}}\Delta} + \sqrt{L})^2}$. |
| 14 | `theorem_1_3_counterexamples` | `spec_theorem_1_3_counterexamples` | Theorem 1.3(3)–(4): Quadratic counterexample $F(x) = \frac{L}{2}x^2$ showing global converse failure for $\theta > 1/2$ and local converse failure in every ball `Metric.ball 0 r` for $\theta \in (0, 1/2)$. |

---

## Honest Scope Boundaries and Zero-Vacuity Audit Notes

1. **Part I vs. Part II formalization boundary:** `Solution.lean` certifies **Part I** (Lin Xiao's JMLR 2022 conjecture in complete generality across arbitrary real inner product spaces, together with all 1D exactness witnesses, 3-way $\mathrm{KL}_{1/2}$ equivalence, step-size invariance, unconstrained refinements, and the full $\theta \in (0, 1]$ trichotomy). **Part II** (Bhandari & Russo's quantitative finite-horizon policy gradient dominance: Theorems 2.1–2.3 and Example 8 inventory control) is proved analytically in `manuscript.md` and independently verified symbolically and numerically, but is **not** formalized in `Solution.lean`.
2. **Zero vacuity of `CompositeProblem E`:** The proximal existence field `hprox` in `CompositeProblem E` captures the exact consequence of proper closed convexity of $\Psi$ needed in any real inner product space (without restricting to finite dimensions or requiring `CompleteSpace E`). Non-vacuity is certified directly by three explicit instantiations (`witness1Problem`, `witness2Problem`, `quadProblem`) in `Solution.lean` that prove `hprox`, `hf_deriv`, `hgrad_lip`, `hψ_convex`, and `hFstar_glb` from scratch in Mathlib.
3. **Universe polymorphism note:** The public `spec_*` definitions fix `E : Type` (universe `Type 0`, covering $\mathbb{R}^n$, $\ell^2$, $L^2$, and all standard separable/non-separable Hilbert spaces); the underlying `CompositeProblem` lemmas (`lemma_1_1_prox_subgrad_aux`, `lemma_1_2_interlacing_aux`, `lemma_1_3_smoothness_bounds_aux`, `proxPL_scaling`, `ppl_le_L`) are universe-polymorphic over `{E : Type*}`.
4. **Notation mapping ($\mathcal{D}_L$ vs. $P_L$):** `question.json` denotes the proximal-PL functional by $\mathcal{D}_L(x)$ (following Karimi–Nutini–Schmidt 2016), while Xiao Eq. (77) and `manuscript.md` denote the identical quantity $-2L\min_y q_{L, x}(y)$ by $P_L(x)$ (`proxPL P.L x` in `Solution.lean`).
5. **External review status:** Human technical review is pending; no priority claim is made.
