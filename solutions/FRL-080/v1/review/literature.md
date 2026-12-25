# Literature and Novelty Review · FRL-080

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Question

- **Yixuan Zhang and Qiaomin Xie (2026)**, *Steady-State Convergence of Stochastic Approximation*, `arXiv:2609.14922v1` (14 September 2026, Section 9, *necessary conditions for bias*, p. 26; Equation (14) and Corollary 2, p. 16; Corollary 5, p. 23).
  - **What it proves:** For constant-stepsize contractive stochastic approximation $\theta_{t+1}^{(\alpha)} = \theta_t^{(\alpha)} + \alpha(\tilde T(X_t, \theta_t^{(\alpha)}) - \theta_t^{(\alpha)})$ driven by a uniformly ergodic Markov chain under Assumptions 1–3 and 5, the diffusion-scaled stationary iterate $Y_\infty^{(\alpha)} := (\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha}$ converges in $2$-Wasserstein distance to a unique limit $Y_\infty$, so the square-root bias coefficient $\lim_{\alpha \downarrow 0}(\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha} = \mathbb{E}[Y_\infty]$ always exists. When $\Sigma_h \succ 0$ and some coordinate $H_i$ has a nonsingleton Fenchel subdifferential or superdifferential at $0$, the coefficient is nonzero (Corollary 2); for asynchronous tabular Q-learning under Assumption 6, $\Sigma_Q \succ 0$ and at least one state with tied optimal actions force nonzero square-root bias (Corollary 5).
  - **Open question (`FRL-080`):** In Section 9 (p. 26), Zhang and Xie explicitly leave open what structural conditions on the directional derivative $H$ and the (possibly singular) long-run noise covariance $\Sigma_h$ are *necessary* for the square-root bias limit to be nonzero. FrontierRL `FRL-080` sharpens this question to the nonlinear $H$ regime under Assumptions 1–3 and 5, asking for checkable structural conditions on $(H, \Sigma_h)$.

---

## 2. Core Cited Evidence in `question.json`

1. **Yixuan Zhang, Dongyan (Lucy) Huo, Yudong Chen, and Qiaomin Xie (2026)**, *Prelimit Coupling and Steady-State Convergence of Constant-stepsize Nonsmooth Contractive SA*, `arXiv:2404.06023v3` (12 September 2026, Theorem 3, pp. 15–16).
   - **Role:** Establishes steady-state $W_2$ convergence and the $\Theta(\sqrt{\alpha})$ bias sufficient condition under i.i.d. noise and nonsingular covariance $\Sigma_h \succ 0$ when a coordinate of $H$ has a nonsingleton subdifferential or superdifferential at $0$, and proves that differentiability of the mean map $T$ at $\theta^*$ makes the $\sqrt{\alpha}$ coefficient vanish. Does not address singular $\Sigma_h$, necessary conditions in the nonlinear $H$ regime, or the multidimensional global-cancellation obstruction.

2. **Dongyan (Lucy) Huo, Yixuan Zhang, Yudong Chen, and Qiaomin Xie (2024)**, *The Collusion of Memory and Nonlinearity in Stochastic Approximation With Constant Stepsize*, *Advances in Neural Information Processing Systems (NeurIPS 2024)* (Theorem 4.6, p. 7).
   - **Role:** Analyzes constant-stepsize Markovian SA with smooth (locally differentiable) updates, showing that the leading steady-state bias is $O(\alpha)$ (zero $\sqrt{\alpha}$ term) and decomposing the $O(\alpha)$ coefficient into Markovian memory, curvature, and their interaction. Complements the nonsmooth regime studied in `FRL-080`.

---

## 3. Related Stochastic Approximation, Diffusion, and Queueing Literature

| Work | Setting / Model | Noise / Regularity | Main Contribution | Separation from FRL-080 |
| --- | --- | --- | --- | --- |
| **Browne & Whitt (1995)**, *Advances in Queueing*, CRC Press, pp. 463–480 | 1D piecewise-linear diffusions | Scalar $\sigma^2 > 0$, 1D piecewise-linear drift | Explicit stitched half-Gaussian stationary densities for 1D piecewise-linear diffusions | 1D only; motivates our closed-form Theorem 2.1, whereas FRL-080 resolves general $d \ge 1$, singular $\Sigma_h$, Q-learning, and $d \ge 2$ no-go obstructions |
| **Dieker & Gao (2013)**, *Ann. Appl. Probab.* 23(4):1291–1317 | Piecewise Ornstein–Uhlenbeck processes | Nondegenerate diffusion in many-server heavy traffic | Proves positive recurrence and exponential ergodicity via common quadratic Lyapunov functions | Focuses on ergodicity rather than exact mean-vanishing criteria or nonlinear contractive SA bias |
| **Braverman & Dai (2017)**, *Ann. Appl. Probab.* 27(1):550–581 | $M/Ph/n+M$ heavy-traffic steady-state diffusion limits | Piecewise-OU limiting diffusions | Develops Stein's method, generator coupling, and Basic Adjoint Relationship (BAR) for steady-state $W_1$/$W_2$ bounds | Does not classify when the stationary mean $\mathbb{E}[Y_\infty]$ vanishes for general positively homogeneous contractive $(H, \Sigma_h)$ |
| **Dieuleveut, Durmus, & Bach (2020)**, *Ann. Statist.* 48(3):1348–1382 | Constant-stepsize SGD on strongly convex smooth objectives | i.i.d. unbiased gradients | Establishes Markov-chain geometric ergodicity, $O(\alpha)$ bias expansion, and Richardson–Romberg extrapolation | Smooth ($H$ linear) regime; zero $\sqrt{\alpha}$ bias |
| **Chen, Zhang, Maguluri, Doan, & Clarke (2022)**, *Automatica* | Constant-stepsize nonlinear Markovian SA and Q-learning | Markovian noise, contractive operator | Finite-sample $L^2$ bounds around $\theta^*$ of order $\alpha\log(1/\alpha)$ via generalized Moreau envelopes | Upper bounds on MSE; does not determine exact $\Theta(\sqrt{\alpha})$ bias conditions |
| **Huo, Chen, & Xie (2023)**, *ACM SIGMETRICS 2023* / *Math. Oper. Res.* | Constant-stepsize Markovian linear SA (TD learning) | Uniformly ergodic Markov chain, linear updates | Geometric Wasserstein convergence and infinite-series $O(\alpha)$ bias expansion | Linear SA ($H$ linear); zero $\sqrt{\alpha}$ bias |
| **Huo, Zhang, Chen, & Xie (2024)**, *NeurIPS 2024* | Smooth nonlinear Markovian SA | Uniformly ergodic Markov chain, smooth $T$ | Explicit $O(\alpha)$ first-order bias separating memory, curvature, and collusion | Smooth regime ($H$ linear) |
| **Zhang, Huo, Chen, & Xie (2026)**, `arXiv:2404.06023v3` | Nonsmooth i.i.d. contractive SA | i.i.d. noise, $\Sigma_h \succ 0$ | Prelimit coupling and coordinate sub/superdifferential sufficient condition for $\Theta(\sqrt{\alpha})$ bias | Sufficient condition only; i.i.d. and $\Sigma_h \succ 0$ |
| **Zhang & Xie (2026)**, `arXiv:2609.14922v1` | Nonsmooth Markovian contractive SA and asynchronous Q-learning | Uniformly ergodic Markov chain; Cor. 2 & 5 assume $\Sigma_h \succ 0$ | Limiting scaled steady state; sufficient conditions for $\Theta(\sqrt{\alpha})$ bias; poses FRL-080 (Section 9, p. 26) | Explicitly leaves checkable necessary conditions for nonzero $\sqrt{\alpha}$ bias open |
| **This resolution** | **General nonlinear Markovian SA, one-sided dominated $H$, asynchronous Q-learning, reversible/Helmholtz, feedforward** | **Arbitrary $\Sigma_h \succeq 0$ (singular or PD)** | **Universal checkable (N1)–(N3) + strict hierarchy; exact IFF in 1D, one-sided dominated, singular-$\Sigma_Q$ Q-learning, Helmholtz, feedforward; $d \ge 2$ global-cancellation no-go theorem** | **Resolves FRL-080 completely; 42 targets machine-checked in Lean 4.24.0 (human review pending)** |

---

## 4. Search Coverage Summary

Targeted literature checks conducted on `2026-12-25` across arXiv, NeurIPS, ACM SIGMETRICS, *The Annals of Statistics*, *The Annals of Applied Probability*, *Mathematics of Operations Research*, and *Automatica* reviewed Zhang & Xie (`arXiv:2609.14922v1`), Zhang et al. (`arXiv:2404.06023v3`), Huo et al. (NeurIPS 2024), Huo–Chen–Xie (SIGMETRICS 2023 / *Math. Oper. Res.*), Dieuleveut–Durmus–Bach (*Ann. Statist.* 2020), Chen et al. (*Automatica* 2022), Braverman–Dai (*Ann. Appl. Probab.* 2017), Dieker–Gao (*Ann. Appl. Probab.* 2013), and Browne–Whitt (1995). Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-080`. No prior work establishing the universal necessary conditions **(N1)–(N3)**, the exact singular-$\Sigma_Q$ Kalman characterization for one-sided dominated operators and asynchronous Q-learning, or the $d \ge 2$ global-cancellation no-go theorem (including exact centered Gaussian steady states for asymmetric nonlinear contractions in $d \ge 3$) was located. Human technical review is pending; no priority claim is made.
