# Literature and Novelty Review · FRL-829

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located for Open Questions I, II, and IV as of 2026-12-25.** *(Open Question III — stochastic and Markovian $K$-step minibatches — remains open and outside this submission's scope.)* *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Questions

- **Kavosh Asadi, Shoham Sabach, Yao Liu, Omer Gottesman, and Rasool Fakoor (2023)**, *TD Convergence: An Optimization Perspective*, NeurIPS 2023 (`arXiv:2306.17750v1` posted 30 June 2023; `arXiv:2306.17750v2` posted 8 November 2023; 18 pages, SHA-256 `a07a05e33c2ec3d7cb8a8bf8cfeaf6eca0d5ad69af9a30094277d783ef40ab14`), Proposition 5 and Theorem 3 (pp. 7–8) and Section 8, Open Questions I–IV (p. 10).
  - **What it proves:** Reframes semi-gradient TD as minimizing an iteration-dependent two-argument objective $H(\theta, w)$ whose predictor argument $w$ is $F_w$-strongly convex (and $L$-smooth for finite-$K$ gradient updates) and whose frozen target argument $\theta$ has $F_\theta$-Lipschitz gradient sensitivity. Whenever the optimization force dominates the target force ($\eta = F_\theta / F_w < 1$), Asadi et al. prove global linear contraction of parameter distance $\|\theta^t - \theta^\star\|_2$ for both exact updates ($K = \infty$, rate $\eta$) and $K$-step gradient updates at $\alpha = 1/L$ (rate $\sigma_K = \sqrt{(1 - \kappa)^K(1 - \eta^2) + \eta^2} < 1$, Proposition 5), bypassing classical $L_2(d^\pi)$ Bellman operator contraction and extending to non-quadratic losses such as Huber loss.
  - **Open Questions I–IV (Section 8, p. 10, tracked as `FRL-829`):**
    - **(I)** Under $\eta = F_\theta / F_w < 1$, does vanilla semi-gradient TD automatically decrease the gradient residual norm $\|\nabla_w H(\theta^t, \theta^t)\|_2$ monotonically at every iteration—matching Gradient TD's monotonic residual descent for free?
    - **(II)** Beyond the 1D feature example of Section 4, what multi-dimensional condition on the feature matrix $\Phi$ and off-policy sampling distribution $D$ guarantees convergent updates (and how can convergent distributions $D$ be systematically identified)?
    - **(III)** Does the $\sigma_K$ contraction extend to stochastic and Markovian $K$-step minibatch updates?
    - **(IV)** Can global $F_w$-strong convexity in $w$ be relaxed to non-convex conditions (such as Polyak–Łojasiewicz or neural conditions) to establish convergence of Deep TD?
  - **Source precision notes:** Section 1.2 of [manuscript.md](../manuscript.md) records two minor typographical imprecisions in the source PDF: (1) p. 7 informally writes $F_\theta = \lambda_{\max}(M_\theta)$, whereas for non-symmetric $M_\theta = \gamma \Phi^\top D P \Phi$ the exact Euclidean Lipschitz constant is the operator norm $F_\theta = \|M_\theta\|_2 = \sigma_{\max}(M_\theta)$; (2) p. 10 reverses the inequality sign in recalling Section 4's 1D positive-feature condition (writing $\phi(s) \le \gamma \phi(s')$ rather than $\gamma \phi(s') < \phi(s)$).

---

## 2. Core Cited Evidence in `question.json`

1. **Richard S. Sutton, A. Rupam Mahmood, and Martha White (2015 / 2016)**, *An Emphatic Approach to the Problem of Off-policy Temporal-Difference Learning*, `arXiv:1503.04269v2` (21 April 2015; *Journal of Machine Learning Research* 17(73):1–29, 2016), Sections 2–4, pp. 4–9.
   - **Role (`FRL-829-E1`):** Stabilizes off-policy linear TD by reweighting updates via emphatic follow-on traces so that the linear TD key matrix becomes positive definite (M-matrix / classical operator-contraction framework). Does not address non-quadratic objectives, free Euclidean residual monotonicity under changing-objective optimization, spectrahedral characterizations of convergent distributions, or non-convex $\mu$-PL objectives. Notably, our Theorem 5(c)(3) connects Asadi et al.'s framework back to emphatic weighting by characterizing the explicit open polytope of $\gamma^2$-excessive emphatic occupancy measures $d(\mu) \propto (I - \gamma^2 P^\top)^{-1}\mu$ inside the universal operator-norm spectrahedron $\{d : \|\gamma P\|_D < 1\}$.

2. **Kavosh Asadi, Shoham Sabach, Yao Liu, Omer Gottesman, and Rasool Fakoor (2023)**, *TD Convergence: An Optimization Perspective*, NeurIPS 2023 (`arXiv:2306.17750v2`), Proposition 5 and Theorem 3, pp. 7–8, and Section 8, Open Questions I–IV, p. 10.
   - **Role (`FRL-829-E2`):** Primary source establishing global $\sigma_K$ parameter contraction under $\eta < 1$ and posing Open Questions I–IV.

3. **Haruki Settai, Tadashi Kozuno, and Shinji Ito (2026)**, *On the Convergence of Semi-Gradient TD: A Mean Field Perspective*, `arXiv:2610.20014v1` (14 October 2026), Sections 1–4, Theorems 1–2, pp. 1–8.
   - **Role (`FRL-829-E3`):** Adapts the optimization-force versus target-force principle to continuous-time population mean-field Langevin TD (showing convergence under a log-Sobolev / regularization dominance condition $\rho\tau > L_p$). As noted in the `boundary` clause of `question.json`, continuous-time population mean-field PDE analyses do not resolve discrete-time Open Questions I–IV.

---

## 3. Related TD Convergence, Off-Policy Stability, and Non-Convex Optimization Literature

| Work | Setting & Method | Open Q I (Monotonic Residual) | Open Q II (Multi-D $(\Phi, D)$) | Open Q IV (Non-Convex PL / Target Nets) | Separation from `FRL-829` |
| --- | --- | --- | --- | --- | --- |
| **Baird (1995)**, ICML 1995 | Residual Gradient & star counterexample | Monotonic Bellman residual (by modifying TD) | Counterexample to off-policy linear TD | No | Modifies semi-gradient TD into double-sampling residual gradient; does not analyze vanilla semi-gradient TD |
| **Tsitsiklis & Van Roy (1997)**, *IEEE TAC* 42(5) | On-policy linear TD($\lambda$) via $L_2(d^\pi)$ contraction | Not established (fails in $\ell_2$ for $K \ge 2$) | On-policy $D = D_\pi$ only | No (linear) | Classical on-policy operator contraction; explicitly excluded by `boundary` |
| **Sutton et al. (2009)**, ICML 2009 (`GTD2`/`TDC`) | Two-timescale off-policy Gradient TD minimizing MSPBE | Minimizes MSPBE via auxiliary weight vector | Off-policy linear convergence | No (linear) | Requires two-timescale Gradient TD update; Open Q I asks whether *vanilla* semi-gradient TD gets monotonic residual descent for free |
| **Nesterov (2004 / 2018)**, *Lectures on Convex Optimization*, Thm. 2.1.12 | Strongly convex $L$-smooth optimization | Fixed-objective co-coercivity | — | — | Provides the fixed-objective co-coercivity tool used from first principles in Lemma 1 to solve changing-objective TD |
| **Sutton, Mahmood, & White (2015 / 2016)**, *JMLR* 17 | Emphatic TD(`ETD`) | No | Emphatic state weighting | No (linear) | Classical positive-definite linear operator framework (`FRL-829-E1`) |
| **Karimi, Nutini, & Schmidt (2016)**, ECML-PKDD 2016 | Linear convergence of GD under Polyak–Łojasiewicz ($\mu$-PL) | Function-value descent only (not gradient norm) | — | Fixed-objective $\mu$-PL | Single fixed objective; our Theorem 7 extends $\mu$-PL to changing-objective TD and uncovers the $K = 1$ vs. $K \ge K_0$ target-network split |
| **Bhandari, Russo, & Singal (2018)**, COLT 2018 | Finite-time linear TD under i.i.d. & Markovian noise | On-policy parameter error only | On-policy $D = D_\pi$ | No (linear) | On-policy linear $K = 1$ stochastic analysis; does not address changing-objective $\eta < 1$ or Open Q I, II, IV |
| **Cai, Yang, Lee, & Wang (2019)**, ICML 2019 | Overparameterized two-layer neural TD (NTK regime) | Global value-error bound in NTK limit | On-policy | Lazy/NTK linearization | Requires infinite/polynomial width linearization; does not characterize finite-width non-convex $\mu$-PL target-network stabilization |
| **Asadi et al. (2023)**, NeurIPS 2023 (`arXiv:2306.17750v2`) | Changing-objective strongly convex TD | **Posed Open Q I** ($\sigma_K$ distance contraction) | **Posed Open Q II** (1D example) | **Posed Open Q IV** | Primary source posing `FRL-829` (`FRL-829-E2`) |
| **Settai, Kozuno, & Ito (2026)**, `arXiv:2610.20014v1` | Continuous-time mean-field Langevin TD | No discrete-time residual monotonicity | Continuous-time law | Mean-field PDE ($\rho\tau > L_p$) | Continuous-time population PDE limit (`FRL-829-E3`); explicitly excluded by `boundary` |
| **This resolution (Theorems 1–7)** | **Discrete-time nonlinear & linear changing-objective TD** | **Unconditionally affirmative ($\tau_K(\alpha) < \sigma_K < 1$, Lean-checked)** | **Complete spectrahedral, SVD & $d \ge 2$ rigidity theory (core results Lean-checked)** | **Affirmative for $K = \infty$ & $K \ge K_0$; $K = 1$ contrast (analytical)** | **Resolves Open Q I, II, and IV; Open Q III (stochastic/Markovian $K$-step) remains open. Human review pending.** |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across arXiv, NeurIPS, ICML, ICLR, COLT, and JMLR reviewed Asadi et al. (NeurIPS 2023, `arXiv:2306.17750v2`) and follow-up citations from 2024–2026, Sutton, Mahmood, & White (2015/2016), Settai, Kozuno, & Ito (Oct 2026), and classical/modern analyses of TD residual descent, target networks, emphatic weighting, and PL optimization. Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-829`. No prior work establishing unconditional monotonic Euclidean residual descent for changing-objective $K$-step semi-gradient TD (with tightened rate $\tau_K(\alpha) < \sigma_K$), the spectrahedral LMI / $d = 1$ vs. $d \ge 2$ numerical-radius / $\mathcal{D}_{\mathrm{spec}}(\Phi)$ non-convexity / $d \ge 2$ rigidity characterization, or the non-convex $\mu$-PL target-network stabilization and $K = 1$ contrast was located. Open Question III (stochastic and Markovian $K$-step minibatches) remains open. Human technical review is pending; no priority claim is made.
