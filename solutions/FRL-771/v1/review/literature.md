# Literature and Novelty Review · FRL-771

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Question

- **Nan Jiang (2024)**, *A Note on Loss Functions and Error Compounding in Model-based Reinforcement Learning*, `arXiv:2404.09946v1` (15 April 2024, 9 pp.), Sections 4.1–4.2 (Propositions 2–3, pp. 4–7) and Section 5 (p. 8).
  - **What it proves:** Contrasts classical observation-space generative MLE (which achieves polynomial offline sample complexity under state-action coverage $C_{\mathrm{sa}}(\pi)$ via the Simulation Lemma without exponential compounding) against two widely used decoder-free latent world-model objectives:
    1. *Self-predictive bisimulation MLE* (Section 4.1): diagnoses the double-sampling conditional-entropy bias $H(P^\star_\phi(\cdot \mid s, a))$ that causes representation collapse in stochastic MDPs.
    2. *Multi-step open-loop reward prediction / "MuZero loss"* (Section 4.2): proves failure even with infinite data in stochastic MDPs (Proposition 2 / Figure 1) and proves an $\Omega(2^H)$ sample-complexity lower bound under $C_{\mathrm{sa}}(\pi) \le 2$ even in deterministic MDPs due to illegal hallucinated latent states (Proposition 3), unless trajectory-level coverage holds.
  - **Open question (`FRL-771`):** Designing a tractable decoder-free latent world-model loss $\mathcal{L}(\phi, P_{\mathrm{lat}}; \mathcal{D})$—and identifying verifiable model-side regularity conditions on the learned model $M$ (such as model-side coverage $d^\pi_M / d^{\mathcal{D}}$ or smoothness of $V^\pi_M$ beyond linear-quadratic systems)—that guarantees $|J_M(\pi) - J_{M^\star}(\pi)| \le \varepsilon$ with $\mathrm{poly}(H, |\mathcal{X}|, |\mathcal{A}|, C_{\mathrm{sa}}, \log|\Phi|, \varepsilon^{-1})$ samples in general stochastic MDPs under state-action coverage.

---

## 2. Core Cited Evidence in `question.json`

1. **Dipendra Misra, Mikael Henaff, Akshay Krishnamurthy, and John Langford (2019 / 2020)**, *Kinematic State Abstraction and Provably Efficient Rich-Observation Reinforcement Learning*, `arXiv:1911.05815v1` (13 November 2019; ICML 2020, Section 4, Theorem 1, p. 11).
   - **Role:** Introduces `Homer`, constructing decoder-free kinematic state abstractions in Block MDPs via online policy-cover exploration and contrastive backward/forward discrimination. Relies on online exploration and Block MDP disjoint emission supports, and does not solve offline decoder-free learning under general stochastic state-action coverage.

2. **Zakaria Mhammedi, Dylan J. Foster, and Alexander Rakhlin (2023)**, *Representation Learning with Multi-Step Inverse Kinematics: An Efficient and Optimal Approach to Rich-Observation RL*, ICML 2023 (*PMLR* 202:24659–24700, Theorem 3.2, p. 6).
   - **Role:** Shows contrastive multi-step inverse kinematics recovers decoder-free latent states in Block MDPs under online exploration. Again relies on online exploration and disjoint emission supports rather than general offline state-action coverage.

3. **Anne Somalwar, Bruce D. Lee, George J. Pappas, and Nikolai Matni (2025)**, *Learning with Imperfect Models: When Multi-step Prediction Mitigates Compounding Error*, `arXiv:2504.01766v1` (2 April 2025, Sections 3–4, pp. 4–7).
   - **Role:** Analyzes the bias–variance trade-off between single-step autoregressive predictors and direct multi-step predictors in linear dynamical systems and continuous control (showing direct multi-step prediction can mitigate structural misspecification bias at the cost of higher statistical complexity). Does not construct a decoder-free latent world-model loss or establish polynomial sample complexity under general stochastic state-action coverage.

---

## 3. Related Model-Based RL, Latent Representation, and Debiased Bellman Literature

| Work | Framework / Objective | Decoder-Free? | General Offline Stochastic $C_{\mathrm{sa}}$? | Separation from `FRL-771` |
| --- | --- | --- | --- | --- |
| **Ferns, Panangaden, & Precup (2004)**; **Jiang (2018)** | Bisimulation metrics & state abstractions | Structural definitions | — (theory of abstractions) | Defines exact/approximate bisimulation; does not resolve the stochastic double-sampling loss dilemma |
| **Antos, Szepesvári, & Munos (2008)**; **Chen & Jiang (2019)** | Minimax / double-sampling debiased Bellman residual minimization (`MABO` / `MSBO`) | Model-free value functions | Offline $C_{\mathrm{sa}}$ (model-free) | Debiasing idea for scalar Bellman residuals; does not address joint decoder-free encoder + latent world-model learning (`MLE-DF`, `DVL-Bellman`) or model-side coverage $C_M(\pi)$ |
| **Schrittwieser et al. (2020)**, *Nature* (`MuZero`); **Hansen et al. (2022/2024)** (`TD-MPC`/`TD-MPC2`) | Empirical decoder-free latent world models (open-loop reward + value/latent consistency) | Yes | Empirical only | Practical motivations highlighted in Jiang (2024); lack polynomial stochastic offline $C_{\mathrm{sa}}$ guarantees |
| **Agarwal et al. (2020)** (`Flambe`); **Uehara, Zhang, & Sun (2022)** | Observation-level generative MLE / low-rank MDPs | No (observation-space generative density) | Offline / online | Models raw observation distributions $P(s' \mid s, a)$ (explicitly excluded by `boundary`) |
| **Tian et al. (2023)** (cited in Jiang Sec. 5) | Multi-step prediction in Linear-Quadratic-Gaussian (LQG) control | Linear latent state | LQG only | Relies on linear-Gaussian structure (explicitly excluded by `boundary`) |
| **Misra et al. (2019)** (`Homer`); **Mhammedi, Foster, & Rakhlin (2023)** | Online Block MDP kinematic / multi-step inverse kinematics | Yes | Online Block MDP only | Requires online exploration and disjoint emission supports (explicitly excluded by `boundary`) |
| **Jiang (2024)**, `arXiv:2404.09946v1` | Analysis of obs-MLE, bisim-MLE, and MuZero open-loop losses | Diagnoses failures | Open | Posed `FRL-771` (Sections 4.1–4.2, Propositions 2–3, Section 5) |
| **Somalwar et al. (2025)**, `arXiv:2504.01766v1` | Single-step vs. multi-step prediction in linear/continuous control | — | Misspecified linear systems | Continuous-control linear-system analysis; does not address general stochastic latent MDPs |
| **This resolution (Theorems 1A–3C)** | **Minimax Debiased Latent MLE (`MLE-DF`), `DVL-Bellman`, Dual Latent Simulation, & Refutation of Open-Loop Rescue** | **Yes (zero observation decoder)** | **Yes ($\tilde{O}(H^{3/2})$ & $\tilde{O}(H^2)$ in general stochastic MDPs)** | **Resolves both the decoder-free loss design and Section 5 model-side regularity questions; 34 Lean 4.24.0 certified theorems (human review pending)** |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across arXiv, ICML, NeurIPS, COLT, and OpenReview reviewed Jiang (`arXiv:2404.09946v1`, April 2024), citing preprints and conference submissions from 2024–2026 (including Somalwar et al. `arXiv:2504.01766v1`, latent-dynamics modularity studies, behavioral/optimal-transport metric surveys, and equivariant/consistency MBRL analyses), as well as prior Block MDP and offline RL literature (Misra et al. 2019; Mhammedi et al. 2023; Agarwal et al. 2020; Chen & Jiang 2019). Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-771`. No prior work resolving Jiang's decoder-free stochastic offline loss dilemma with polynomial state-action-coverage guarantees and characterizing verifiable model-side coverage $C_M(\pi)$ alongside the $C_{\mathrm{sa}} \le 4, C_M < 2e$, $1$-Lipschitz open-loop refutation was located. Human technical review is pending; no priority claim is made.
