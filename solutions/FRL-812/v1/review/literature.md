# Literature and Novelty Review · FRL-812

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Question

- **Yasaman Mahdaviyeh, James Lucas, Mengye Ren, Andreas S. Tolias, Richard Zemel, and Toniann Pitassi (2025)**, *Replay Can Provably Increase Forgetting*, Conference on Lifelong Learning Agents (CoLLAs 2025), `arXiv:2506.04377v1` (posted 4 June 2025), Theorems 3.2 and 3.5 (pp. 4–5), Proposition 3.6 (pp. 5–6), Section 6 (p. 9), and Appendix C (Theorem C.1, Claim C.3).
  - **What it proves:** Studies noiseless, jointly realizable overparameterized continual linear regression with minimum-norm sequential interpolation and episodic sample replay of size $m < d$. Proves that replaying even a single worst-case past example can strictly increase forgetting (Theorem 3.2), that replaying uniformly random past examples can strictly increase expected forgetting both at $d = 3, m = 1$ (Theorem C.1 / Claim C.3) and in high dimensions under Johnson–Lindenstrauss constraints $d > 120$, $15m < d - 1$, $d - 1 < \frac{\exp(m\log m)}{97}$ (Theorem 3.5), and demonstrates analogous non-monotonic harmful replay empirically in SGD-trained neural networks. Conversely, Proposition 3.6 establishes a single sufficient condition for benign replay at $T = 2$ under isotropic $w^\star \sim \mathcal{N}(0, I_d)$: $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$.
  - **Open question (FRL-812):** Explicitly asks for necessary and sufficient geometric conditions on the task null-space projectors $\{P_t\}_{t=1}^T$ under which replay is always benign (both for $T = 2$ beyond $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$ and for general $T \ge 3$), together with small-buffer ($m < d$) coreset/sample-selection rules and the optimal forgetting frontier as a function of replay budget $m$.

---

## 2. Core Cited Evidence in `question.json`

1. **Itay Evron, Edward Moroshko, Rachel Ward, Nathan Srebro, and Daniel Soudry (2022)**, *How catastrophic can catastrophic forgetting be in linear regression?*, COLT 2022 (*PMLR* 178:4028–4079, Theorem 6 and Claim 19, pp. 7–10).
   - **Role:** Establishes continual linear regression via alternating orthogonal projections (Kaczmarz iterations), characterizes zero-forgetting conditions for two tasks without replay, and shows that two-task forgetting varies non-monotonically with principal angles between task subspaces, peaking at $\frac{\pi}{4}$. Does not analyze episodic sample replay or replay-induced forgetting increases.

2. **Liangzu Peng and René Vidal (2025)**, *Mathematics of Continual Learning*, `arXiv:2504.17963v1` (posted 24 April 2025, Section III and Figure 2, pp. 8–11); building on **Liangzu Peng, Paris Giampouras, and René Vidal (2023)**, *The Ideal Continual Learner: An Agent That Never Forgets*, ICML 2023 (*PMLR* 202:27585–27610).
   - **Role:** Synthesizes orthogonal-projection and adaptive-filtering dynamics for continual linear regression, characterizing how storing full-rank null-space projectors ($O(d^2)$ memory) eliminates forgetting without solving the small-buffer ($m < d$) sample-replay regime or the benign-versus-harmful replay boundary.

3. **Yasaman Mahdaviyeh, James Lucas, Mengye Ren, Andreas S. Tolias, Richard Zemel, and Toniann Pitassi (2025)**, *Replay Can Provably Increase Forgetting*, CoLLAs 2025 (`arXiv:2506.04377v1`, Theorems 3.2 and 3.5, Proposition 3.6, and Section 6).
   - **Role:** Primary source posing `FRL-812`.

---

## 3. Related Continual Linear Regression, Operator-Geometry, and Replay Literature

| Work | Model / Framework | Main Geometric or Replay Result | Separation from FRL-812 |
| --- | --- | --- | --- |
| **Halmos (1969)**, *Trans. AMS* 144:381–389 | Two subspaces / two projections in Hilbert space | Exact CS decomposition into $M_{00}, M_{11}, M_{01}, M_{10}$, and $2\times 2$ principal-angle blocks | Classical operator-theoretic tool used here to isolate the active replay operator $A_0 = (P_2 P_1 P_2)|_H$ |
| **Evron et al. (COLT 2022)**; **Evron et al. (NeurIPS 2023 / 2025)** | Continual linear regression / Kaczmarz dynamics | Worst-case, cyclic, and random-ordering forgetting rates; $\pi/4$ peak without replay | Does not analyze sample replay ($m < d$) or characterize when replay increases vs. decreases forgetting |
| **Goldfarb & Hand (2023)**, *NeurIPS 2023* (`arXiv:2306.01760`) | Overparameterized continual linear regression with random subspaces | Shows how overparameterization mitigates forgetting for random task subspaces | Specialized to random isotropic subspaces without replay-induced harm or adversarial subspace geometry |
| **Lin, Ju, Liang, & Shroff (2023)**, *ICML 2023* (`arXiv:2301.13514`) | Overparameterized continual linear regression with distinct ground truths | Analyzes generalization and forgetting under task-specific linear models | No small-buffer sample-replay benign/harmful boundary characterization |
| **Peng, Giampouras, & Vidal (ICML 2023)**; **Peng & Vidal (2025)** | Ideal continual learner & projection dynamics | Zero forgetting via $O(d^2)$ projector / shared null-space storage | Excluded by `boundary` ($O(d^2)$ projector storage rather than $m < d$ sample replay) |
| **Banayeeanzade, Mirzaiezadeh, Hasani, & Soleymani (2024 / 2025)** | Theoretical analysis of overparameterized multi-task / replay CL | Studies replay and overparameterization interactions in linear/kernel models | Does not establish exact necessary and sufficient principal-angle or multi-task operator conditions |
| **Mahdaviyeh et al. (CoLLAs 2025, `arXiv:2506.04377v1`)** | Noiseless realizable continual linear regression with episodic replay | Single-sample worst-case harm (Thm. 3.2); JL-restricted random harm (Thm. 3.5); sufficient-only $T = 2$ condition $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$ (Prop. 3.6) | Posed `FRL-812`; leaves open sharp $T = 2$ IFF, $T \ge 3$ conditions, exact finite-sample random laws, and optimal coreset rules |
| **This resolution (Theorems 1–8)** | **Noiseless realizable continual linear regression, all $T \ge 2$, $m < d$** | **Exact $T = 2$ IFF ($\theta_{\max}-\theta_{\min} \le \frac{\pi}{4}$), pointwise & $F_{\max}$ IFFs, globally optimal rank-$m$ coreset, exact Haar & Beta–Sherman–Morrison laws, $T \ge 3$ Rank-1 Reduction, sharp $d \ge T + 1$ no-pairwise-threshold theorem, causal online Loewner coreset** | **Resolves `FRL-812` across $T = 2$ and $T \ge 3$; core algebraic, spectral, coreset, reduction, and Loewner theorems Lean 4.24.0 verified (human review pending)** |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across arXiv, CoLLAs / OpenReview, COLT, ICML, NeurIPS, and Semantic Scholar reviewed Mahdaviyeh et al. (`arXiv:2506.04377v1`, CoLLAs 2025), Evron et al. (COLT 2022 and subsequent 2023–2026 continual linear regression / SGD papers), Peng, Giampouras, & Vidal (ICML 2023), Peng & Vidal (`arXiv:2504.17963v1`, 2025), Goldfarb & Hand (NeurIPS 2023), Lin et al. (ICML 2023), and Banayeeanzade et al. (2024–2025). Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-812`. No prior work establishing the exact active principal-angle spread IFF $\theta_{\max} - \theta_{\min} \le \frac{\pi}{4}$, the globally optimal rank-$m$ coreset, the sharp $d \ge T + 1$ impossibility of pairwise principal-angle thresholds for $T \ge 3$, or the causal online Loewner-dominating spectral coreset was located. Human technical review is pending; no priority claim is made.
