# Literature and Novelty Audit · FRL-139

- **Audit date:** 2026-12-24
- **Question:** FRL-139 v1 (*"What does a learner lose when it sees only the exact episode total?"*, Edition 2026.9)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human literature review and priority confirmation remain pending.)
- **Repository overlap check:** `FRL-139` does not appear in `FrontierRL-public/solutions/` (zero overlap with published solutions; related public items `FRL-038`, `FRL-084`, and `FRL-121` address expert-query imitation learning, computationally efficient online tabular trajectory-feedback regret, and adaptive binary-rated segment cuts, respectively).

---

## 1. Primary Sources and Closely Related 2020–2026 Literature

### Primary Sources Cited in `question.json`

1. **Zeyu Jia, Alexander Rakhlin, and Tengyang Xie (2025).** *Do We Need to Verify Step by Step? Rethinking Process Supervision from a Theoretical Perspective.* arXiv:2502.10581v1 (2025-02-14); published at *ICML 2025*, PMLR 267 (`https://arxiv.org/abs/2502.10581`).
   - **Closest theorems and exact mismatch:** Appendix C (Theorem 11, p. 22; Eq. (21) and discussion on p. 24; v1 Appendix B, p. 28) analyzes total-reward ARMOR under single-policy state-action coverage $C$ and obtains an $H^{5/2}\sqrt{C\log(|\mathcal{M}|/\delta)/n}$ value-error bound (with per-step rewards in $[0, 1]$), contrasted with the step-labeled linear-$H$ rate $H\sqrt{C\log(|\mathcal{M}|/\delta)/n}$ in Eq. (21), and explicitly leaves the sharp horizon gap open.

2. **Yurun Yuan, Fan Chen, Zeyu Jia, Alexander Rakhlin, and Tengyang Xie (2025).** *Trajectory Bellman Residual Minimization: A Simple Value-Based Method for LLM Reasoning.* *NeurIPS 2025* (`https://papers.nips.cc/paper_files/paper/2025/file/a9a3c5df70368a2f8c3fd2ed12620203-Paper-Conference.pdf`).
   - **Closest result and exact mismatch:** Lemma 1 (p. 7) establishes an improved $L^2$ Change-of-Trajectory-Measure inequality $\mathbb{E}_\pi[f]^2 \le H C\,\mathbb{E}_\mu[f^2]$, and Theorem 2 (p. 8) analyzes a KL-regularized objective under all-policy coverage. Applying that $L^2$ bound to exact-total errors yields only $H^{3/2}\sqrt{C/n}$ (neither matching the fast $1/n$ term $H^{3/2} C / n$ nor proving the $\alpha^* = 5/4$ lower bound under single-policy coverage).

3. **Xuanfei Ren and Tengyang Xie (2026).** *When Does Trajectory-Level Supervision Permit Efficient Offline Reinforcement Learning?* arXiv:2606.18531v2 (updated 2026-12-17; *ICLR 2027*) (`https://arxiv.org/pdf/2606.18531v2`).
   - **Closest result and exact mismatch:** Proposes OPAC and establishes matching $\widetilde{\Theta}\bigl(H^2\sqrt{C\log(|\mathcal{M}|/\delta)/n}\bigr)$ upper and lower bounds (Theorem 2, p. 5) for **bounded unbiased noisy trajectory labels** (where observation noise is added even when step rewards are deterministic), plus an $\Omega(2^H)$ barrier for nonlinear aggregations (e.g., all-success). **Remark 1 (pp. 5–6) explicitly singles out the exact episode-total case (deterministic step rewards, noiseless sum) as unresolved.**

### Closely Related 2020–2026 Offline, Online, and Outcome-Feedback RL Literature

4. **Anonymous (late 2026, ICLR 2027 OpenReview submission).** *Offline Policy Learning from Outcome-Only Feedback: Identification and the Price of Logging Memory.*
   - **Closest result:** Studies offline RL where trajectories are logged with a single total outcome per episode, characterizes partial identification and value intervals under **history-dependent (memory-based) logging policies**, introduces an **outcome-based coverage coefficient**, and gives a pessimistic learner for **known dynamics** with tabular even-horizon lower bounds highlighting noisy outcomes and missing informative trajectories.
   - **Exact mismatch:** Addresses partial identification caused by non-Markov (history-dependent) logging memory, uses outcome-based coverage rather than single-policy state-action coverage $C$, assumes known dynamics, and relies on noisy outcomes / non-Markov logging rather than resolving the noiseless Markov-behavior horizon gap $\widetilde{\Theta}(\min(H, H\sqrt{C\varepsilon_n} + H^{3/2} C\varepsilon_n))$ and $\alpha^* = 5/4$.

5. **Fan Chen, Zeyu Jia, Alexander Rakhlin, and Tengyang Xie (2025).** *Outcome-Based Online Reinforcement Learning: Algorithms and Fundamental Limits.* *NeurIPS 2025*.
   - **Closest result:** Studies **online** exploration with outcome-based feedback under general function approximation, proving $\widetilde{O}(C_{\mathrm{cov}} H^3 / \epsilon^2)$ sample complexity via coverability and exponential separations on certain online MDPs.
   - **Exact mismatch:** Online interactive RL with coverability, not offline RL with fixed Markov behavior policy $\mu$ and single-policy coverage $C$.

6. **Zihan Zhang, Yuxin Chen, Jason D. Lee, Simon S. Du, and Ruosong Wang (2025).** *Minimax Optimal Regret Bound for Reinforcement Learning with Trajectory Feedback.* *ICML 2025* (PMLR 267).
   - **Exact mismatch:** Online tabular episodic regret $\widetilde{O}(\sqrt{S A H^3 K})$ with noisy per-step reward sums; does not study offline single-policy coverage $C$ or exact-total finite model classes $\mathcal{M}$.

7. **Yonathan Efroni, Nadav Merlis, and Shie Mannor (2021).** *Reinforcement Learning with Trajectory Feedback.* *AAAI 2021*; arXiv:2008.06036. **Niladri S. Chatterji, Aldo Pacchiano, Peter L. Bartlett, and Michael I. Jordan (2021).** *On the Theory of Reinforcement Learning with Once-per-Episode Feedback.* *NeurIPS 2021*. **Alon Cohen, Haim Kaplan, Tomer Koren, and Yishay Mansour (2021).** *Online MDPs with Aggregate Bandit Feedback.* *COLT 2021*. **Asaf Cassel, Haipeng Luo, Aviv Rosenberg, and Dmitry Sotnikov (2024).** *Near-Optimal Regret in Linear MDPs with Aggregate Bandit Feedback.* *ICML 2024* (arXiv:2405.07637v2). **Orin Levy, Aviv Rosenberg, Alon Cohen, and Yishay Mansour (2026).** *Improved Regret in Adversarial MDPs via Model-Free Self-Normalized Policy Optimization* (arXiv:2611.36067v2).
   - **Exact mismatch:** All address **online** episodic regret (tabular, linear, or adversarial MDPs), not offline single-policy coverage under finite model classes with exact episode totals.

8. **Yihan Du, Anna Winnicki, Gal Dalal, Shie Mannor, and R. Srikant (2025).** *Reinforcement Learning with Segment Feedback.* *ICML 2025*. **Fengxu Liu, Siwei Wang, Gal Dalal, Shie Mannor, and Yihan Du (2026).** *Reinforcement Learning with Segment Reward Feedback under Linear Function Approximation.* arXiv:2610.08271v1.
   - **Exact mismatch:** Online RL with binary logistic segment labels rather than noiseless offline episode totals.

9. **Minimax Offline RL Surveys and Step-Labeled Benchmarks (2024–2026):**
   - **Nan Jiang and Tengyang Xie (2025).** *Offline Reinforcement Learning in Large State Spaces: Algorithms and Guarantees.* arXiv:2510.04088 (to appear in *Statistical Science*): surveys step-labeled offline RL under realizability/completeness and single-policy coverage; does not resolve the exact episode-total horizon gap.
   - **Gen Li, Laixi Shi, Yuxin Chen, Yuejie Chi, and Yuting Wei (2024).** *Settling the Sample Complexity of Model-Based Offline Reinforcement Learning.* *Annals of Statistics*: settles tabular step-labeled offline RL under single-policy concentrability; assumes step-by-step rewards.
   - **Tengyang Xie, Mohak Bhardwaj, Nan Jiang, and Ching-An Cheng (2023).** *ARMOR: A Model-Based Framework for Improving Arbitrary Baseline Policies with Offline Data.* *NeurIPS 2023*: step-labeled model-based pessimistic offline RL.
   - **Tsinghua / Huawei (Dec 2026).** *The Matched-Outcome Paradox: Minimax Topologies for Credit Assignment in Verifiable RL* (arXiv, Dec 2026): studies population gradient-flow time complexity for policy-gradient RLVR on combinatorially structured tasks, unrelated to offline MDP single-policy coverage.

### Public Formal-Proof Registries
- Targeted queries across arXiv, OpenReview, PMLR, and public registries located no prior resolution, preprint, or Lean 4 formalization matching FRL-139, the Two-Highway Parity-Switching Bridge, the $\widetilde{\Theta}(\min(H, H\sqrt{C\varepsilon_n} + H^{3/2} C\varepsilon_n))$ two-regime rate, or the uniform exponent $\alpha^* = 5/4$.

---

## 2. Search Log (2026-12-24)

Forty-six distinct targeted web queries were issued on 2026-12-24 (44 returned grounded summaries; 2 returned transient backend empty responses). All 44 completed queries are logged below:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"When Does Trajectory-Level Supervision Permit Efficient Offline Reinforcement Learning" "2606.18531" Ren Xie` | Confirmed Ren & Xie (arXiv:2606.18531, June 2026 / ICLR 2027): OPAC achieves $\widetilde{\Theta}(H^2\sqrt{C_{sa}(\pi^*)/n})$ for noisy scalar outcomes and $\Omega(2^H)$ for nonlinear aggregations. |
| 2 | `"2606.18531" OR "When Does Trajectory-Level Supervision" cited OR citing OR "Remark 1" OR "exact" 2026` | Verified arXiv:2606.18531 Remark 1 discussion comparing noisy trajectory supervision to process supervision; no citing resolution of exact-total case found. |
| 3 | `"Do We Need to Verify Step by Step" "2502.10581" Jia Rakhlin Xie "cited by" OR citations 2025 2026` | Confirmed Jia–Rakhlin–Xie (arXiv:2502.10581, ICML 2025) and downstream citations; no paper tightening the exact-total offline rate to $H^{5/4}$ or proving a disproof. |
| 4 | `"Trajectory Bellman Residual Minimization" Yuan Chen Jia Rakhlin Xie 2025 2026` | Confirmed Yuan et al. (NeurIPS 2025) TBRM uses all-policy coverage and KL-regularized objectives. |
| 5 | `"Tengyang Xie" "trajectory" OR "outcome" OR "process supervision" OR "episode total" 2025 2026 arxiv` | Confirmed arXiv:2606.18531 as Xie's latest trajectory-level offline RL paper through Dec 2026. |
| 6 | `"Xuanfei Ren" "Tengyang Xie" OR "trajectory-level" OR "offline reinforcement learning" 2025 2026` | Confirmed Ren & Xie (arXiv:2606.18531, UW–Madison, ICLR 2027); no follow-up resolving exact totals. |
| 7 | `"Zeyu Jia" "Alexander Rakhlin" "process supervision" OR "outcome" OR "trajectory feedback" 2025 2026` | Confirmed ICML 2025 paper only; no exact-total offline disproof or $H^{5/4}$ characterization. |
| 8 | `"offline reinforcement learning" "trajectory feedback" OR "trajectory-level" OR "aggregate feedback" "horizon" lower bound 2024 2025 2026` | Returned Ren–Xie (2026) noisy-outcome $H^2\sqrt{C/n}$ and nonlinear $\Omega(2^H)$ lower bounds only. |
| 9 | `"trajectory feedback" OR "once-per-episode" OR "aggregate feedback" "offline reinforcement learning" OR "offline RL" 2023 2024 2025 2026` | Returned OPAC (2026), online RL-ABF, and offline RLHF preference works; none resolves exact-total horizon gap. |
| 10 | `"process supervision" "outcome supervision" "horizon" gap OR separation OR "sample complexity" reinforcement learning 2025 2026` | Confirmed Jia–Rakhlin–Xie (2025) remains primary reference on statistical gap; exact-total exponent unresolved. |
| 11 | `"Change of Trajectory Measure" OR "total-reward ARMOR" OR "ARMOR" "Tengyang Xie" 2025 2026` | Confirmed ARMOR (NeurIPS 2023), Jia–Rakhlin–Xie (ICML 2025), and TBRM (NeurIPS 2025); no sharper exact-total bound. |
| 12 | `"H^{5/4}" OR "H^{3/2}" OR "H^1.25" OR "H^{1.5}" "trajectory" OR "outcome" "offline" "reinforcement learning" 2024 2025 2026` | Fractional powers $H^{5/4}$ appear only in corruption-robust/nonparametric offline RL, not exact episode-total feedback. |
| 13 | `"Reinforcement Learning with Trajectory Feedback" Efroni Merlis Mannor "offline" OR "2024" OR "2025" OR "2026"` | Confirmed AAAI 2021 online tabular trajectory-feedback paper; no offline exact-total follow-up. |
| 14 | `"once-per-episode" OR "aggregate bandit feedback" "reinforcement learning" Chatterji OR Cassel OR Lancewicki OR Dann 2023 2024 2025 2026` | Confirmed Chatterji et al. (2021), Cohen et al. (COLT 2021), Cassel et al. (ICML 2024), and online BOBW works—all online regret. |
| 15 | `"Fan Chen" "Zeyu Jia" OR "Tengyang Xie" OR "Alexander Rakhlin" "outcome" OR "trajectory" OR "process" 2025 2026` | Surfaced Chen–Jia–Rakhlin–Xie (NeurIPS 2025) *Outcome-Based Online RL* and Yuan et al. (NeurIPS 2025) TBRM. |
| 16 | `"Outcome-Based Online Reinforcement Learning: Algorithms and Fundamental Limits" Chen Jia Rakhlin Xie` | Verified NeurIPS 2025 paper studies online RL with coverability $\widetilde{O}(C_{\mathrm{cov}} H^3 / \epsilon^2)$, not offline single-policy coverage. |
| 17 | `"offline reinforcement learning" "deterministic" "total reward" OR "episode total" OR "sum of rewards" "horizon"` | Returned standard step-labeled offline RL and horizon-free bounded-return works; no exact-total-only separation. |
| 18 | `site:arxiv.org "trajectory-level" "offline reinforcement learning" 2025 OR 2026` | Surfaced Ren–Xie (2606.18531), LIFT augmentation (2605.13401), TOUR unlearning (2607.13503), GTP (2510.11499), TROFI (2506.22008); none solves FRL-139. |
| 19 | `site:arxiv.org "outcome supervision" "process supervision" "offline" "horizon" 2025 OR 2026` | Confirmed Jia–Rakhlin–Xie (2025) and Ren–Xie (2026) as the sole matching arXiv theory papers. |
| 20 | `site:openreview.net "trajectory-level" OR "outcome-based" "offline reinforcement learning" 2025 OR 2026` | Surfaced ICLR 2027 anonymous submission *Offline Policy Learning from Outcome-Only Feedback: Identification and the Price of Logging Memory* plus NeurIPS 2025 / ICLR 2026 works. |
| 21 | `"single-policy" "concentrability" OR "coverage" "trajectory" OR "outcome" "horizon" "offline" 2024 2025 2026` | Returned Li et al. (2024), Zurek et al. average-reward offline RL, and federated offline RL; all step-labeled. |
| 22 | `"Burkholder" OR "square function" OR "Davis" "offline reinforcement learning" OR "change of trajectory measure" 2024 2025 2026` | Zero prior papers combining martingale square-function / dyadic stopping inequalities with offline trajectory-feedback change of measure. |
| 23 | `"reward redistribution" OR "credit assignment" "offline reinforcement learning" "sample complexity" OR "minimax" 2024 2025 2026` | Returned Li et al. (2024), reward-agnostic exploration (COLT 2024), DRO offline RL, causal redistribution, and Dec 2026 *Matched-Outcome Paradox*. |
| 24 | `"Offline Policy Learning from Outcome-Only Feedback: Identification and the Price of Logging Memory"` | Verified OpenReview ICLR 2027 submission focuses on non-Markov logging memory, partial identification, outcome-based coverage, and known-dynamics noisy-outcome lower bounds. |
| 25 | `"Offline Policy Learning from Outcome-Only Feedback" openreview horizon OR "H^{" OR Markov OR deterministic` | Confirmed non-Markov logging memory & outcome-coverage focus; distinct from FRL-139's Markov behavior policy, state-action coverage $C$, and exact-total $\alpha^* = 5/4$. |
| 26 | `"The Matched-Outcome Paradox: Minimax Topologies for Credit Assignment in Verifiable RL"` | Verified Dec 2026 Tsinghua/Huawei paper studies policy-gradient dynamics on combinatorial RLVR topologies, unrelated to FRL-139. |
| 27 | `"2606.18531" "Remark 1" OR "exact" OR "noiseless" OR "deterministic" "Ren" "Xie"` | Confirmed no separate Ren–Xie follow-up resolving Remark 1 (distinguished unrelated ArenaRL arXiv:2601.06487 by Ailin Ren & Pengjun Xie). |
| 28 | `site:openreview.net "process supervision" "outcome supervision" "offline" 2025 OR 2026` | Surfaced Jia–Rakhlin–Xie (2025) and empirical LLM/GUI agent papers (O²-CritiCuRL, GUI-Shepherd, etc.); no FRL-139 resolution. |
| 29 | `"FRL-139" OR "EpisodeTotal139" OR "Two-Highway Parity-Switching" OR "Parity-Switching Bridge"` | Zero prior public solutions, preprints, or formal-proof registry hits. |
| 30 | `"Wen Sun" OR "Nan Jiang" OR "Chi Jin" OR "Dylan Foster" "outcome" OR "process supervision" "offline" "horizon" 2025 2026` | No matching paper resolving exact episode-total offline RL horizon scaling. |
| 31 | `"Price of Logging Memory" "outcome-only" "noisy" OR "Markov" OR "horizon" OR "known dynamics" openreview` | Double-checked ICLR 2027 submission details: confirms known dynamics, outcome coverage, non-Markov logging memory, and noisy-outcome tabular lower bounds. |
| 32 | `"offline reinforcement learning" "trajectory" "sum of rewards" OR "cumulative reward" "single-policy" "lower bound" 2023 2024 2025 2026` | Returned step-labeled single-policy minimax bounds (episodic, average-reward, federated); none for exact episode totals. |
| 33 | `"process reward" "outcome reward" "sample complexity" OR "minimax" OR "lower bound" "horizon" 2025 2026 arxiv` | Confirmed Jia–Rakhlin–Xie (2025), PRIME (2502.01456), PROGRS (2604.02341); no exact-total $H^{3/2}/n$ / $H^{5/4}$ theorem. |
| 34 | `"RLHF" OR "preference-based" "offline" "trajectory" "horizon" "single-policy" "concentrability" 2024 2025 2026` | Confirmed offline preference-based RL literature studies noisy Bradley–Terry comparisons, not noiseless exact totals. |
| 35 | `"Tengyang Xie" 2025 OR 2026 "offline" OR "reinforcement learning" arxiv OR neurips OR icml OR iclr OR colt` | Confirmed Jiang & Xie (arXiv:2510.04088, *Statistical Science* survey) alongside Ren–Xie (2026), Yuan et al. (2025), Chen et al. (2025), Jia et al. (2025). |
| 36 | `"Zeyu Jia" 2025 OR 2026 "reinforcement learning" arxiv OR neurips OR icml OR iclr OR colt` | Verified Jia's 2025–2026 RL publication list (ICML 2025, COLT 2025, NeurIPS 2025); no follow-up resolving FRL-139. |
| 37 | `"Nadav Merlis" OR "Yonathan Efroni" OR "Asaf Cassel" "trajectory feedback" OR "aggregate" "MDP" 2024 2025 2026` | Confirmed Efroni–Merlis–Mannor (AAAI 2021) and Cassel–Luo–Rosenberg–Sotnikov (ICML 2024); both online regret. |
| 38 | `"exact total reward" OR "exact episode total" OR "noiseless trajectory" "offline" "MDP" OR "reinforcement learning"` | Zero matching theoretical results on exact episode-total offline RL horizon scaling. |
| 39 | `"Alexander Rakhlin" 2025 OR 2026 "reinforcement learning" OR "process supervision" OR "outcome"` | Verified Rakhlin's 2025–2026 RL papers (ICML 2025, NeurIPS 2025 × 2); no resolution of FRL-139. |
| 40 | `"Yurun Yuan" OR "Fan Chen" 2026 "reinforcement learning" OR "offline" OR "trajectory"` | Confirmed TBRM (NeurIPS 2025); no 2026 follow-up resolving exact-total single-policy coverage. |
| 41 | `"offline reinforcement learning" "H^{3/2}" OR "H^{5/4}" "lower bound" OR "minimax" 2025 2026` | Confirmed $H^{3/2}$ appears in offline imitation learning / linear instance-dependent bounds and $H^{5/4}$ in corruption-robust settings, not exact episode-total offline RL. |
| 42 | `"outcome-based" "offline reinforcement learning" OR "trajectory-level supervision" 2026 arxiv` | Confirmed arXiv:2606.18531 (Ren & Xie, 2026) as the latest matching arXiv preprint. |
| 43 | `"Minimax Optimal Regret Bound for Reinforcement Learning with Trajectory Feedback" Zhang Chen Lee Du Wang "offline" OR "2025" OR "2026"` | Confirmed Zhang et al. (ICML 2025) addresses online tabular regret $\widetilde{O}(\sqrt{S A H^3 K})$ with noisy sums only. |
| 44 | `"Do We Need to Verify Step by Step" "Appendix C" OR "Theorem 11" OR "Eq. (21)" OR "ARMOR" Jia Rakhlin Xie` | Verified original formulation and bounds in Jia–Rakhlin–Xie (ICML 2025); no subsequent erratum or follow-up resolving Appendix C. |

---

## 3. Limitations

Web searches cover publicly indexed abstracts, preprints, conference proceedings, and OpenReview records through December 24, 2026, and cannot inspect private manuscripts, unindexed technical reports, or unpublished revisions. In particular, the full PDF of the anonymous late-2026 ICLR 2027 OpenReview submission (*Offline Policy Learning from Outcome-Only Feedback: Identification and the Price of Logging Memory*) was checked via its public OpenReview metadata and abstract; while its problem setting (history-dependent logging memory, partial identification, outcome-based coverage, known dynamics, noisy-outcome lower bounds) is distinct from FRL-139, independent human literature verification and priority confirmation remain necessary before formal publication.
