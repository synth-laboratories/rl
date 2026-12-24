# Literature and Novelty Audit · FRL-387

- **Audit date:** 2026-12-24
- **Question:** FRL-387 v1 (*"Can goal-reaching regret depend only on the optimal policy's return scale?"*, Edition 2026.15)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human literature review and priority confirmation remain pending.)
- **Repository overlap check:** `FRL-387` does not appear in `FrontierRL-public/solutions/` (zero overlap with published solutions).

---

## 1. Primary Source and Closely Related 2020–2026 Literature

### Primary Source (`unifiedssp`)
- **Christoph Dann, Chen-Yu Wei, and Julian Zimmert (2022/2023).** *A Unified Algorithm for Stochastic Path Problems.* arXiv:2210.09255v1 (2022-10-17); published in *Proceedings of the 34th International Conference on Algorithmic Learning Theory (ALT 2023)*, PMLR 201:510–557 (`https://arxiv.org/abs/2210.09255`, `https://proceedings.mlr.press/v201/dann23b/dann23b.pdf`).
- **Closest theorems and exact mismatch:**
  - *Section 3.1, paragraph following Theorem 4 (p. 7 of Oct 2022 preprint)* poses the open question of whether providing the optimal policy's RMS return scale $R_\star$ enables $\widetilde{O}(R_\star \sqrt{S A K})$ regret in signed-reward stochastic-path MDPs.
  - *Theorem 2 (p. 5)* gives a square-root-in-$K$ regret bound for optimistic value iteration using a known value magnitude bound, but its leading coefficient scales with the all-policy RMS return $R_{\max}$ (plus all-policy lower-order terms).
  - *Theorem 3 (p. 6)* proves necessity of the all-policy return scale for unassisted learning via a construction whose optimal policy also has large return scale, leaving the known-$R_\star$ question unresolved.
  - *Theorem 4 (p. 7)* proves that any learner *ignorant of $R_\star$* achieving $\widetilde{O}(u\sqrt{S A K})$ whenever $R_\star = R_{\max} \le u$ must incur $\widetilde{\Omega}(u\sqrt{S A K})$ on another instance with $R_\star = O(1)$ (for $K = \Omega(S A)$). It leaves open whether supplying $R_\star$ breaks this barrier.

### Late-2026 and 2023–2026 Stochastic Shortest Path / Stochastic Path Literature

1. **Yiming Xu, Xian Wei, and Cheng Chen (Nov 2026).** *OPSRL-SSP: Optimistic Posterior Sampling for Stochastic Shortest Path with Minimax-Optimal Regret.* arXiv:2611.11337v1 (2026-11-08; NeurIPS 2026) (`https://arxiv.org/pdf/2611.11337v1`).
   - **Closest result:** Theorem 1 (pp. 6–7) establishes high-probability regret $\widetilde{O}(B_\star \sqrt{S A K} + B_\star S^2 A)$ for an optimistic posterior-sampling learner supplied with an upper bound $B_\star$ on the optimal expected cost.
   - **Exact mismatch:** Assumes strictly positive (or nonnegative) costs; explicitly excludes signed/mixed-sign rewards $r(s, a) \in [-1, 1]$ where value clipping fails to prevent high-variance oscillating policies.

2. **Dor Polikar and Alon Cohen (Nov 2025 / AISTATS 2026).** *Regret Guarantees for Linear Contextual Stochastic Shortest Path.* arXiv:2511.12534 (`https://arxiv.org/abs/2511.12534`).
   - **Closest result:** Proposes `LR-CSSP` for linear contextual SSP with regret $\widetilde{O}(K^{2/3} d^{2/3} S A^{1/3} B_\star^2 T_\star)$ generally and $\widetilde{O}(\sqrt{K d^2 S^3 A B_\star^3 / \ell_{\min}})$ under strictly positive minimum loss $\ell_{\min}$.
   - **Exact mismatch:** Studies contextual linear MDPs with nonnegative losses; does not address signed rewards or replacing $R_{\max}$ by $R_\star$.

3. **Emmeran Johnson, Alberto Rumi, Ciara Pike-Burke, and Patrick Rebeschini (NeurIPS 2025).** *Stochastic Shortest Path with Sparse Adversarial Costs.*
   - **Closest result:** Studies adversarial nonnegative costs in SSP with sparsity $M \ll S A$ via $\ell_r$-norm OMD regularizers.
   - **Exact mismatch:** Nonnegative adversarial costs; no signed rewards or known-$R_\star$ tabular SP analysis.

4. **Qiwei Di, Jiafan He, Dongruo Zhou, and Quanquan Gu (ICML 2023).** *Nearly Minimax Optimal Regret for Learning Linear Mixture Stochastic Shortest Path.* PMLR 202:7837–7864.
   - **Closest result:** Uses recursive higher-order variance confidence sets to obtain $\widetilde{O}(d B_\star \sqrt{K})$ regret in linear mixture SSP without assuming $c_{\min} > 0$.
   - **Exact mismatch:** Strictly nonnegative costs $c(s, a) \in [0, 1]$ (where $V_\star \ge 0$ and one-sided optimism suffice); does not handle mixed-sign rewards or second-moment policy filtering against $R_{\max} \gg R_\star$.

5. **Mehdi Jafarnia-Jahromi, Liyu Chen, Rahul Jain, and Haipeng Luo (UAI 2023).** *Online Learning for Stochastic Shortest Path Model via Posterior Sampling.* PMLR 216:922–931.
   - **Exact mismatch:** Nonnegative-cost SSP via posterior sampling; no signed rewards.

6. **Liyu Chen, Andrea Tirinzoni, Matteo Pirotta, and Alessandro Lazaric (ALT 2023).** *Reaching Goals is Hard: Settling the Sample Complexity of the Stochastic Shortest Path* (and **Chen, Tirinzoni, Lazaric, Pirotta**, ICML 2023; **Chen, Luo, Rosenberg**, COLT 2022; **Chen, Jain, Luo**, ICML 2022; **Chen, Jafarnia-Jahromi, Jain, Luo**, NeurIPS 2021; **Chen & Luo**, ICML 2021).
   - **Exact mismatch:** All assume nonnegative costs $c \in [0, 1]$ (stochastic or adversarial).

7. **Kelli Francis-Staite (arXiv:2208.00330, revised 2026).** *Convex duality for stochastic shortest path problems in known and unknown environments.*
   - **Exact mismatch:** Convex duality and convergence analysis of extended value iteration operators for nonnegative-cost SSP.

8. **Foundational Positive-Cost SSP Minimax Papers (2020–2022):**
   - **Jean Tarbouriech, Runlong Zhou, Simon S. Du, Matteo Pirotta, Michal Valko, and Alessandro Lazaric (NeurIPS 2021, arXiv:2104.11186).** *Stochastic Shortest Path: Minimax, Parameter-Free and Towards Horizon-Free Regret* (`EB-SSP`): achieves $\widetilde{O}(B_\star \sqrt{S A K} + B_\star S^2 A)$ without knowing $B_\star$, strictly under nonnegative costs $c \in [0, 1]$.
   - **Alon Cohen, Yonathan Efroni, Yishay Mansour, and Aviv Rosenberg (NeurIPS 2021).** *Minimax Regret for Stochastic Shortest Path.* Nonnegative costs only.
   - **Aviv Rosenberg, Alon Cohen, Yishay Mansour, and Haim Kaplan (ICML 2020).** *Near-Optimal Regret Bounds for Stochastic Shortest Path.* Nonnegative costs only; establishes the $\Omega(B_\star \sqrt{S A K})$ lower bound for positive-cost SSP.
   - **Yifei Min, Jiafan He, Tianhao Wang, and Quanquan Gu (ICML 2022, PMLR 162:15584).** *Learning Stochastic Shortest Path with Linear Function Approximation.* Linear mixture SSP with nonnegative costs only.
   - **Haoyuan Cai, Tengyu Ma, and Simon S. Du (ICML 2022).** *Near-Optimal Algorithms for Autonomous Exploration and Multi-Goal Stochastic Shortest Path.* Nonnegative-cost multi-goal SSP.

9. **Other 2024–2026 Papers by the Source Authors (checked for follow-up resolution):**
   - Haolin Liu, Chen-Yu Wei, and Julian Zimmert (ICLR 2026), *An Improved Model-Free Decision-Estimation Coefficient with Applications in Adversarial MDPs*: episodic adversarial MDPs via `Dig-DEC`, not stochastic path problems with signed rewards.
   - Haolin Liu, Chen-Yu Wei, and Hanbin Zhou (2026 preprint), *A Computationally Efficient and Rate-Optimal Algorithm for Adversarial Linear MDPs with (Aggregate) Bandit Feedback*: fixed-horizon linear MDPs.
   - Haolin Liu, Braham Snyder, and Chen-Yu Wei (NeurIPS 2026), *On the Complexity of Offline Reinforcement Learning with $Q^\star$-Approximation and Partial Coverage*: offline RL.
   - Braham Snyder and Chen-Yu Wei (COLT 2025), *Decision Making in Hybrid Environments: A Model Aggregation Approach*: hybrid online decision making.
   - Yang Cai, Haipeng Luo, Chen-Yu Wei, and Weiqiang Zheng (ICLR 2024), *Towards Optimal Regret in Linear MDPs with Bandit Feedback*; Haolin Liu, Artin Tajdini, Andrew Wagenmaker, and Chen-Yu Wei (NeurIPS 2024), *Beating Adversarial Low-Rank MDPs*.
   - None of these papers addresses the Section 3.1 known-$R_\star$ signed-reward stochastic-path open question from Dann–Wei–Zimmert (ALT 2023).

### Public Automated/Formal Proof Registries
- Targeted web queries across arXiv, PMLR, OpenReview, Semantic Scholar, and public proof registries located no prior resolution, preprint, or Lean 4 formalization of FRL-387.

---

## 2. Search Log (2026-12-24)

All 43 distinct targeted web queries below were executed on 2026-12-24:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"A Unified Algorithm for Stochastic Path Problems" Dann Wei Zimmert 2210.09255` | Confirmed arXiv:2210.09255 and ALT 2023 (PMLR 201:510–557). |
| 2 | `"2210.09255" OR "dann23b" cited OR citing 2023 2024 2025 2026` | Verified primary arXiv/PMLR records; no citing resolution of Section 3.1 surfaced. |
| 3 | `"A Unified Algorithm for Stochastic Path Problems" "cited by" OR "citations" OR "semanticscholar" OR "scholar"` | Checked Semantic Scholar / Scholar citation entries; no known-$R_\star$ signed-reward resolution found. |
| 4 | `"stochastic shortest path" "signed rewards" OR "negative costs" OR "mixed-sign" regret 2023 2024 2025 2026` | Confirmed regret literature remains restricted to nonnegative costs; negative costs limited to planning / risk-averse TRC. |
| 5 | `"stochastic path" OR "goal-reaching" "R_*" OR "optimal policy" "second moment" OR "root mean square" regret 2023 2024 2025 2026` | Surfaced standard SSP minimax and variance-aware RL works; no paper resolving known-$R_\star$ signed-reward SP. |
| 6 | `"OPSRL-SSP" "2611.11337" OR "Optimistic Posterior Sampling for Stochastic Shortest Path"` | Confirmed Xu, Wei, Chen (Nov 2026, arXiv:2611.11337): $\widetilde{O}(B_\star\sqrt{SAK} + B_\star S^2 A)$ for positive-cost SSP only. |
| 7 | `"Christoph Dann" "Chen-Yu Wei" "Julian Zimmert" "stochastic" OR "SSP" 2023 2024 2025 2026` | Returned ALT 2023 paper only; no follow-up resolving Section 3.1. |
| 8 | `"Liyu Chen" "Haipeng Luo" "stochastic shortest path" 2022 2023 2024 2025 2026` | Confirmed COLT 2022, ICML 2022, UAI 2023 SSP papers—all nonnegative costs. |
| 9 | `"stochastic longest path" regret 2022 2023 2024 2025 2026` | Confirmed Dann–Wei–Zimmert (ALT 2023) remains the sole online RL regret work on SLP/signed SP. |
| 10 | `"stochastic path problems" OR "stochastic path problem" regret 2023 2024 2025 2026` | Surfaced Dann–Wei–Zimmert (2023), Di–He–Zhou–Gu (2023), Polikar–Cohen (2025/2026), and graph cascading reset pathfinding (2026); none solves signed SP with known $R_\star$. |
| 11 | `"Alon Cohen" "Aviv Rosenberg" "Yishay Mansour" "stochastic shortest path" 2021 2022 2023 2024 2025 2026` | Confirmed ICML 2020 and NeurIPS 2021 nonnegative-cost SSP papers. |
| 12 | `"Jean Tarbouriech" OR "Runlong Zhou" "stochastic shortest path" OR "stochastic path" 2022 2023 2024 2025 2026` | Confirmed NeurIPS 2021 `EB-SSP` (nonnegative costs); no signed-reward follow-up. |
| 13 | `"Yifei Min" "Quanquan Gu" "stochastic shortest path" OR "stochastic path" 2022 2023 2024 2025 2026` | Confirmed ICML 2022 linear mixture SSP (nonnegative costs). |
| 14 | `"Chen-Yu Wei" "stochastic shortest path" OR "stochastic path" OR "goal-reaching" 2023 2024 2025 2026` | Returned ALT 2023 unified SP paper only. |
| 15 | `"Christoph Dann" "stochastic path" OR "stochastic shortest path" OR "goal" 2023 2024 2025 2026` | Returned ALT 2023 unified SP paper only. |
| 16 | `"Julian Zimmert" "stochastic path" OR "stochastic shortest path" 2023 2024 2025 2026` | Returned ALT 2023 unified SP paper only. |
| 17 | `site:arxiv.org "A Unified Algorithm for Stochastic Path Problems" OR "stochastic longest path" regret` | Confirmed arXiv:2210.09255 with no newer resolving revision or follow-up preprint. |
| 18 | `site:openreview.net "stochastic longest path" OR "A Unified Algorithm for Stochastic Path" OR "signed rewards" "SSP"` | No OpenReview submission resolving the signed-reward known-$R_\star$ open question. |
| 19 | `"stochastic shortest path" "arbitrary rewards" OR "general rewards" OR "positive and negative rewards" regret 2023 2024 2025 2026` | Surfaced risk-averse TRC planning (2024), sparse adversarial SSP (2025), and LR-CSSP (2025/2026); none solves FRL-387. |
| 20 | `"stochastic shortest path" "negative cost" OR "negative costs" regret reinforcement learning 2022 2023 2024 2025 2026` | Confirmed negative costs in SSP RL are only artificial estimator biases in adversarial nonnegative-cost SSP, not signed rewards. |
| 21 | `"total reward" "terminal state" OR "goal state" regret "second moment" OR "variance" MDP 2023 2024 2025 2026` | Returned general variance-dependent and risk-sensitive MDP literature; no SM-OVO / known-$R_\star$ SP theorem. |
| 22 | `"stochastic shortest path" regret "minimax" 2024 2025 2026 arXiv OR COLT OR ICML OR NeurIPS OR ALT` | Surfaced OPSRL-SSP (Nov 2026), Sparse Adversarial SSP (NeurIPS 2025), Linear Mixture SSP, Linear CSSP (2025), and Francis-Staite convex duality (2026); all nonnegative costs. |
| 23 | `"Zihan Zhang" OR "Simon Du" OR "Chi Jin" "stochastic shortest path" OR "stochastic path" 2022 2023 2024 2025 2026` | Confirmed Cai–Ma–Du (ICML 2022), Tarbouriech et al. (NeurIPS 2021), and Zhang–Du horizon-free episodic MDPs; no signed SP paper. |
| 24 | `"Daniil Tiapkin" OR "Emilie Kaufmann" OR "Pierre Menard" "stochastic shortest path" OR "stochastic path" 2023 2024 2025 2026` | Confirmed exploration/adversarial-to-stochastic MDP works; no signed-reward SP resolution. |
| 25 | `"Dongruo Zhou" OR "Jiafan He" "stochastic shortest path" OR "stochastic path" 2022 2023 2024 2025 2026` | Confirmed Di–He–Zhou–Gu (ICML 2023) and Min–He–Wang–Gu (ICML 2022), both nonnegative-cost linear mixture SSP. |
| 26 | `"Yiming Xu" "Xian Wei" "Cheng Chen" "stochastic shortest path" OR "2611.11337" "Dann" OR "signed"` | Verified `OPSRL-SSP` (arXiv:2611.11337) targets positive-cost posterior sampling only. |
| 27 | `"stochastic shortest path" "lower bound" "S A" OR "SA" OR "burn-in" OR "K=1" OR "single episode" regret` | Confirmed standard SSP lower bound is $\Omega(B_\star\sqrt{SAK})$ (Rosenberg et al. 2020); no prior single-episode alternating-lock signed-reward $\Omega(SA)$ burn-in proof located. |
| 28 | `"FRL-387" OR "SignedSSP387" OR "SM-OVO" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "stochastic path" OR "Dann" "Zimmert"` | No public prior solution or formal-proof registry entry found. |
| 29 | `"Convex duality for stochastic shortest path problems" Francis-Staite 2026` | Confirmed arXiv:2208.00330 addresses convex duality of EVI operators for nonnegative-cost SSP. |
| 30 | `"Linear Contextual Stochastic Shortest Path" OR "LR-CSSP" 2025 2026 arxiv` | Confirmed Polikar & Cohen (arXiv:2511.12534, Nov 2025) studies nonnegative-cost contextual linear SSP. |
| 31 | `"Total Reward Criterion" "positive and negative rewards" OR "signed rewards" MDP 2023 2024 2025 2026` | Confirmed classical/planning TRC distinction; no online RL regret bound replacing $R_{\max}$ by $R_\star$. |
| 32 | `"2210.09255" "Theorem 4" OR "Section 3.1" OR "R_*" OR "open question" OR "open problem"` | Verified primary arXiv entry; no external follow-up paper answering Theorem 4's known-$R_\star$ open question. |
| 33 | `"Chung-Wei Lee" OR "Mengxiao Zhang" "stochastic shortest path" OR "stochastic path" 2022 2023 2024 2025 2026` | Confirmed neither author published a signed-reward SSP/SP paper in 2022–2026. |
| 34 | `"Aviv Rosenberg" "stochastic shortest path" OR "stochastic path" 2023 2024 2025 2026` | Confirmed Rosenberg's SSP papers are nonnegative-cost (ICML 2020, IJCAI 2021, NeurIPS 2021). |
| 35 | `"Liyu Chen" "stochastic shortest path" OR "stochastic path" 2023 2024 2025 2026` | Confirmed Chen's ALT 2023, UAI 2023, ICML 2023, COLT 2022, ICML 2022 papers all assume nonnegative costs. |
| 36 | `site:arxiv.org "stochastic path" ("signed" OR "negative" OR "mixed-sign") "regret" 2023 OR 2024 OR 2025 OR 2026` | Returned Dann et al. (arXiv:2210.09255), linear mixture SSP, rough-path signature control, and reset pathfinding (arXiv:2607.15440); no resolution of FRL-387. |
| 37 | `"second-moment" OR "variance Bellman" "optimistic" "stochastic shortest path" OR "horizon-free" regret 2022 2023 2024 2025 2026` | Confirmed variance recursion methods (Tarbouriech et al. 2021, Di et al. 2023) apply to nonnegative-cost SSP only. |
| 38 | `"Stochastic Shortest Path with Sparse Adversarial Costs" Johnson Rumi Pike-Burke Rebeschini 2025 2026` | Confirmed NeurIPS 2025 paper studies nonnegative sparse adversarial costs with $\ell_r$-norm OMD regularizers. |
| 39 | `site:arxiv.org "stochastic shortest path" ("signed" OR "second moment" OR "mixed-sign" OR "stochastic longest path") 2024 OR 2025 OR 2026` | Zero matching 2024–2026 arXiv preprints. |
| 40 | `site:proceedings.mlr.press "stochastic path" OR "stochastic longest path" 2023 OR 2024 OR 2025 OR 2026` | Returned Dann–Wei–Zimmert (ALT 2023, PMLR 201), Di et al. (ICML 2023, PMLR 202), Jafarnia-Jahromi et al. (UAI 2023, PMLR 216); no resolution of Section 3.1. |
| 41 | `"A Unified Algorithm for Stochastic Path Problems" ("open" OR "resolves" OR "improves" OR "R_*" OR "R_max")` | Returned primary paper summaries only; no citing paper claiming resolution. |
| 42 | `"stochastic shortest path" ("S^2 A" OR "burn-in" OR "lower-order term") regret 2022 2023 2024 2025 2026` | Confirmed standard SSP lower-order burn-in literature; no signed-reward known-$R_\star$ characterization. |
| 43 | `"Chen-Yu Wei" 2024 OR 2025 OR 2026 "regret" "MDP" OR "reinforcement learning"` | Verified all 2024–2026 papers by Chen-Yu Wei (ICLR 2024, NeurIPS 2024, COLT 2025, ICLR 2026, NeurIPS 2026, 2026 linear MDP preprint); none resolves Dann–Wei–Zimmert Section 3.1. |

---

## 3. Limitations

Web search indexing cannot rule out private working drafts, unindexed anonymous submissions under blind review, unarchived workshop/seminar notes, or closed OpenReview discussions. Inspection of late-2026 preprints (including `arXiv:2611.11337v1` and `arXiv:2511.12534`) relied on indexed abstracts, venue summaries, and bibliographic metadata. Accordingly, this review certifies that **no matching prior resolution of FRL-387 was located as of December 24, 2026**, while independent human literature review and priority confirmation remain pending.
