# Literature and Novelty Audit · FRL-160

**Audit Date:** 2026-12-24  
**Question:** FRL-160 — *Can exploration before seeing any rewards avoid a burn-in cost?*  
**Target Claim:** In an episodic tabular MDP with unknown stage-dependent dynamics and fixed unknown initial distribution, can a reward-agnostic learner achieve total episode complexity $N \le \widetilde{O}(S A H^3 / \varepsilon^2)$ (including all preliminary exploration, with zero additive burn-in term) uniformly over all $\varepsilon, \delta \in (0, 1)$ for any fixed list $\mathcal{R}$ of $M \le \mathrm{poly}(S, A, H)$ deterministic $[0, 1]$-valued rewards revealed only after exploration?  
**Novelty Verdict:** **NO MATCHING PRIOR RESOLUTION LOCATED AS OF 2026-12-24** *(provisional; independent human peer review and priority confirmation pending).*

---

## 1. Status of Cited Sources in `question.json`

1. **Li, Yan, Chen, and Fan (`rewardagnosticli`)** — *Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning*, `arXiv:2304.07278v1` (April 14, 2023), `arXiv:2304.07278v2` (May 23, 2024), COLT 2024, published in *Mathematics of Operations Research* (August 2026).
   - **What it proves:** Establishes the first minimax-optimal leading sample rate $\widetilde{O}(SAH^3/\varepsilon^2)$ for a fixed polynomial-size list of rewards (and $\widetilde{O}(S^2 A H^3/\varepsilon^2)$ for uniform reward-free exploration), **provided $\varepsilon$ is sufficiently small** so that the preliminary exploration cost is dominated by the leading term (Theorem 1, Eq. (46)).
   - **Open problem:** Section 8 (Discussion, p. 29 of v1 / p. 30 of v2) explicitly highlights the burn-in / small-$\varepsilon$ requirement as open. Web verification confirms the August 2026 *Mathematics of Operations Research* publication retains the "provided $\varepsilon$ is sufficiently small" requirement and does not resolve FRL-160.

2. **Ridel and Cohen (`rewardagnosticridel`)** — *Improved Bounds for Reward-Agnostic and Reward-Free Exploration*, `arXiv:2602.16363` (submitted February 2026, revised May 2026), ICML 2026 (PMLR 306).
   - **What it proves:** Substantially relaxes Li et al.'s small-$\varepsilon$ restriction via an online-learning exploration procedure with synthetic rewards, and closes upper/lower bounds for time-inhomogeneous uniform reward-free exploration.
   - **Remaining gap:** Its full episode complexity (Proposition 3.1 + Algorithm 1 + Theorem 5.1, counting policy-cover construction) still incurs an additive burn-in term of order $\widetilde{O}(S^2 A H^4 / \varepsilon)$ on top of $\widetilde{O}(SAH^3/\varepsilon^2)$. No follow-up preprint removing this term was located through December 24, 2026.

3. **Chen and Zhang (`multirewardchen`)** — *Optimal Multi-Reward Reinforcement Learning*, `arXiv:2609.36486v1` (September 29, 2026).
   - **What it proves:** Achieves the burn-in-free minimax episode complexity $\widetilde{O}((SAH^3/\varepsilon^2)\log M)$ across all accuracy levels **when the reward list $\{r^1, \dots, r^M\}$ is known during exploration** (combining reward-switching MVP, fresh replay evaluation, and gap-based multiplicative weights).
   - **Open problem:** Explicitly asks in its Discussion (p. 10) whether the delayed-list (reward-agnostic) model can attain the same burn-in-free $\widetilde{O}(SAH^3/\varepsilon^2)$ rate. No `v2` revision or citing follow-up appeared between September 29 and December 24, 2026.

---

## 2. Distinction from Adjacent Literature

| Research Line | Representative Works | Why It Does Not Resolve FRL-160 |
| --- | --- | --- |
| **Uniform reward-free exploration** | Jin, Krishnamurthy, Simchowitz, Yu (ICML 2020); Kaufmann et al. (ALT 2021, RF-UCRL); Ménard et al. (ICML 2021, RF-Express); Zhang, Du, Ji (ICML 2021, SSTP); Ridel & Cohen (ICML 2026) | Allows arbitrary/adversarial reward chosen after seeing data; suffers unavoidable $\Omega(S^2 A H^3/\varepsilon^2)$ (inhomogeneous) / $\Omega(S^2 A H^2/\varepsilon^2)$ (homogeneous) state-space dependence, explicitly excluded by FRL-160's boundary clause. |
| **Task-agnostic exploration** | Zhang, Ma, Singla (NeurIPS 2020, `UCBZero`, `arXiv:2006.09543`) | Achieves $\widetilde{O}(SAH^5/\varepsilon^2)$ for $M$ tasks—suboptimal by a factor of $H^2$ in the leading rate. |
| **Burn-in-free single-task online RL** | Zhang, Chen, Lee, Du (COLT 2024, *Settling the Sample Complexity of Online RL*); Zhou, Zhang, Fazel, Du (`arXiv:2607.19854`, July 2026) | Reward function is known throughout exploration; neither algorithm explores reward-agnostically for a delayed list of $M$ tasks. |
| **Burn-in-free model-based offline RL** | Li, Shi, Chen, Chi, Wei (*Annals of Statistics* 2024, `arXiv:2204.05275`) | Introduces two-fold subsampling and VI-LCB for a *given* offline dataset under concentrability, without online reward-agnostic data collection or policy-cover construction. |
| **Model-free Q-learning burn-in reduction (single-task)** | Jin et al. (NeurIPS 2018); Zhang, Zhou, Ji (NeurIPS 2020, UCB-Advantage); Li, Shi, Chen, Chi (*Information and Inference* 2023, `arXiv:2110.04645`) | Single known reward online regret minimization; still incurs polynomial burn-in for Q-learning and does not handle delayed multi-reward planning or clipped hitting-probability dyadic shells. |
| **Hybrid RL with reward-agnostic fine-tuning** | Li, Zhan, Lee, Chi, Chen (NeurIPS 2023, `arXiv:2305.10282`) | Assumes access to an offline dataset alongside online interactions; does not remove the online-only burn-in cost. |
| **Linear, kernel, or cooperative multi-agent RFE** | Wagenmaker et al. (ICML 2022); Zhang et al. (NeurIPS 2025, deployment-efficient linear RFE); kernel RFE (`arXiv:2502.07715`, AISTATS 2025); Barnea (`arXiv:2602.01453`, Feb 2026) | Different structural or multi-agent models; none establishes burn-in-free $\widetilde{O}(SAH^3/\varepsilon^2)$ tabular reward-agnostic exploration. |
| **Average-reward / span-agnostic / suffix-imitation RL** | Chen, Chen, Si, Wang (Jan 2026); `arXiv:2502.11238` (2025); `arXiv:2603.03778` (Mar 2026) | Different objectives (average-reward contraction, span-agnostic single-task, or imitation learning with explicit burn-in discard). |

Additionally, checking `FrontierRL-public/solutions/` confirmed zero existing solution for `FRL-160`, and web searches for Lean 4 formalizations or public proof announcements of burn-in-free reward-agnostic exploration returned zero hits.

---

## 3. Exact Search Log (44 Queries Executed on 2026-12-24)

All searches were executed on `2026-12-24` using `search_web` across arXiv, OpenReview, PMLR, COLT, ICML, NeurIPS, ICLR, ALT, AISTATS, INFORMS (*Mathematics of Operations Research*), *Annals of Statistics*, Semantic Scholar, and author pages (`43` queries returned full summaries; `1` query—#26—returned a transient tool generation error and was superseded by queries #27, #37, #41).

| # | Exact Query | Key Finding |
| --- | --- | --- |
| 1 | `"2304.07278" "Minimax-Optimal Reward-Agnostic Exploration"` | Confirmed Li–Yan–Chen–Fan (COLT 2024, `arXiv:2304.07278`); minimax leading rate only for small $\varepsilon$. |
| 2 | `"Improved Bounds for Reward-Agnostic and Reward-Free Exploration" Ridel Cohen` | Confirmed Ridel & Peled-Cohen (`arXiv:2602.16363`, ICML 2026); relaxes $\varepsilon$ constraint but retains additive $S^2 A H^4/\varepsilon$ burn-in. |
| 3 | `"Optimal Multi-Reward Reinforcement Learning" "Zijun Chen" OR "Zihan Zhang" OR "2609.36486"` | Confirmed Chen & Zhang (`arXiv:2609.36486`, Sept 2026); burn-in-free only when rewards are **known during exploration**. |
| 4 | `"reward-agnostic exploration" "burn-in" reinforcement learning` | General overview matching Li et al. and Ridel–Cohen; no zero-burn-in reward-agnostic resolution. |
| 5 | `"reward-agnostic" "reinforcement learning" "SAH^3" OR "SAH3" 2024 2025 2026` | Returned Li et al. (COLT 2024); no subsequent paper achieving burn-in-free $SAH^3/\varepsilon^2$ reward-agnostically. |
| 6 | `"reward-agnostic" "tabular" MDP sample complexity 2025 2026 arXiv` | Returned Li et al. and Ridel–Cohen (`arXiv:2602.16363`); no late-2026 resolution. |
| 7 | `"reward-agnostic" "Q-learning" OR "model-free" exploration MDP` | No paper combining monotone Bernstein Q-learning + dyadic hitting-probability shells for burn-in-free reward-agnostic RL. |
| 8 | `"reward-agnostic exploration" OpenReview OR ICML OR NeurIPS OR COLT 2025 2026` | Only Ridel & Cohen (ICML 2026) matched; no subsequent conference resolution. |
| 9 | `"2602.16363" OR "ridel26a" OR "Ridel" "reward-agnostic" citing OR follow-up 2026` | Confirmed `arXiv:2602.16363` (Feb/May 2026, ICML 2026); no citing paper removing its $S^2 A H^4/\varepsilon$ burn-in. |
| 10 | `"2609.36486" OR "Optimal Multi-Reward Reinforcement Learning" "reward-agnostic" OR "burn-in"` | Confirmed Sept 2026 preprint requires known rewards during exploration; no follow-up resolving delayed list. |
| 11 | `"task-agnostic exploration" OR "reward-agnostic exploration" "burn-in" arXiv 2025 2026` | Returned Li et al., Ridel–Cohen, hybrid RL; no online burn-in-free reward-agnostic algorithm. |
| 12 | `"reward-free exploration" "burn-in" "SAH^3" OR "S^2AH^3" OR "S^2 A H^4" 2024 2025 2026` | Confirmed Jin et al. (2020), Li et al. (2024), and burn-in literature; no resolution of FRL-160. |
| 13 | `"Settling the Sample Complexity of Online Reinforcement Learning" Zhang Chen Lee Du COLT 2024 burn-in` | Confirmed COLT 2024 single-task online RL burn-in elimination via modified MVP (requires known reward during exploration). |
| 14 | `"Gen Li" "Yuxin Chen" "reward-agnostic" OR "burn-in" 2024 2025 2026 arXiv` | Identified Li et al. *Mathematics of Operations Research* (2026), hybrid RL (`arXiv:2305.10282`), offline RL (*Annals of Statistics* 2024), model-free RL (*Information and Inference* 2023). |
| 15 | `"Zihan Zhang" "reward-free" OR "reward-agnostic" OR "multi-reward" 2025 2026 arXiv` | Confirmed `arXiv:2609.36486` (known-reward multi-reward RL) and `arXiv:2607.19854` (single-task horizon-free RL). |
| 16 | `"Alon Cohen" OR "Oran Ridel" "reward-agnostic" OR "reward-free" 2026 arXiv` | Only `arXiv:2602.16363` (ICML 2026); no newer 2026 follow-up. |
| 17 | `"Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning" "Mathematics of Operations Research" 2026` | Confirmed Aug 2026 journal publication of Li–Yan–Chen–Fan still explicitly assumes $\varepsilon$ sufficiently small. |
| 18 | `"reward-agnostic" site:arxiv.org 2026` | Only Ridel & Cohen (`arXiv:2602.16363`) returned for 2026 reward-agnostic MDP exploration. |
| 19 | `"reward-free" "burn-in" site:arxiv.org 2025 OR 2026` | Returned `arXiv:2603.03778` (suffix imitation) and `arXiv:2607.19854` (horizon-free online RL); no FRL-160 resolution. |
| 20 | `"policy cover" "tabular MDP" "burn-in" OR "SAH^3" 2024 2025 2026` | General policy-cover and burn-in RL references; no burn-in-free reward-agnostic tabular theorem. |
| 21 | `"two-fold subsampling" "VI-LCB" OR "reward-agnostic" OR "reward-free"` | Confirmed origin in Li et al.'s offline RL and hybrid RL papers; no burn-in-free reward-agnostic synthesis with MBQ + dyadic shells. |
| 22 | `"reward-agnostic" "without burn-in" OR "burn-in-free" OR "no burn-in" OR "zero burn-in"` | Confirmed open status of removing burn-in across the full $\varepsilon \in (0, 1)$ range. |
| 23 | `"multi-reward" "reinforcement learning" "without knowing" OR "revealed after" OR "delayed" 2025 2026` | Returned delayed-feedback multi-agent/DOMDP/MORLAIF papers; unrelated to tabular reward-agnostic sample complexity. |
| 24 | `"burn-in" "tabular" "MDP" "exploration" site:arxiv.org 2026` | General online RL burn-in context; no burn-in-free reward-agnostic paper located. |
| 25 | `"Reward-Free Exploration for Reinforcement Learning" Jin Krishnamurthy Simchowitz Yu "Ménard" "RF-Express" "Zhang" 2020 2021` | Confirmed baseline uniform RFE bounds ($S^2 A \mathrm{poly}(H)/\varepsilon^2$). |
| 26 | `"Reward-Free" "MDP" site:arxiv.org "2610" OR "2611" OR "2612"` | Transient tool error (`no summary returned`); re-queried cleanly in #27, #31, #33. |
| 27 | `"reward-agnostic" site:arxiv.org "2610" OR "2611" OR "2612" OR "2609"` | Zero matching late-2026 (`2609`–`2612`) arXiv preprints for `"reward-agnostic"`. |
| 28 | `"Almost Optimal Model-Free Reinforcement Learning" "Reference-Advantage" Zhang Zhou Ji "burn-in"` | Confirmed NeurIPS 2020 UCB-Advantage (single known reward, nonzero burn-in). |
| 29 | `"Reward-Free RL is No Harder Than Reward-Aware RL" Wagenmaker Simchowitz Jamieson OR "Task-Agnostic" Zhang Du Ji` | Confirmed ICML 2022 linear-MDP result (distinct from tabular $S A H^3/\varepsilon^2$). |
| 30 | `"reward-agnostic" OR "reward-free" "clipped" "hitting probability" OR "dyadic" MDP exploration` | Only continuous/metric-space dyadic discretization; no tabular clipped-Bellman hitting-probability dyadic cancellation. |
| 31 | `"reward-agnostic" "NeurIPS 2026" OR "ICLR 2026" OR "COLT 2026" OR "ALT 2026"` | Returned ICLR 2026 LLM rubric-agnostic modeling (`mR3`) and ICML 2026 Ridel–Cohen; no burn-in-free resolution. |
| 32 | `"FRL-160" OR "burn-in-free reward-agnostic" OR "Monotone Bernstein Q-Learning" Lean OR arXiv` | Zero academic or formal-proof matches. |
| 33 | `"Task-Agnostic Exploration in Reinforcement Learning" Xuezhou Zhang Ma Singla NeurIPS 2020` | Confirmed `UCBZero` ($\widetilde{O}(SAH^5/\varepsilon^2)$). |
| 34 | `"Yuling Yan" OR "Jianqing Fan" "reward-agnostic" OR "reward-free" 2025 2026 arXiv` | Only `arXiv:2304.07278` and its journal appearance; no newer burn-in-free follow-up. |
| 35 | `"Laixi Shi" OR "Yuejie Chi" "reward-agnostic" OR "reward-free" OR "burn-in" 2025 2026 arXiv` | Only `arXiv:2110.04645` and `arXiv:2305.10282`; no newer burn-in-free reward-agnostic paper. |
| 36 | `"Zijun Chen" "reinforcement learning" 2026 arXiv` | Confirmed average-reward Q-learning (Jan 2026), `arXiv:2609.36486` (Sept 2026, known-reward multi-reward RL), and LLM LongR; no delayed-list paper. |
| 37 | `"reward-free exploration" "2026" "tabular" "MDP" arXiv` | Returned Ridel & Cohen (`arXiv:2602.16363`) and Barnea (`arXiv:2602.01453`, cooperative multi-agent horizon threshold). |
| 38 | `"reward-agnostic" "2025" OR "2026" "MDP" "episodes" OR "sample complexity"` | Returned Ridel & Cohen (ICML 2026), Li et al. (MOR 2026), Zhang et al. (NeurIPS 2025 linear RFE), `UCBZero`. |
| 39 | `"monotonic" OR "monotone" "Bernstein" "VI-LCB" OR "offline RL" "variance" operator` | Standard offline VI-LCB references (Li et al. *Annals of Statistics* 2024); no exact $g_a(p, V) = p^\top V - \sqrt{a\,\mathrm{Var}_p(V)+a^2 H^2}$ monotone Bernstein VI-LCB combined with MBQ. |
| 40 | `"On the Sample Complexity of" "Reward-Free" OR "Reward-Agnostic" OR "Multi-Reward" 2025 2026 arXiv` | Returned kernel RFE (`arXiv:2502.07715`), span-agnostic average-reward (`arXiv:2502.11238`), semi-supervised MOL (`arXiv:2508.17152`). |
| 41 | `"reward-free" "tabular" "sample complexity" arXiv October OR November OR December 2026` | Zero matching late-2026 (`Oct`–`Dec 2026`) arXiv preprints. |
| 42 | `"Q-learning" "reward-free" OR "reward-agnostic" "episodic" MDP 2023 2024 2025 2026` | Returned Li et al., Agrawal & Agrawal (2024/2025), Jin et al. (AISTATS 2024), `UCBZero`; no burn-in-free reward-agnostic Q-learning proof. |
| 43 | `"Minimax-Optimal Reward-Agnostic Exploration" "burn-in" OR "small" "epsilon" Li Yan Chen Fan` | Reconfirmed small-$\varepsilon$ constraint in Li et al. (COLT 2024 / MOR 2026) and partial relaxation by Ridel–Cohen (ICML 2026). |
| 44 | `"reward-free" "minimax" "S^2AH^3" OR "SAH^3" "Chen" OR "Zhang" OR "Li" 2025 2026` | Reconfirmed baseline minimax rates; no prior burn-in-free reward-agnostic tabular theorem located. |

*(Count note: 44 total search calls executed across 6 batches; 43 returned full results and 1 transient error was superseded by follow-up queries.)*
