# Literature and Novelty Audit · FRL-588

**Audit Date:** 2026-12-24  
**Question:** FRL-588 — *Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?*  
**Target Claim:** In an episodic tabular MDP with $S \ge 5$ states, $A \ge 2$ actions, fixed known start state $x_1$, horizon $H \ge 2 + \lceil \log_A S \rceil$, unknown time-homogeneous transitions, and one deterministic $[0, 1]$-valued reward table $r_h(s, a)$ fixed before exploration whose positive action gaps are all at least a known $\rho \in (0, 1/(HS)]$, do a single algorithm and universal constants $C > 0, b \ge 0$ achieve an $\varepsilon$-optimal policy ($\varepsilon \in (0, \rho)$) with probability at least $1 - \delta$ ($\delta \in (0, 1/4]$) after
$$K \le \left\lceil C \frac{H^2 S A}{\rho \varepsilon}\left[\log\!\left(\frac{e S A H}{\rho \varepsilon \delta}\right)\right]^b \right\rceil$$
episodes of reward-free interaction followed by post-reward planning without further interaction?  
**Novelty Verdict:** **NO MATCHING PRIOR RESOLUTION LOCATED AS OF 2026-12-24** *(provisional; independent human peer review and priority confirmation pending).*

---

## 1. Status of Cited Sources in `question.json`

1. **Wu, Braverman, and Yang (`gaptae`)** — *Gap-Dependent Unsupervised Exploration for Reinforcement Learning*, ICML 2021 RL Theory Workshop (Remark 2, p. 4), `arXiv:2108.05439` (August 2021), published in **AISTATS 2022** (PMLR 151, pp. 4109–4131, March 2022).
   - **What it proves:** Introduces gap-dependent task-agnostic/unsupervised exploration (gap-TAE) with a known lower bound $\rho$ on positive action gaps. Their `UCB-Clip` algorithm (Theorem 1 / Algorithm 2) achieves an $\varepsilon$-optimal randomized policy mixture using $\widetilde{O}(H^3 S A / (\rho \varepsilon) + H^4 S^2 A / \varepsilon)$ episodes, improving worst-case $\widetilde{O}(1/\varepsilon^2)$ dependence to $\widetilde{O}(1/\varepsilon)$. Theorem 2 states an $\Omega(H^2 S A / (\rho \varepsilon))$ lower bound under separate small-gap and confidence cutoffs.
   - **Open problem:** Section 5 (*The $H$ Dependence*, PMLR p. 4116, PDF p. 8) explicitly notes that even in the small-gap regime $\rho \lesssim 1/(HS)$, their upper bound $\widetilde{O}(H^3 S A / (\rho \varepsilon))$ exceeds their lower bound by a factor of $H$. They attribute this gap to relying on a reward-independent Hoeffding-type exploration bonus rather than a variance-adaptive Bernstein-type bonus (which appeared to require value estimates derived from the unseen reward), and explicitly leave tightening the $H$ dependence to $H^2$ as open future work. Web verification confirms neither `arXiv:2108.05439` nor any subsequent publication by Wu, Braverman, or Yang resolves this question.

2. **Li, Yan, Chen, and Fan (`rewardagnosticli`)** — *Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning*, `arXiv:2304.07278v2` (May 2024), COLT 2024, published in *Mathematics of Operations Research* (2026).
   - **What it proves:** Establishes the gap-independent leading sample complexity $\widetilde{O}(H^3 S A / \varepsilon^2)$ simultaneously for a polynomial-size class of fixed reward tables under stage-dependent dynamics in a small-$\varepsilon$ regime.
   - **Why it does not resolve FRL-588:** The rate is completely gap-independent ($1/\varepsilon^2$ rather than $1/(\rho \varepsilon)$) and scales cubically in $H$ for stage-dependent dynamics; it does not address gap-dependent unsupervised exploration or Wu–Braverman–Yang's Section 5 question.

3. **Ridel and Cohen (`improvedrewardagnostic`)** — *Improved Bounds for Reward-Agnostic and Reward-Free Exploration*, `arXiv:2602.16363v2` (February / May 2026), ICML 2026 (PMLR 306).
   - **What it proves:** Improves reward-agnostic exploration to $\widetilde{O}(H^3 S A / \varepsilon^2 + H^4 S^2 A / \varepsilon)$ for a polynomial-size fixed reward class (relaxing Li et al.'s small-$\varepsilon$ restriction) and sharpens uniform reward-free lower bounds under stage-dependent dynamics.
   - **Why it does not resolve FRL-588:** Both upper and lower bounds are gap-independent ($1/\varepsilon^2$) and cubic in $H$; no gap-dependent $H^2 S A / (\rho \varepsilon)$ upper bound is proved.

---

## 2. Distinction from Adjacent Literature

| Research Line | Representative Works | Why It Does Not Resolve FRL-588 |
| --- | --- | --- |
| **Uniform reward-free exploration (time-homogeneous)** | Jin, Krishnamurthy, Simchowitz, Yu (ICML 2020); Kaufmann et al. (ALT 2021, RF-UCRL); Ménard et al. (ICML 2021, RF-Express); Zhang, Du, Ji (ICML 2021, SSTP) | Gap-independent worst-case bounds ($\widetilde{\Theta}(H^2 S^2 A / \varepsilon^2)$ for homogeneous uniform RFE); incurs $S^2$ and $1/\varepsilon^2$ rather than $S$ and $1/(\rho \varepsilon)$. |
| **Gap-dependent online regret (known rewards)** | Simchowitz & Jamieson (NeurIPS 2019); Yang, Yang, Du (ICML 2021); Xu, Ma, Du (NeurIPS 2021); Dann et al. (NeurIPS 2021); Chen, Zhou, Zhang, Fazel, Du (NeurIPS 2025, `arXiv:2506.06521`); Zhang, Zheng, Xue (`arXiv:2510.06647`, Oct 2025) | Learner observes rewards during exploration and adapts sampling directly to the reward's suboptimality gaps; does not apply when rewards are hidden until after exploration. |
| **Gap-dependent PAC / best-policy identification (known rewards)** | Jonsson et al. (NeurIPS 2020); Al Marjani, Garivier, Proutiere (2021); Tirinzoni, Al Marjani, Kaufmann (ICML 2022 / 2023); Wagenmaker, Simchowitz, Jamieson (COLT 2022) | Pure exploration with *known* or observed reward feedback during data collection (including generative-model or active reward-aware BPI); does not handle hidden-reward exploration. |
| **Gap-dependent offline RL** | Wang, Cui, Du (`arXiv:2206.00177`, 2022) and subsequent offline gap-dependent analyses | Assumes a pre-collected offline dataset with concentrability / relative coverage; does not solve the online reward-blind exploration problem or eliminate the $H^3$ factor via time-homogeneous Phase 1 coverage. |
| **Linear / function-approximation RFE & gap-dependent RL** | Wang, Du, Yang, Kakade (`arXiv:2006.11274`, 2020); Wagenmaker et al. (ICML 2022, NeurIPS 2022); Di, Gu et al. (ICML 2024); Zhang et al. (NeurIPS 2025, linear deployment-efficient RFE); Zhang et al. (`arXiv:2602.20297`, Feb/Oct 2026) | Either gap-independent linear RFE ($\widetilde{O}(\text{poly}(d, H)/\varepsilon^2)$) or reward-aware linear gap-dependent regret; none solves tabular gap-dependent unsupervised exploration at $\widetilde{O}(H^2 S A / (\rho \varepsilon))$. |
| **Horizon-free single-task online RL & Markov games / federated RL** | Zhang, Ji, Du (2021); Zhou, Zhang, Fazel, Du (`arXiv:2607.19854`, July 2026); gap-dependent Markov games (2022); federated Q-learning (ICML 2025) | Reward-aware single-task, multi-agent, or federated online regret; does not address reward-blind exploration with a post-revealed gap-bounded reward table. |

Additionally, inspecting `FrontierRL-public/solutions/` confirmed zero existing solution for `FRL-588`, and web searches for `FRL-588`, `"hidden-reward exploration"`, `"damped-coverage"`, or formal Lean 4 proofs of Wu–Braverman–Yang's Section 5 problem returned zero academic hits.

---

## 3. Exact Search Log (46 Queries Executed on 2026-12-24)

All 46 targeted queries were executed on `2026-12-24` using `search_web` across arXiv, OpenReview, PMLR, AISTATS, ICML, NeurIPS, COLT, ALT, ICLR, *Mathematics of Operations Research*, JMLR, *Annals of Statistics*, Semantic Scholar, DBLP, and author pages. All 46 queries returned grounded summaries.

| # | Exact Query | Key Finding |
| --- | --- | --- |
| 1 | `"Gap-Dependent Unsupervised Exploration for Reinforcement Learning" Wu Braverman Yang` | Confirmed AISTATS 2022 (PMLR 151:4109–4131, `arXiv:2108.05439`); `UCB-Clip` attains $\widetilde{O}((H^3 SA/\rho + H^4 S^2 A)/\varepsilon)$. |
| 2 | `"2108.05439" OR "wu22b" "Gap-Dependent Unsupervised Exploration" citing OR citations` | Confirmed bibliographic metadata (`arXiv:2108.05439`, PMLR 151 `wu22b`); no resolving follow-up surfaced. |
| 3 | `"gap-dependent" "unsupervised exploration" OR "reward-free exploration" OR "reward-agnostic" reinforcement learning` | Only Wu–Braverman–Yang (AISTATS 2022) and standard worst-case RFE (Jin et al. 2020) matched. |
| 4 | `"gap-dependent" "reward-free" "H^2" OR "H2" OR "horizon" tabular MDP` | General gap-dependent online regret and standard worst-case RFE; no $H^2 SA/(\rho\varepsilon)$ reward-free theorem. |
| 5 | `"gap-dependent" "reward-agnostic" OR "task-agnostic" reinforcement learning MDP` | Pointed solely back to Wu–Braverman–Yang (AISTATS 2022) and worst-case task-agnostic RL. |
| 6 | `"Wu" "Braverman" "Yang" "2022" "gap-dependent" "reward-free" OR "unsupervised"` | Confirmed AISTATS 2022 paper only; no erratum or sequel improving $H^3$ to $H^2$. |
| 7 | `"Jingfeng Wu" "Lin Yang" OR "Lin F. Yang" "unsupervised exploration" OR "gap-dependent" 2022 2023 2024 2025 2026` | Returned only AISTATS 2022 (`wu22b`); no subsequent joint paper on gap-dependent unsupervised RL. |
| 8 | `"gap-dependent" "exploration" "H^2 S A" OR "H^2SA" OR "SAH^2" reinforcement learning` | Returned Wu–Braverman–Yang's $H^3 S A / (\rho \varepsilon) + H^4 S^2 A / \varepsilon$ bound; no $H^2 S A / (\rho \varepsilon)$ upper bound located. |
| 9 | `"gap-dependent" "reward-free" OR "unsupervised" "reinforcement learning" 2023 2024 2025 2026 arXiv` | Returned `arXiv:2108.05439`, offline RL `arXiv:2206.00177`, and linear online RL `arXiv:2602.20297`; no tabular hidden-reward resolution. |
| 10 | `"gap-dependent" "task-agnostic" OR "reward-agnostic" 2023 2024 2025 2026 arXiv` | Returned Wu–Braverman–Yang (2022), Li–Yan–Chen–Fan (COLT 2024 / MOR 2026), and Zhang–Ma–Singla (NeurIPS 2020). |
| 11 | `"Wu, Braverman" OR "Wu et al., 2022" "gap-dependent" "unsupervised" OR "reward-free" site:arxiv.org` | Matched `arXiv:2108.05439` only; no arXiv paper claiming to close its $H$-factor gap. |
| 12 | `"Gap-Dependent Unsupervised Exploration" site:arxiv.org 2023 OR 2024 OR 2025 OR 2026` | Confirmed `arXiv:2108.05439` and GitHub code (`uuujf/GapExploration`); no later arXiv resolution. |
| 13 | `"Gap-Dependent Unsupervised Exploration" site:proceedings.mlr.press OR site:openreview.net` | Confirmed PMLR 151 and OpenReview listing of Wu–Braverman–Yang (2022) only. |
| 14 | `"reward-free" "suboptimality gap" OR "action gap" "H^2" OR "horizon" 2022 2023 2024 2025 2026` | Returned linear mixture RFE ($\widetilde{O}(H^2 d^2/\varepsilon^2)$), Li et al. (2024), and offline action-gap RL; no tabular gap-dependent unsupervised $H^2$ bound. |
| 15 | `"time-homogeneous" "reward-free" OR "reward-agnostic" "H^2" OR "quadratic" sample complexity MDP` | Returned gap-independent tabular/linear RFE (Jin et al. 2020, Li et al. 2024, Wagenmaker et al. 2022); none gap-dependent. |
| 16 | `"best policy identification" OR "gap-dependent PAC" "reward-free" OR "without rewards" tabular MDP` | Returned RF-UCRL (Kaufmann et al.), Jonsson et al. (2020), Ménard et al. (2020), MR-BPI, Wagenmaker & Jamieson (2022); all distinct settings. |
| 17 | `"UCB-Clip" OR "GapExploration" OR "Gap-Dependent Unsupervised Exploration" "H^2" OR "H^3" OR "H dependence"` | Confirmed `UCB-Clip` clips bonuses at $N \gtrsim H^4 \iota / \rho^2$ and yields $\widetilde{O}((H^3 SA/\rho + H^4 S^2 A)/\varepsilon)$. |
| 18 | `"Vladimir Braverman" "reinforcement learning" "gap-dependent" OR "unsupervised" OR "reward-free" 2022 2023 2024 2025 2026` | Confirmed only AISTATS 2022 (`arXiv:2108.05439`); no newer follow-up by Braverman. |
| 19 | `"Jingfeng Wu" "reinforcement learning" 2022 2023 2024 2025 2026 arXiv` | Confirmed Wu's 2022–2026 publications shifted to deep learning optimization, scaling laws, and in-context learning; RL papers are 2021–2022 only. |
| 20 | `"Lin F. Yang" OR "Lin Yang" "reward-free" OR "unsupervised exploration" OR "gap-dependent" 2022 2023 2024 2025 2026 arXiv` | Returned `arXiv:2108.05439` (AISTATS 2022) and `arXiv:2006.11274` (linear RFE); no resolution of Section 5. |
| 21 | `"2602.16363" Ridel Cohen "gap" OR "gap-dependent" OR "Wu" OR "Braverman"` | Confirmed `arXiv:2602.16363` (Feb/May 2026) studies gap-independent RFE/RAE in time-inhomogeneous MDPs, not gap-TAE. |
| 22 | `"2304.07278" Li Yan Chen Fan "gap-dependent" OR "Wu" OR "Braverman" OR "unsupervised"` | Confirmed `arXiv:2304.07278` (COLT 2024 / MOR 2026) is gap-independent reward-agnostic exploration. |
| 23 | `"RF-Express" Ménard OR "Zhang, Du, Ji" "reward-free" "H^2" OR "time-homogeneous" tabular MDP` | Confirmed RF-Express ($\widetilde{O}(H^3 S^2 A/\varepsilon^2)$) and Zhang–Du–Ji SSTP ($\widetilde{O}(H^2 S^2 A/\varepsilon^2)$ for homogeneous uniform RFE); both gap-independent ($S^2/\varepsilon^2$). |
| 24 | `"gap-dependent" "reward-free" OR "task-agnostic" OR "unsupervised" "AISTATS" OR "ICML" OR "NeurIPS" OR "COLT" OR "ALT" 2023 2024 2025 2026` | Returned only Wu–Braverman–Yang (AISTATS 2022) at the exact intersection; no 2023–2026 conference resolution. |
| 25 | `"gap-dependent" "exploration" "known gap" OR "gap bound" OR "minimum gap" reinforcement learning 2022 2023 2024 2025 2026` | Returned offline RL (Wang–Cui–Du 2022), Wu–Braverman–Yang (2022), Markov games (2022), and federated Q-learning (ICML 2025). |
| 26 | `"gap-dependent" "unsupervised" OR "reward-free" OR "task-agnostic" site:arxiv.org 2024 OR 2025 OR 2026` | Returned linear gap-dependent regret (`arXiv:2602.20297`), Q-learning gap-dependent regret (`arXiv:2510.06647`), autonomous goal-conditioning (`arXiv:2511.04598`), and LLM URLVR; zero tabular gap-TAE papers. |
| 27 | `"Zihan Zhang" "gap-dependent" OR "reward-free" OR "reward-agnostic" 2022 2023 2024 2025 2026 arXiv` | Returned linear deployment-efficient RFE (NeurIPS 2025), variance-aware online regret (`arXiv:2506.06521`, NeurIPS 2025), and horizon-free online regret (`arXiv:2607.19854`, July 2026); none addresses hidden-reward gap-TAE. |
| 28 | `"Wagenmaker" OR "Simchowitz" OR "Jamieson" "gap-dependent" "reward-free" OR "policy identification" 2022 2023 2024 2025 2026` | Returned COLT 2022 (reward-aware instance-dependent PAC), ICML 2022 (linear RFE), and NeurIPS 2022 (linear BPI); none addresses tabular gap-TAE. |
| 29 | `"Tirinzoni" OR "Al Marjani" OR "Kaufmann" OR "Ménard" "gap-dependent" "reward-free" OR "pure exploration" 2022 2023 2024 2025 2026` | Returned adaptive RFE (Kaufmann et al.) and reward-aware instance-optimal PAC (Tirinzoni et al.); none resolves FRL-588. |
| 30 | `"Christoph Dann" OR "Haipeng Luo" OR "Haoyu Wei" OR "Qiwei Di" "gap-dependent" "reward-free" OR "unsupervised" 2022 2023 2024 2025 2026` | Returned Dann et al. (NeurIPS 2021 online regret) and Di et al. (ICML 2024 general function-approx RFE); none resolves FRL-588. |
| 31 | `"Removing the Uniform-Coverage Floor" "Gap-Dependent Offline RL" OR "2206.00177"` | Confirmed offline RL line (`arXiv:2206.00177` and $H^3$ offline VI-LCB coverage-floor removal); distinct from online hidden-reward exploration. |
| 32 | `"FRL-588" OR "hidden-reward exploration" OR "damped-coverage" "gap-dependent" OR "quadratic horizon"` | Zero academic or formal-proof hits matching FRL-588 or Algorithm 1. |
| 33 | `"post-revealed reward" OR "post-revealed" "gap" "exploration" reinforcement learning` | Pointed exclusively to Wu–Braverman–Yang (AISTATS 2022). |
| 34 | `"H^3SA" OR "H^3 S A" "H^4S^2A" OR "H^4 S^2 A" "gap" reinforcement learning` | Matched Wu–Braverman–Yang's $\widetilde{O}((H^3 SA/\rho + H^4 S^2 A)/\varepsilon)$ bound and unrelated MARL sharp analyses. |
| 35 | `"gap-dependent" "unsupervised exploration" site:arxiv.org OR site:openreview.net 2023 OR 2024 OR 2025 OR 2026` | Returned only Wu–Braverman–Yang (AISTATS 2022 / `arXiv:2108.05439`). |
| 36 | `"reward-free" OR "reward-agnostic" "gap-dependent" site:arxiv.org "2606" OR "2607" OR "2608" OR "2609" OR "2610" OR "2611" OR "2612"` | Confirmed zero matching arXiv preprints in June–December 2026 (`2606`–`2612`). |
| 37 | `"gap-dependent" "tabular MDP" "sample complexity" site:arxiv.org 2025 OR 2026` | Returned only reward-aware online regret papers `arXiv:2506.06521` (NeurIPS 2025) and `arXiv:2510.06647` (Oct 2025). |
| 38 | `"gap-dependent" "reward-free" "NeurIPS 2025" OR "ICML 2025" OR "COLT 2025" OR "ICML 2026" OR "COLT 2026" OR "NeurIPS 2026" OR "AISTATS 2026"` | Zero 2025–2026 conference proceedings paper resolving gap-dependent reward-free/unsupervised $H^2$ complexity. |
| 39 | `"time-homogeneous" "gap-dependent" "exploration" OR "sample complexity" tabular MDP 2022 2023 2024 2025 2026` | Returned reward-aware variance-aware online regret and Adaptive Multi-Step Bootstrap (AMB); none addresses hidden-reward exploration. |
| 40 | `"1/(\rho \epsilon)" OR "1/(rho epsilon)" OR "H^2SA/(rho" "reward-free" OR "unsupervised" OR "task-agnostic" MDP` | Matched only Wu–Braverman–Yang (AISTATS 2022) with cubic $H^3 S A / (\rho \varepsilon)$. |
| 41 | `"Gap-Dependent Unsupervised Exploration" "The H Dependence" OR "Remark 2" OR "open problem" OR "future work"` | Directly verified Wu–Braverman–Yang Section 5 (*The $H$ Dependence*): authors note their Hoeffding-bonus upper bound is loose by a factor of $H$ for $\rho \lesssim 1/(HS)$ and leave tightening $H$ to future work. |
| 42 | `"Non-asymptotic" OR "Minimax" "gap-dependent" "task-agnostic" OR "unsupervised" "MDP" 2022 2023 2024 2025 2026` | Returned Wu–Braverman–Yang (2022) and Li et al. (MOR 2026, gap-independent); no non-asymptotic gap-TAE $H^2$ paper found. |
| 43 | `"Gap-Dependent Unsupervised Exploration for Reinforcement Learning" "Bernstein" OR "tightening" OR "H^2"` | Reconfirmed Wu–Braverman–Yang explicitly state Bernstein bonuses appeared infeasible during reward-blind exploration, leaving the $H$-factor gap open. |
| 44 | `"icml2021_rltheory" "40.pdf" OR "Gap-Dependent Unsupervised Exploration" "Remark 2"` | Verified Remark 2 of Wu–Braverman–Yang (ICML 2021 RL Theory Workshop / AISTATS 2022): for $\rho \lesssim 1/(HS)$, `UCB-Clip` gives $\widetilde{O}(H^3 S A / (\rho \varepsilon))$ vs. Theorem 2's $\Omega(H^2 S A / (\rho \varepsilon))$. |
| 45 | `"reward-free" OR "task-agnostic" "gap-dependent" "JMLR" OR "Mathematics of Operations Research" OR "Annals of Statistics" 2022 2023 2024 2025 2026` | Returned Li–Yan–Chen–Fan (MOR 2026, gap-independent) and Wu–Braverman–Yang (AISTATS 2022); zero journal resolution of FRL-588. |
| 46 | `"cumulative variance" "V^*" "H^2" "arbitrary policy" OR "any policy" tabular MDP Bernstein` | Confirmed standard LTV / Bernstein bounds along optimal or online policies (Azar et al. 2017 and monographs); no prior work combining a policy-independent cumulative variance identity with damped-coverage Phase 1 and backward gap induction for hidden-reward exploration. |

*(Audit log count: 46 targeted `search_web` queries executed across 6 batches on 2026-12-24; 46/46 returned grounded summaries.)*
