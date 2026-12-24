# Literature and Novelty Audit · FRL-555

- **Audit date:** 2026-12-24
- **Question:** FRL-555 v1 (*"Can one dataset serve all reward weights at quadratic horizon cost?"*, Edition 2026.20)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related 2020–2026 Literature

### Primary Source (`wupickyfinal`)
- **Jingfeng Wu, Vladimir Braverman, and Lin F. Yang (2021).** *Accommodating Picky Customers: Regret Bound and Exploration Complexity for Multi-Objective Reinforcement Learning.* arXiv:2011.13034v2 (2021-06-08), arXiv:2011.13034v3 (2021-10-27); published in *Advances in Neural Information Processing Systems (NeurIPS 2021)* (`https://arxiv.org/abs/2011.13034`).
- **Closest theorems and exact mismatch:**
  - *Theorem 1 (p. 6):* In the **online** setting where a preference vector $w^k$ is announced before each episode, `MO-UCB` achieves regret $\widetilde{O}\!\left(\sqrt{\min\{d, S\} H^2 S A K}\right)$ via Bernstein bonuses. This does not solve preference-free exploration, where one dataset must serve all $w \in \Delta_d$ simultaneously without observing weights during exploration.
  - *Theorem 3 (p. 8) and Appendix C, Theorem 8 (p. 26):* In the **preference-free** setting with stationary transitions and known stage-dependent rewards $r_h \in [0, 1]^d$, `PF-UCB` achieves $\widetilde{O}\!\left(\frac{\min\{d, S\} H^3 S A}{\varepsilon^2} + \frac{H^2 S^2 A}{\varepsilon}\right)$ episodes using Hoeffding bonuses—leaving an extra factor of $H$ in the leading term.
  - *Section 4.2, Remark 3 (p. 8):* Explicitly leaves removing this extra factor of $H$ to obtain quadratic horizon scaling $H^2$ in preference-free exploration as an open problem.
- **Follow-up by the same authors:** Jingfeng Wu, Vladimir Braverman, and Lin F. Yang (AISTATS 2022, arXiv:2108.05439), *Gap-Dependent Unsupervised Exploration for Reinforcement Learning*. Addresses gap-dependent single-reward task-agnostic RL with bound $\widetilde{O}\!\left(\frac{1}{\varepsilon}\left(\frac{H^3 S A}{\rho} + H^4 S^2 A\right)\right)$ parameterized by a suboptimality gap $\rho > 0$; does not address worst-case quadratic-horizon preference-free MORL.

### Closely Related Stationary Reward-Free, Multi-Reward, and MORL Literature (2020–2026)

1. **Zihan Zhang, Simon S. Du, and Xiangyang Ji (ICML 2021, PMLR 139:12402–12412, arXiv:2006.13421; `zhangstationaryrfe`).** *Nearly Optimal Reward-Free Reinforcement Learning.*
   - **Closest result:** `SSTP` achieves $\widetilde{O}(S^2 A / \varepsilon^2)$ episodes for arbitrary reward tables under stationary transitions when total cumulative return is bounded by $1$; rescaling to per-step rewards in $[0, 1]$ (total return $\le H$) yields $\widetilde{O}(S^2 A H^2 / \varepsilon^2)$ episodes.
   - **Exact mismatch:** Matches the FRL-555 target only when $d \ge S$ (where $\min\{d, S\} = S$). When $d < S$, it does not exploit the known $d$-dimensional reward table and incurs an unnecessary factor of $S / d$ in the leading $1/\varepsilon^2$ term.

2. **Zijun Chen and Zihan Zhang (Sept 2026, arXiv:2609.36486v1; `multirewardchen`).** *Optimal Multi-Reward Reinforcement Learning.*
   - **Closest result:** Achieves $\widetilde{O}\!\left(\frac{S A H^3 \log M}{\varepsilon^2}\right)$ episodes (with no burn-in term) for a known finite list of $M$ scalar reward functions via reward-switching MVP, sealed replay, and gap-based multiplicative weights.
   - **Exact mismatch:** Operates in **non-stationary** (stage-dependent transition) episodic MDPs, where the minimax horizon scaling is $H^3$ rather than $H^2$. Even if combined with a simplex $\varepsilon$-net of size $M \approx (dH/\varepsilon)^d$ ($\log M = \widetilde{O}(d)$), its bound remains $H^3$ (not $H^2$) and does not saturate at $\min\{d, S\}$ for $d > S$.

3. **Yue Wang (Nov 2026, arXiv:2611.05562v1; `wanggenerativemorl`).** *Near-Minimax Sample Complexity for Multi-Objective Reinforcement Learning under Generative Models.*
   - **Closest result:** Establishes $\widetilde{\Theta}\!\left(\frac{S A H^3}{\varepsilon^2}\min\{S, \log(em)\}\right)$ transition queries (with effective horizon $H = (1 - \gamma)^{-1}$) for simultaneous $\varepsilon$-optimality across the convex hull of $m$ rewards in **discounted infinite-horizon MDPs with a generative model (simulator)**, and critiques Lemma 12 of Wu et al. (2021) on its $\ell_1$ normalization.
   - **Exact mismatch:** Uses direct state-action simulator access in discounted infinite-horizon MDPs rather than online episodic exploration from a fixed reset state $x_1$ in finite-horizon stationary MDPs. (As noted in `manuscript.md` Section 8, Wang's critique leaves open whether the episodic lower bound scales with $\min\{\log(ed), S\}$ rather than $\min\{d, S\}$, which is separate from FRL-555's affirmative upper-bound question.)

4. **Gen Li, Yuling Yan, Yuxin Chen, and Jianqing Fan (COLT 2024, arXiv:2304.07278).** *Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning.*
   - **Closest result:** Achieves $\widetilde{O}(S A H^3 \log(N) / \varepsilon^2)$ for $N$ rewards and $\widetilde{O}(S^2 A H^3 / \varepsilon^2)$ for reward-free exploration.
   - **Exact mismatch:** Non-stationary transitions with cubic $H^3$ horizon scaling (intrinsic to non-stationary MDPs).

5. **Sobhan Miryoosefi and Chi Jin (ICML 2022, arXiv:2107.05216).** *A Simple Reward-free Approach to Constrained Reinforcement Learning.*
   - **Closest result:** Achieves $\widetilde{O}\!\left(\frac{\min\{d, S\} H^4 S A}{\varepsilon^2}\right)$ episodes for tabular vector-valued MDPs (VMDPs), Blackwell approachability, and constrained RL.
   - **Exact mismatch:** Quartic $H^4$ horizon scaling in non-stationary MDPs—two factors of $H$ above FRL-555's $H^2$ target.

6. **Other 2020–2026 Reward-Free, Multi-Objective, and Single-Objective Foundations Checked:**
   - **Jin, Krishnamurthy, Simchowitz, and Yu (ICML 2020)**, *Reward-Free Exploration for Reinforcement Learning*; **Kaufmann et al. (ALT 2021)**, *Adaptive Reward-Free Exploration* (`RF-UCRL`, $H^4 S^2 A / \varepsilon^2$); **Ménard et al. (ICML 2021, arXiv:2007.13442)**, *Fast Active Learning for Pure Exploration in Reinforcement Learning* (`RF-Express`, $H^3 S^2 A / \varepsilon^2$); **Xuezhou Zhang, Simon S. Du, and Xiangyang Ji (NeurIPS 2020, arXiv:2006.09497)**, *Task-Agnostic Exploration in Reinforcement Learning* (`UCBZero`, $H^5 S A \log N / \varepsilon^2$): all address non-stationary transitions and/or suffer $H^3$–$H^5$ or $S^2$ scaling without $\min\{d, S\} H^2$.
   - **Mingxi Hu and Meiling Yu (ICML 2026)**, *Near-Minimax Multi-Objective RL under Predictable Adversarial Preferences and Preference-Free Exploration in Linear MDPs*: linear MDP function approximation with non-stationary transitions and feature-dimension rate $\widetilde{O}(d_{\mathrm{feat}}^2 U_{\mathrm{ret}}^2 / \varepsilon^2)$ (which specializes to $S^2 A^2$ rather than $\min\{d, S\} S A$ in tabular MDPs).
   - **Shuang Qiu, Dake Zhang, Rui Yang, Boxiang Lyu, and Tong Zhang (2024)**, *Traversing Pareto Optimal Policies: Provably Efficient Multi-Objective Reinforcement Learning*: Tchebycheff scalarization and min-max-max UCB for non-convex Pareto fronts, distinct setting and bound.
   - **Ying-Tu Chen, Wei Hung, Bing-Shu Wu, Ping-Chun Hsieh et al. (ICLR 2026, arXiv:2604.24532)**, *A Reward-Free Viewpoint on Multi-Objective Reinforcement Learning*: empirical deep MORL method using RFRL as an auxiliary task on MO-Gymnasium benchmarks; no tabular $\widetilde{O}(\min\{d, S\} H^2 S A / \varepsilon^2)$ proof.
   - **Tiancheng Yu, Yi Tian, Jingzhao Zhang, and Suvrit Sra (ICML 2021, arXiv:2102.03192)**, *Provably Efficient Algorithms for Multi-Objective Competitive RL*: Blackwell approachability in vector-valued Markov games.
   - **Ni Mu, Yao Luan, and Qing-Shan Jia (arXiv:2507.14066)**, *Preference-based Multi-Objective Reinforcement Learning*; **Peter Chen, Xiaopeng Li, Xi Chen, and Tianyi Lin (ICML 2026, arXiv:2602.02495)**, *Reward-free Alignment for Conflicting Objectives*; **arXiv:2311.02544** (AAMAS, model-based planning for nonlinear ESR): distinct models (preference-based/LLM alignment or known-model planning).
   - **Zihan Zhang et al. (NeurIPS 2025)**, *Deployment Efficient Reward-Free Exploration with Linear Function Approximation*: linear MDP deployment-efficiency focus.
   - **Classical single-objective stationary foundations:** Azar, Osband, and Munos (ICML 2017, `UCBVI`, $\widetilde{O}(\sqrt{H^2 S A K} + H^2 S^2 A)$) and Zhang, Ji, and Du (COLT 2021, `MVP`, $\widetilde{O}(\sqrt{S A K} + S^2 A)$ for unit total return). Both apply to a single fixed scalar reward rather than simultaneous preference-free optimality over the continuous simplex $\Delta_d$.

### Public Solutions and Automated Proof Registries
- Verified zero overlap in public `solutions/FRL-555*` (no existing solution directory or entry).
- Targeted web searches across arXiv, OpenReview, DBLP, PMLR, and public formal-proof registries located no prior published proof or Lean formalization of FRL-555.

---

## 2. Search Log (2026-12-24)

All 46 queries below were executed via web search on 2026-12-24:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Accommodating Picky Customers" "Wu" "Braverman" "Yang" "2011.13034"` | Confirmed arXiv:2011.13034 and NeurIPS 2021 primary source. |
| 2 | `"preference-free" "multi-objective reinforcement learning" "sample complexity" OR "H^2" OR "stationary"` | Returned Wu et al. (NeurIPS 2021) with $H^2$ online regret and $H^3$ preference-free exploration, plus Pareto convexity/stationarity literature. |
| 3 | `"PF-UCB" "multi-objective" OR "preference-free" "sample complexity" 2022 OR 2023 OR 2024 OR 2025 OR 2026` | Returned only Wu et al. (2021); no follow-up tightening `PF-UCB` from $H^3$ to $H^2$. |
| 4 | `"Accommodating Picky Customers" cited OR citing "preference-free" OR "multi-objective" 2022..2026` | Surfaced Qiu et al. (2024) Pareto traversal and Wang (2026) generative-model MORL. |
| 5 | `"Optimal Multi-Reward Reinforcement Learning" "Zijun Chen" OR "Zihan Zhang" OR "2609.36486"` | Verified arXiv:2609.36486 achieves $\widetilde{O}(SA H^3 \log M / \varepsilon^2)$ for finite $M$ rewards in non-stationary MDPs. |
| 6 | `"Near-Minimax Sample Complexity for Multi-Objective Reinforcement Learning" "Yue Wang" OR "2611.05562"` | Verified arXiv:2611.05562 achieves $\widetilde{\Theta}(SA H^3 \min\{S, \log(em)\} / \varepsilon^2)$ under a discounted generative model. |
| 7 | `"Traversing Pareto Optimal Policies: Provably Efficient Multi-Objective Reinforcement Learning"` | Verified Qiu et al. (2024) studies Tchebycheff scalarization for non-convex Pareto fronts, distinct from FRL-555. |
| 8 | `"2609.36486" "stationary" OR "multi-objective" OR "preference-free" OR "H^2" OR "Wu"` | Confirmed arXiv:2609.36486 targets $H^3$ non-stationary multi-reward RL, not stationary $H^2$ preference-free MORL. |
| 9 | `"2611.05562" "episodic" OR "online" OR "Wu" OR "preference-free" OR "stationary"` | Confirmed arXiv:2108.05439 (*Gap-Dependent Unsupervised Exploration*, Wu, Braverman, Yang) as related stationary work. |
| 10 | `"preference-free" "exploration" "reinforcement learning" "H^2" OR "quadratic" 2021..2026` | Surfaced Wu et al. (2021), Jin et al., and Hu & Yu (ICML 2026) linear-MDP preference-free exploration. |
| 11 | `"multi-objective" "reinforcement learning" "sample complexity" "stationary" "episodic" 2021..2026` | Reviewed discounted generative-model vs. episodic MORL and Pareto-stationarity actor-critic works; no stationary episodic $H^2$ PFE resolution. |
| 12 | `"min{d, S}" OR "min(d, S)" "multi-objective" "reinforcement learning" "sample complexity"` | Returned Wang (2026) generative-model $\min\{S, \log(em)\}$ bound; no episodic stationary $H^2 \min\{d, S\}$ paper found. |
| 13 | `"Minimax-Optimal Reward-Agnostic Exploration" OR "2304.07278" "stationary" OR "H^2" OR "multi-objective"` | Identified Li, Yan, Chen, Fan (COLT 2024, arXiv:2304.07278). |
| 14 | `"Nearly Optimal Reward-Free Reinforcement Learning" "Zhang" "Du" "Ji" ICML 2021 "H^2" OR "stationary"` | Verified `SSTP` (ICML 2021, PMLR 139:12402–12412) achieves $\widetilde{O}(S^2 A H^2 / \varepsilon^2)$ rescaled, missing $\min\{d, S\}$ for $d < S$. |
| 15 | `"RF-Express" OR "Fast Active Learning for Pure Exploration" Menard Kaufmann "H^2" OR "stationary" OR "multi-objective"` | Confirmed Ménard et al. (ICML 2021, arXiv:2007.13442) non-stationary reward-free exploration with $1/n$ bonuses. |
| 16 | `"preference-free" "multi-objective" "episodic" "MDP" 2022 OR 2023 OR 2024 OR 2025 OR 2026 site:arxiv.org` | Surfaced arXiv:2509.23026, arXiv:2507.14066, arXiv:2311.02544; none address tabular stationary PFE sample complexity. |
| 17 | `"multi-objective" "reward-free" OR "preference-free" "tabular" "sample complexity" site:arxiv.org` | Surfaced arXiv:2011.13034, arXiv:2604.24532, and arXiv:2602.02495. |
| 18 | `"Jingfeng Wu" "Lin F. Yang" OR "Lin Yang" "multi-objective" OR "preference-free" OR "reward-free" 2021..2026` | Confirmed NeurIPS 2021 paper; no subsequent resolution by the original authors. |
| 19 | `"A Reward-Free Viewpoint on Multi-Objective Reinforcement Learning" OR "2604.24532"` | Verified Ying-Tu Chen et al. (ICLR 2026) is an empirical deep MORL method using RFRL as an auxiliary task on MO-Gymnasium. |
| 20 | `"Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning" "Li" "Yan" "Chen" "Fan" sample complexity bound` | Confirmed COLT 2024 bounds $\widetilde{O}(SA H^3 \log N / \varepsilon^2)$ and $\widetilde{O}(S^2 A H^3 / \varepsilon^2)$ in non-stationary MDPs. |
| 21 | `"Multi-objective Reinforcement Learning with Nonlinear Preferences" "2311.02544" sample complexity` | Verified AAMAS paper studies known-model planning/runtime complexity for nonlinear ESR, not statistical sample complexity. |
| 22 | `"Preference-based Multi-Objective Reinforcement Learning" "2507.14066"` | Verified Mu, Luan, Jia (IEEE TASE) studies preference-based reward modeling, distinct from FRL-555. |
| 23 | `"Reward-free Alignment for Conflicting Objectives" "2602.02495"` | Verified Chen, Li, Chen, Lin (ICML 2026) studies direct LLM alignment (`RACO` / `CAGrad-Clip`), unrelated to tabular MDPs. |
| 24 | `"PF-UCB" OR "preference-free" "H^2" "multi-objective" site:openreview.net OR site:arxiv.org` | Confirmed only Wu et al. (2021) and unrelated personalized federated bandits (`PF-MAB`). |
| 25 | `"Task-Agnostic Exploration" "Zhang" "Du" OR "Ji" "stationary" OR "H^2" OR "multi-objective"` | Verified Zhang, Du, Ji (NeurIPS 2020, arXiv:2006.09497) `UCBZero` gets $\widetilde{O}(\log(N) H^5 SA / \varepsilon^2)$. |
| 26 | `"preference-free exploration" "multi-objective" "Wu" 2022 OR 2023 OR 2024 OR 2025 OR 2026` | Confirmed no 2022–2026 paper closing Wu et al.'s $H$-factor gap in tabular stationary PFE. |
| 27 | `"vector-valued" OR "multi-objective" "reward-free" "episodic" "sample complexity" "H^2" OR "H^3"` | Surfaced Miryoosefi & Jin (ICML 2022, arXiv:2107.05216) VMDPs and classical $H^2$ single-objective Bernstein literature. |
| 28 | `"Pareto front" "sample complexity" "episodic" "tabular" "MDP" "H^2" OR "H^3" 2021..2026` | Confirmed recent Pareto-front bounds remain $H^3$ or generative-model; no stationary episodic $H^2 \min\{d, S\}$ theorem located. |
| 29 | `"Yu" "Tian" "Zhang" "Sra" "Multi-Objective" OR "Zhou" "Multi-Objective" "preference-free" "sample complexity"` | Identified Yu, Tian, Zhang, Sra (ICML 2021, arXiv:2102.03192) on multi-objective competitive RL. |
| 30 | `"FRL-555" OR "PrefFreeMORL" OR "PF-UCB-B" OR (("Hexagon" OR "We-Solve" OR "MathAudit") "preference-free" "multi-objective")` | No prior public solution or formal-proof registry entry found. |
| 31 | `"Miryoosefi" "Jin" "Reward-Free" OR "Vector-Valued" sample complexity bound` | Confirmed ICML 2022 VMDP / constrained RL paper (arXiv:2107.05216) with $\widetilde{O}(\mathrm{poly}(H)\min\{d, S\} SA / \varepsilon^2)$. |
| 32 | `"Gap-Dependent Unsupervised Exploration for Reinforcement Learning" "Wu" "Braverman" "Yang" sample complexity bound` | Confirmed AISTATS 2022 bound $\widetilde{O}(\frac{1}{\varepsilon}(\frac{H^3 SA}{\rho} + H^4 S^2 A))$, distinct gap-dependent setting. |
| 33 | `"Provably Efficient Algorithms for Multi-Objective Competitive RL" "Yu" "Tian" "Zhang" "Sra" sample complexity` | Verified ICML 2021 Blackwell approachability in vector-valued Markov games, distinct model. |
| 34 | `"Hu" "Yu" "ICML 2026" "preference-free" OR "reward-free" OR "multi-objective"` | Checked 2026 ICML multi-objective papers (confirmed RACO LLM alignment paper separately). |
| 35 | `"preference-free" "linear MDP" OR "function approximation" "multi-objective" "sample complexity" 2021..2026` | Surfaced Hu & Yu (ICML 2026) linear-MDP preference-free exploration achieving $\widetilde{O}(d_{\mathrm{feat}}^2 U_{\mathrm{ret}}^2 / \varepsilon^2)$. |
| 36 | `"Adaptive Reward-Free Exploration" Kaufmann Menard ALT 2021 OR "Reward-Free Exploration" Jin Krishnamurthy Simchowitz Yu sample complexity` | Confirmed Jin et al. (ICML 2020) and Kaufmann et al. (ALT 2021, `RF-UCRL`, $H^4 S A (S + \log(1/\delta))/\varepsilon^2$) non-stationary RFE rates. |
| 37 | `"Near-Minimax Multi-Objective RL under Predictable Adversarial Preferences" OR "Preference-Free Exploration in Linear MDPs"` | Verified Hu & Yu (ICML 2026) focuses on linear MDPs with coordinate-wise regression and query-time scalarization. |
| 38 | `"A Simple Reward-free Approach to Constrained Reinforcement Learning" "Miryoosefi" "Jin" "H^3" OR "H^4" OR "H^5" OR "H^2"` | Confirmed Miryoosefi & Jin (ICML 2022) incurs $H^4$ ($\widetilde{O}(\min\{d, S\} H^4 SA / \varepsilon^2)$). |
| 39 | `"2011.13034" "Remark 3" OR "H^2" OR "H^3" "PF-UCB" OR "preference-free"` | Confirmed Remark 3 explicitly poses removing one factor of $H$ from `PF-UCB`'s $H^3$ leading term as an open problem. |
| 40 | `"RF-Express" "2007.13442" "H^3" OR "H^2" "stationary" sample complexity` | Confirmed `RF-Express` targets non-stationary $H^3 S^2 A / \varepsilon^2$ reward-free exploration. |
| 41 | `"multi-objective" "preference-free" "Bernstein" OR "Law of Total Variance" "H^2" reinforcement learning` | Confirmed no published paper combining Bernstein + Law of Total Variance to resolve tabular stationary preference-free MORL at $H^2 \min\{d, S\}$. |
| 42 | `"Mingxi Hu" "Meiling Yu" "Near-Minimax Multi-Objective RL" tabular OR stationary OR "H^2"` | Confirmed ICML 2026 paper addresses linear MDPs (not stationary tabular $\min\{d, S\} H^2 SA / \varepsilon^2$). |
| 43 | `"Jingfeng Wu" "multi-objective" OR "preference-free" OR "reward-free" 2022 OR 2023 OR 2024 OR 2025 OR 2026` | Checked Jingfeng Wu's 2022–2026 works; no follow-up resolving Remark 3. |
| 44 | `"Lin F. Yang" OR "Lin Yang" "multi-objective" OR "preference-free" 2022 OR 2023 OR 2024 OR 2025 OR 2026` | Checked Lin F. Yang's 2022–2026 works; no follow-up resolving Remark 3. |
| 45 | `"Zihan Zhang" "multi-objective" OR "preference-free" OR "reward-free" 2022 OR 2023 OR 2024 OR 2025 OR 2026` | Checked Zihan Zhang's 2022–2026 works (NeurIPS 2025 linear deployment-efficient RFE, Sept 2026 non-stationary multi-reward RL); none resolve FRL-555. |
| 46 | `"Minimax Regret Bounds for Reinforcement Learning" Azar Osband Munos 2017 OR "Is Reinforcement Learning More Difficult Than Bandits" Zhang Ji Du 2021` | Confirmed single-objective stationary Bernstein / LTV (`UCBVI`) and `MVP` foundations; neither extends to continuous-simplex preference-free MORL. |

---

## 3. Limitations

Web search indexing cannot exclude private working drafts, unindexed submissions currently under double-blind review, unarchived seminar notes, or non-public discussion threads. Full-PDF text inspection of late-2026 preprints (`arXiv:2609.36486v1`, `arXiv:2611.05562v1`, and ICML 2026 proceedings) was supplemented by indexed summaries and metadata from `question.json`. Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, while independent human literature review and priority confirmation remain pending.
