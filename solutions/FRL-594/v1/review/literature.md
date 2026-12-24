# Literature and Novelty Audit · FRL-594

- **Audit date:** 2026-12-24
- **Question:** FRL-594 v1 (*"Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?"*, Edition 2026.24)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature (2020–2026)

### Primary Source (`trajectoryefroni`)
- **Yonathan Efroni, Nadav Merlis, and Shie Mannor (2021).** *Reinforcement Learning with Trajectory Feedback.* arXiv:2008.06036v2 (2021-03-04, 35 pp.); published in *Proceedings of the AAAI Conference on Artificial Intelligence (AAAI 2021)* (`https://arxiv.org/pdf/2008.06036v2`).
- **Closest results and exact mismatch:**
  - *Section 3 (Policy Gradient Approach for RL with Trajectory Feedback, final paragraph, p. 4)* observes that REINFORCE naturally consumes episode totals via the log-derivative trick, notes that naive REINFORCE can suffer exponential sample complexity in hard-exploration MDPs, and poses whether augmenting REINFORCE with an exploration bonus yields polynomial sample efficiency from trajectory feedback.
  - *Section 5.2 (Algorithm 3, UCBVI-TS, and Theorem 5, p. 6)* proves polynomial regret for tabular MDPs with trajectory feedback using least-squares reward regression, empirical transition estimation, and optimistic backward value iteration—**not** a REINFORCE / softmax policy gradient update.

### Trajectory / Aggregate Bandit Feedback Literature (2021–2026)

1. **Alon Cohen, Haim Kaplan, Tomer Koren, and Yishay Mansour (2021).** *Online Markov Decision Processes with Aggregate Bandit Feedback.* *COLT 2021* (PMLR 134).
   - **Exact mismatch:** Achieves $\widetilde O(\sqrt{K})$ regret via a reduction to Distorted Linear Bandits over occupancy measures—neither softmax REINFORCE nor an additive exploration bonus inside a Euclidean logit update.

2. **Niladri S. Chatterji, Aldo Pacchiano, Peter L. Bartlett, and Michael I. Jordan (2021).** *On the Theory of Reinforcement Learning with Once-per-Episode Feedback.* *NeurIPS 2021*.
   - **Exact mismatch:** Considers binary logistic-model trajectory feedback under an explorability assumption using optimistic planning / GLM regression rather than REINFORCE.

3. **Asaf Cassel, Haipeng Luo, Aviv Rosenberg, and Dmitry Sotnikov (2024).** *Near-Optimal Regret in Linear MDPs with Aggregate Bandit Feedback.* arXiv:2405.07637v2 (2024-05-14, 35 pp.; *ICML 2024*) (`https://arxiv.org/pdf/2405.07637v2`).
   - **Closest results:** Appendix C.1, Algorithm 4 and Theorem 20 (Tabular REPO, p. 26) obtain polynomial regret from episode totals.
   - **Exact mismatch:** Uses least-squares reward regression, estimated dynamics, randomized Q-value perturbations, and mirror descent over a policy ensemble—not full-score Euclidean-logit REINFORCE with path-only exploration bonuses.

4. **Tal Lancewicki and Yishay Mansour (2025).** *Near-optimal Regret Using Policy Optimization in Online MDPs with Aggregate Bandit Feedback.* arXiv:2502.04004; *ICML 2025*, PMLR 267 (`https://raw.githubusercontent.com/mlresearch/v267/main/assets/lancewicki25a/lancewicki25a.pdf`).
   - **Closest results:** Section 5, Algorithm 2 and Theorem 5.1 (p. 7) give polynomial regret ($\widetilde O(H^3 S\sqrt{AK})$) for unknown-transition online MDPs with aggregate bandit feedback.
   - **Exact mismatch:** Uses occupancy-normalized importance-weighted loss estimators, an estimated bonus-to-go, and a multiplicative-weights (mirror descent / NPG) update reading returns directly into Q-estimators, rather than the full-score Euclidean-logit REINFORCE update with path-only bonus selection.

5. **Haolin Liu et al. (2026).** *A Computationally Efficient and Rate-Optimal Algorithm for Adversarial Linear MDPs with (Aggregate) Bandit Feedback.* arXiv:2610.30801 (Oct 2026).
   - **Exact mismatch:** Achieves polynomial-time $\mathrm{poly}(d, H)\sqrt{K}$ regret for adversarial linear MDPs with aggregate feedback via a reduction to adversarial linear bandits using an approximate separation oracle over policy feature sets—not REINFORCE.

### Policy Gradient, Softmax REINFORCE, and Optimistic Policy Optimization Literature (2020–2026)

1. **Samuel McLaughlin Robertson, Thang D. Chu, Bo Dai, Dale Schuurmans, Csaba Szepesvári, and Jincheng Mei (2025).** *REINFORCE Converges to Optimal Policies with Any Learning Rate.* *NeurIPS 2025* (44 pp., Theorem 5.2, Algorithm 2, eq. 15, and Appendix E, Theorem E.3) (`https://papers.neurips.cc/paper_files/paper/2025/file/17a84369cf6e2803101294b5d74dd92c-Paper-Conference.pdf`).
   - **Exact mismatch:** Studies classic REINFORCE with **observed per-step rewards-to-go** (not episode totals $Y$), without exploration bonuses, and proves asymptotic almost-sure global convergence whose average suboptimality bound holds only after a problem-dependent time—**not** a uniform polynomial episode budget.

2. **Gen Li, Yuting Wei, Yuejie Chi, Yuantao Gu, and Yuxin Chen (2021/2023).** *Softmax Policy Gradient Methods Can Take Exponential Time to Converge.* *COLT 2021* / *Mathematical Programming* (2023); and **Jincheng Mei, Chenjun Xiao, Csaba Szepesvári, Dale Schuurmans (2020)**, *On the Global Convergence Rates of Softmax Policy Gradient Methods*, *ICML 2020*.
   - **Exact mismatch:** Establish that unbonused softmax PG suffers exponential worst-case iteration complexity (even with exact gradients and per-step rewards), explaining why exploration bonuses or landscape modifications are necessary; neither resolves FRL-594.

3. **Recent 2025–2026 Softmax PG bandit studies:** **Max Qiushi Lin, Jincheng Mei, Sharan Vaswani et al. (2025/2026)**, *Rethinking the Global Convergence of Softmax Policy Gradient with Linear Function Approximation: The Case of Multi-Armed Bandits*; **Rawan Mohammed Elframawy, Muhammad Helmy, Yassir Jedra (2026)**, *Exploration under Softmax Policy Gradients in Bandits: An Empirical Study*.
   - **Exact mismatch:** Restrict to multi-armed bandits ($H = 1$) without episodic transitions or trajectory-total bonus steering.

4. **Optimistic Policy Optimization / Policy Cover methods with per-step feedback:** **Alekh Agarwal, Mikael Henaff, Sham Kakade, Wen Sun (2020)**, *PC-PG: Policy Cover Directed Exploration for Provable Policy Gradient Learning* (*NeurIPS 2020*); **Lior Shani, Yonathan Efroni, Shie Mannor (2020)**, *Optimistic Policy Optimization with Bandit Feedback* (*ICML 2020*); **Qi Cai, Zhuoran Yang, Chi Jin, Zhaoran Wang (2020)**, *Provably Efficient Exploration in Policy Optimization* (*ICML 2020*); **Haipeng Luo, Chen-Yu Wei, Chung-Wei Lee (2021)**, *Policy Optimization in Adversarial MDPs: Improved Exploration via Dilated Bonuses* (*COLT 2021*); **Andrea Zanette, Ching-An Cheng, Alekh Agarwal (2021)**, *Cautiously Optimistic Policy Optimization and Exploration with Linear Function Approximation* (*COLT 2021*, arXiv:2103.12923); **Uri Sherman, Alon Cohen, Tomer Koren, Yishay Mansour (2023)**, *Rate-Optimal Policy Optimization for Linear Markov Decision Processes* (*ICML 2023*, arXiv:2308.14642).
   - **Exact mismatch:** All rely on **per-step rewards** (not episode totals $Y$) and update policies via **natural policy gradient / mirror descent / exponential weights** over explicitly estimated Q-functions rather than Euclidean-logit full-score REINFORCE driven by path-only exploration bonuses.

5. **Reward-free and R-max exploration building blocks:** **Ronen I. Brafman and Moshe Tennenholtz (2002)**, *R-MAX — A General Polynomial Time Algorithm for Near-Optimal Reinforcement Learning*, *JMLR* 3:213–231; **Chi Jin, Akshay Krishnamurthy, Max Simchowitz, Tiancheng Yu (2020)**, *Reward-Free Exploration for Reinforcement Learning*, *ICML 2020* (arXiv:2002.02794); **Emilie Kaufmann, Pierre Ménard, Omar Darwiche Domingues, Anders Jonsson, Edouard Leurent, Michal Valko (2021)**, *Adaptive Reward-Free Exploration*, *ALT 2021* (arXiv:2006.06294).
   - **Relation to our proof:** Phase 1 adapts the classical R-max / escape-MDP reward-free exploration paradigm to run exclusively through our surgical-laser REINFORCE steering oracle `Steer`.

### Public Proof Registries & Local Archive Check
- Checked `FrontierRL-public/solutions/`: zero overlap (`FRL-594*` absent; public solutions presently terminate at `FRL-591`).
- Targeted web queries across arXiv, OpenReview, PMLR, AAAI, and public automated-proof registries (Hexagon, We-Solve, MathAudit) located no prior published proof, disproof, or Lean formalization of FRL-594.

---

## 2. Search Log (2026-12-24)

All 16 targeted queries below were executed on 2026-12-24 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Reinforcement Learning with Trajectory Feedback" Efroni Merlis Mannor "REINFORCE" OR "policy gradient" "exploration bonus"` | Confirmed AAAI 2021 / arXiv:2008.06036v2 Section 3 direction; no REINFORCE+bonus theorem. |
| 2 | `"REINFORCE" "exploration bonus" "polynomial" OR "sample complexity" OR "regret" "tabular MDP" OR "trajectory feedback"` | Returned general optimistic tabular RL and Robertson et al.; no polynomial REINFORCE-from-totals theorem. |
| 3 | `"2008.06036" "REINFORCE" OR "policy gradient" 2024 OR 2025 OR 2026` | Returned primary arXiv record; no citing paper resolving FRL-594. |
| 4 | `"trajectory feedback" OR "aggregate bandit feedback" "REINFORCE" OR "softmax policy gradient" 2024 OR 2025 OR 2026` | Identified Cassel et al. (2024), Liu et al. (2026), Lin et al. (2025/2026), and Elframawy et al. (2026); all distinct models/updates. |
| 5 | `"REINFORCE Converges to Optimal Policies with Any Learning Rate" Robertson Mei Szepesvari 2025 OR 2026` | Confirmed NeurIPS 2025 asymptotic convergence with observed rewards-to-go; no uniform polynomial budget. |
| 6 | `"Softmax Policy Gradient" "exploration bonus" "polynomial" tabular MDP OR episodic MDP` | Identified Li et al. (2021) exponential lower bound and PC-PG (Agarwal et al., 2020); distinct from Euclidean REINFORCE from totals. |
| 7 | `"Near-optimal Regret Using Policy Optimization in Online MDPs with Aggregate Bandit Feedback" Lancewicki Mansour 2025 OR 2026` | Confirmed arXiv:2502.04004 / ICML 2025 (PMLR 267); uses occupancy-normalized estimators and multiplicative weights. |
| 8 | `"Near-Optimal Regret in Linear MDPs with Aggregate Bandit Feedback" Cassel Luo Rosenberg Sotnikov 2405.07637 2025 OR 2026` | Confirmed ICML 2024 / arXiv:2405.07637; uses reward regression, Q-ensembles, and mirror descent. |
| 9 | `"Policy Cover" "PC-PG" Agarwal Henaff Kakade Sun "REINFORCE" OR "trajectory feedback"` | Confirmed NeurIPS 2020 PC-PG uses policy-cover NPG with per-step rewards. |
| 10 | `"REINFORCE" ("trajectory feedback" OR "episode total" OR "aggregate bandit feedback" OR "once-per-episode") "polynomial" OR "sample complexity"` | Returned Efroni et al. (2021) and Chatterji et al. (2021); no polynomial REINFORCE-from-totals solution. |
| 11 | `("Nadav Merlis" OR "Yonathan Efroni" OR "Shie Mannor") "trajectory feedback" "policy gradient" OR "REINFORCE" 2022 OR 2023 OR 2024 OR 2025 OR 2026` | Checked follow-ups by source authors through 2026; none resolve FRL-594. |
| 12 | `("Jincheng Mei" OR "Samuel Robertson" OR "Csaba Szepesvari") "REINFORCE" ("bonus" OR "exploration" OR "polynomial" OR "trajectory") 2024 OR 2025 OR 2026` | Confirmed NeurIPS 2025 asymptotic paper only. |
| 13 | `site:arxiv.org "aggregate bandit feedback" OR "trajectory feedback" ("policy gradient" OR "REINFORCE" OR "policy optimization") 2024 OR 2025 OR 2026` | Surfaced Lancewicki & Mansour (2025), Cassel et al. (2024), Liu et al. (Oct 2026, arXiv:2610.30801), and LLM heuristic papers (GTPO/T2SPO). |
| 14 | `"Optimistic Policy Optimization" ("Shani" OR "Cai" OR "Luo" OR "Sherman" OR "Zanette") "exploration bonus" tabular MDP` | Verified Shani et al. (ICML 2020), Cai et al. (ICML 2020), Luo et al. (COLT 2021), Sherman et al. (ICML 2023), and Zanette et al. (COLT 2021) all use mirror descent/NPG with per-step feedback. |
| 15 | `"A Computationally Efficient and Rate-Optimal Algorithm for Adversarial Linear MDPs with" "Bandit Feedback" 2026` | Verified arXiv:2610.30801 (Liu et al., Oct 2026) uses adversarial linear bandit reduction with approximate separation oracle, not REINFORCE. |
| 16 | `"FRL-594" OR "ReinforceBonus594" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "REINFORCE" "trajectory feedback"` | No public prior solution or formal-proof registry entry found. |

*(Additional verification queries also confirmed exact bibliographic details for Cohen et al. COLT 2021, Chatterji et al. NeurIPS 2021, Brafman & Tennenholtz JMLR 2002, Jin et al. ICML 2020, Kaufmann et al. ALT 2021, Li et al. COLT 2021, and Robertson et al. NeurIPS 2025.)*

---

## 3. Limitations

Web search cannot exclude private working drafts, unindexed manuscripts under double-blind review, unpublished dissertations, or non-indexed OpenReview comments. Inspection of late-2026 preprints (such as arXiv:2610.30801) relied on indexed abstracts and summaries rather than full-text PDF downloads. This audit therefore certifies that **no matching prior resolution was located as of December 24, 2026**, while independent human literature review and priority confirmation remain pending.
