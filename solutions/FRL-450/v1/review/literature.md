# Literature and Novelty Audit · FRL-450

- **Audit date:** 2026-12-24
- **Question:** FRL-450 v1 (*"Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?"*, Edition 2026.15)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`komiyamabayesopt`)
- **Junpei Komiyama and Sarvesh Gharat (2026).** *Suboptimal Frequentist Performance of the Bayes Optimal Algorithm in Best Arm Identification.* arXiv:2202.05193v4 (2026-12-07, 45 pp., Section 7, Conjecture 9, p. 18); originally circulated by Junpei Komiyama as *Suboptimal Performance of the Bayes Optimal Algorithm in Frequentist Best Arm Identification* / *Bayes Optimal Algorithm is Suboptimal in Frequentist Best Arm Identification*, arXiv:2202.05193v2 (2022-08-19, Conjecture 8, p. 14) (`https://arxiv.org/pdf/2202.05193v4`, `https://arxiv.org/pdf/2202.05193v2#page=14`).
- **Closest theorems and exact status:**
  - *Theorem 2 (p. 10 of v4)* proves that for the three-arm Gaussian model with means $(0, 0, \Delta)$ ($\Delta > 0$) and improper flat prior, every exact Bayes optimal policy suffers frequentist simple regret bounded below by a negative power of $T$ along sufficiently large odd horizons, yielding $\liminf_{T \to \infty} -\frac{1}{T}\log R_\mu(T) = 0$.
  - *Lemma 17 (p. 29 of v4)* characterizes the $2$-arm Gaussian exact Bayes optimal sampling rule with positive integer counts: pulling an arm with the smaller current pull count is exact Bayes optimal. This benchmark highlights why $K = 3$ is the minimal arm count where exact Bayesian backward induction exhibits non-trivial multi-arm dynamics and potential starvation.
  - *Section 7, Conjecture 9 (p. 18 of v4; Conjecture 8, p. 14 of v2)* explicitly conjectures that despite Theorem 2's counterexample on tied-suboptimal instances, the exact Bayes optimal algorithm achieves exponential decay of frequentist simple regret for almost every parameter vector $\mu$, leaving the conjecture open.

### Closely Related Bayesian & Fixed-Budget BAI Literature (2016–2026)

1. **Junpei Komiyama, Kaito Ariu, Masahiro Kato, and Chao Qin (2023/2024).** *Rate-optimal Bayesian Simple Regret in Best Arm Identification.* arXiv:2111.09885v3 (2023-07-26); published in *Mathematics of Operations Research*, Vol. 49, No. 3, pp. 1629–1646, 2024 (`https://arxiv.org/pdf/2111.09885v3`).
   - **Closest results:** Theorem 1 (p. 7) establishes an $O(1/T)$ upper bound (matching the $\Omega(1/T)$ lower bound up to constants) on *prior-averaged* Bayesian simple regret for a two-stage sampling policy on Bernoulli arms under regular priors.
   - **Exact mismatch:** Controls prior-averaged Bayesian risk using an explicit two-stage algorithm rather than proving a fixed-instance frequentist exponential decay rate for the exact finite-horizon backward-induction Bayes optimal policy.

2. **Masahiro Kato (2025/2026).** *Minimax and Bayes Optimal Best-Arm Identification.* arXiv:2506.24007v6 (2026-07-25, 123 pp.) (`https://arxiv.org/pdf/2506.24007v6`).
   - **Closest results:** Corollary 7.3 (p. 20) shows that a two-stage strategy (pilot uniform exploration followed by a Gaussian minimax game allocation) simultaneously attains the exact asymptotic leading constant for both minimax and prior-averaged Bayes simple regret in canonical exponential families on compact mean domains.
   - **Exact mismatch:** Analyzes a two-stage asymptotically optimal proxy algorithm under prior-averaged/minimax criteria; does not analyze the exact finite-horizon dynamic-programming Bayes optimal policy or prove almost-everywhere frequentist exponential decay for it.

3. **Alexia Atsidakou, Sumeet Katariya, Sujay Sanghavi, and Branislav Kveton (2022/2023).** *Bayesian Fixed-Budget Best-Arm Identification.* arXiv:2211.08572 (`https://arxiv.org/abs/2211.08572`).
   - **Closest results:** Proposes a Bayesian elimination algorithm for fixed-budget BAI with prior-dependent error bounds and matching $2$-arm lower bounds.
   - **Exact mismatch:** Studies an explicit elimination rule rather than exact finite-horizon backward induction over the posterior Bellman equation.

4. **Kyoungseok Jang, Junpei Komiyama, and Kazutoshi Yamazaki (2024).** *Fixed-Confidence Best Arm Identification in the Bayesian Setting.* NeurIPS 2024.
   - **Closest results:** Derives Bayesian sample-complexity lower bounds and a successive-elimination algorithm in the fixed-confidence setting, showing frequentist fixed-confidence algorithms can be suboptimal under a Bayesian objective.
   - **Exact mismatch:** Addresses fixed-confidence expected stopping time under a prior rather than fixed-budget frequentist simple regret of the exact finite-horizon Bayes optimal policy.

5. **Junpei Komiyama, Kyoungseok Jang, and Junya Honda (2026).** *Rate-optimal Design for Anytime Best Arm Identification.* arXiv:2510.23199; published at *AISTATS 2026* (`https://arxiv.org/abs/2510.23199`).
   - **Closest results:** Introduces the closed-form anytime allocation rule *Almost Tracking*, attaining constant-factor minimax rate optimality without knowing $T$.
   - **Exact mismatch:** Studies frequentist anytime minimax allocation rather than exact finite-horizon Bayesian dynamic programming.

6. **Foundational Bayesian-inspired and frequentist BAI rules:**
   - **Daniel Russo (2016/2020),** *Simple Bayesian Algorithms for Best Arm Identification* (*Operations Research*): proves optimal frequentist exponential posterior-convergence rates for Top-Two Probability Sampling and Top-Two Thompson Sampling, which are tractable posterior-sampling heuristics rather than the exact finite-horizon Bellman-optimal policy.
   - **Maximilian Kasy and Anja Sautmann (2021),** *Adaptive Treatment Assignment in Experiments for Policy Choice* (*Econometrica*), and **Kaito Ariu, Masahiro Kato, Junpei Komiyama, Kenichiro McAlinn, and Chao Qin (2021),** *Policy Choice and Best Arm Identification: Asymptotic Analysis of Exploration Sampling*: study exploration sampling rather than exact backward induction.
   - **Aurélien Garivier and Emilie Kaufmann (2016),** *Optimal Best Arm Identification with Fixed Confidence* (COLT 2016): Track-and-Stop in the frequentist fixed-confidence regime.
   - **Peter I. Frazier, Warren B. Powell, and Savas Dayanik (2008),** *A Knowledge-Gradient Policy for Sequential Information Collection* (SIAM J. Control Optim.): one-step myopic lookahead approximation (Knowledge Gradient) rather than exact multi-step backward induction over all $T - t$ remaining pulls.

### Public Archive and Automated/Formal Proof Registry Check
- Checked `FrontierRL-public/solutions/` for any `FRL-450*` overlap: none found.
- Targeted web queries across arXiv, OpenReview, Semantic Scholar, GitHub, and public AI-proof registries (Hexagon, We-Solve, MathAudit) located no prior published proof or Lean formalization of FRL-450 / Conjecture 9 of arXiv:2202.05193v4.

---

## 2. Search Log (2026-12-24)

All queries below were executed on 2026-12-24 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Suboptimal Frequentist Performance of the Bayes Optimal Algorithm in Best Arm Identification" Komiyama Gharat` | Confirmed arXiv:2202.05193 core setting, Gaussian fixed-budget BAI, frequentist vs. Bayesian simple regret gap, and expected Bellman improvement. |
| 2 | `"Komiyama" "Gharat" "Conjecture 9" OR "Conjecture 8" "Bayes optimal" "best arm identification" exponential` | Confirmed Conjecture 8 / Conjecture 9 open status in arXiv:2202.05193 and associated `bayesoptimalalg` repository; no published resolution found. |
| 3 | `"Bayes optimal" "best arm identification" "almost every" OR "almost everywhere" exponential regret Gaussian 3-arm OR "three-arm"` | Returned arXiv:2202.05193, two-stage minimax/Bayes works, and general posterior-consistency papers; no exact 3-arm Bellman proof. |
| 4 | `"2202.05193" "best arm" OR "Bayes optimal" citing OR proved OR resolved` | Confirmed Semantic Scholar and arXiv records for 2202.05193; no citing paper resolving the almost-everywhere conjecture surfaced. |
| 5 | `"Komiyama" "Gharat" "2202.05193" 2024 OR 2025 OR 2026` | Checked author links between Junpei Komiyama and Sarvesh Gharat; confirmed arXiv:2202.05193 versions and unrelated 2026 joint discovery papers (SGHA, PRISM). |
| 6 | `"exact Bayes optimal" "best arm identification" "exponential" OR "count" OR "Bellman"` | Confirmed standard literature notes intractability of exact multi-step Bellman equations and focuses on myopic/HJB/two-stage approximations or Komiyama's suboptimality result. |
| 7 | `"Masahiro Kato" "Minimax and Bayes Optimal Best-Arm Identification" "2506.24007"` | Confirmed arXiv:2506.24007 studies two-stage pilot + Gaussian minimax game strategies (TS-EBA/TS-SPAS), not the exact backward-induction Bayes optimal policy. |
| 8 | `"expected Bellman improvement" Komiyama OR "2202.05193v4" OR "Suboptimal Frequentist Performance of the Bayes Optimal Algorithm"` | Confirmed arXiv:2202.05193v4 record and expected Bellman improvement framework; no published proof of Conjecture 9 found. |
| 9 | `"Bayes optimal" "simple regret" "almost every" OR "almost all" "best arm"` | Returned 2111.09885 (MOR 2024), Kato 2506.24007, and 2202.05193 conjecture; no proof of almost-everywhere exponential decay for exact Bellman policy. |
| 10 | `"Komiyama" "Ariu" "Kato" "Qin" "2111.09885" "Rate-optimal Bayesian Simple Regret"` | Confirmed MOR 49(3):1629–1646 (2024); prior-averaged $\Theta(1/T)$ simple regret, distinct from fixed-instance exponential decay. |
| 11 | `"Junpei Komiyama" "best arm identification" "Bayes optimal" 2024 OR 2025 OR 2026` | Checked Komiyama's 2024–2026 BAI publications: MOR 2024, NeurIPS 2024 (fixed-confidence Bayesian BAI with Jang & Yamazaki), AISTATS 2026 (anytime BAI). None resolves Conjecture 9. |
| 12 | `"Sarvesh Gharat" "Junpei Komiyama" "Bayes optimal" OR "best arm" OR "2202.05193"` | Confirmed Gharat's collaboration profile with Komiyama; no separate resolution paper located. |
| 13 | `"FRL-450" OR "BayesBAI450" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "Bayes optimal" "best arm"` | No public prior solution or formal-proof registry claim found. |
| 14 | `"Bayes optimal" "best arm identification" "three arms" OR "3-arm" "exponential" OR "suboptimal"` | Confirmed 3-arm counterexamples in 2202.05193 and static-vs-sequential Bayesian comparisons; no proof of 3-arm almost-everywhere exponential decay. |
| 15 | `"Komiyama" "2202.05193" "cited by" OR "semanticscholar" OR "openreview" OR "COLT" OR "NeurIPS" OR "ICML" OR "ALT" OR "JMLR"` | Confirmed arXiv/Semantic Scholar indexing of 2202.05193; no conference/journal paper resolving Conjecture 9 located. |
| 16 | `"Chao Qin" "Daniel Russo" OR "Kasy" "Sautmann" "Bayes optimal" "best arm identification" "exponential"` | Verified Russo (2016/2020) Top-Two, Kasy & Sautmann (2021) exploration sampling, and Ariu et al. (2021) analyze heuristic/top-two rules rather than exact backward induction. |
| 17 | `"Knowledge Gradient" OR "Frazier" "Powell" "exact Bayes optimal" "best arm" "frequentist" "exponential"` | Verified Knowledge Gradient is a one-step lookahead approximation; exact multi-step DP frequentist analysis remains open. |
| 18 | `"Atsidakou" OR "Kaufmann" OR "Garivier" "Bayes optimal" "best arm identification" "exponential"` | Verified Garivier & Kaufmann (COLT 2016) Track-and-Stop fixed-confidence framework. |
| 19 | `"Bayes optimal" "best arm identification" "simple regret" "fixed budget" 2024 OR 2025 OR 2026` | Confirmed 2024–2026 fixed-budget Bayesian BAI work focuses on two-stage minimax/Bayes equivalence (Kato) and elimination rules (Atsidakou et al.). |
| 20 | `"Atsidakou" "Bayesian" "best arm identification" "simple regret"` | Confirmed Atsidakou et al. (arXiv:2211.08572) Bayesian elimination algorithm, distinct from exact backward induction. |
| 21 | `"Rate-optimal Design for Anytime Best Arm Identification" Komiyama 2026` | Confirmed Komiyama, Jang, Honda (arXiv:2510.23199, AISTATS 2026) studies anytime frequentist *Almost Tracking*, unrelated to exact Bayesian DP. |

*(Note: one intermediate `site:arxiv.org` query returned an empty search-tool error and was immediately rerun as query #19.)*

---

## 3. Limitations

Web indexing cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived seminar notes, or updates posted after the December 24, 2026 search snapshot. Moreover, search indexes for `arXiv:2202.05193` partially reflect earlier preprint metadata (v1–v3), whereas the frozen problem statement tracks revision v4 (`2026-12-07`, SHA-256 `590a7e0c726176a40e75dbd1cefa44c87c7e2910eb014a5ede42727c37f4e90d`). Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, while independent human literature verification and priority confirmation remain pending.
