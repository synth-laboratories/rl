# Literature and Novelty Audit · FRL-560

- **Audit date:** 2026-12-23
- **Question:** FRL-560 v1 (*"What is the sharp confidence cost of estimating scores with several noisy judges?"*, Edition 2026.21)
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`multijudgequantiles`)
- **Junghyun Lee, Sanghwa Kim, Yassir Jedra, Alexandre Proutière, and Se-Young Yun (2026).** *Instance-Optimal Estimation with Multiple LLM Judges on a Budget.* arXiv:2605.23362v1 (May 2026) and arXiv:2605.23362v2 (2026-11-06, 55 pp.); accepted at NeurIPS 2026 and ICML 2026 Workshop on Combining Theory and Benchmarks (`https://arxiv.org/abs/2605.23362`).
- **Closest theorems and exact gap left open:**
  - *Proposition 3.1, Theorem 3.2, and Proposition A.1 (pp. 4, 19):* Establish an inverse-variance weighted estimator (IVWE) upper bound whose leading term multiplies the optimal cost–variance allocation functional by $\sqrt{\log(2K/\delta)}$ and includes an allocation-dependent bounded-range remainder from $R$.
  - *Theorems 5.1–5.2 and §5.2 eq. (12) (pp. 7–8):* Give local minimax lower bounds—one with a confidence logarithm using a different allocation functional for finite $p$ (for $\delta \le 1/16$), and an Assouad-type expectation lower bound recovering the leading variance dependence—noting that standard Fano-type high-probability bounds lose the local variance geometry.
  - *Section 5.3 (Gaussian example, p. 9) and Section 8 (p. 10; v1 p. 10):* Explicitly observe that for $p = 2$ and one equal-variance Gaussian judge, confidence enters additively in squared error rather than multiplying the full leading term by $\log(1/\delta)$, and leave open the sharp global/joint high-probability $\ell_p$ characterization across all $p \in [1, \infty]$, $\delta$, costs, and variances with an explicit large-budget regime.
- **Follow-up check on source authors:** Checked 2026 publications of Junghyun Lee, Sanghwa Kim, Yassir Jedra, Alexandre Proutière, and Se-Young Yun (including Proutière's April–July 2026 papers on diffusion RL, drifting RHC, delay-adaptive RL, linear system identification, and Lee–Jedra–Proutière–Yun on clustering in mixtures of Markov chains). No follow-up preprint or v3 revision resolving §5.3/§8 of `arXiv:2605.23362v2` was found.

### Closely Related 2026 LLM-Judge and $\ell_p$ Mean-Estimation Papers

1. **Aadirupa Saha, Aniket Wagde, and Branislav Kveton (2026).** *LLM-as-Judge on a Budget.* AISTATS 2026 (PMLR 300:4375–4383), arXiv:2602.15481 (Feb 2026) (`https://arxiv.org/abs/2602.15481`).
   - **Closest results:** Variance-adaptive single-judge budget allocation (ROBIN / ROBIN-HOOD) achieving worst-case error scaling as $\widetilde{O}(\sqrt{\sum_k \sigma_k^2 / B})$.
   - **Exact mismatch:** Single-judge setting ($J = 1$, unit costs), focuses on variance-adaptive upper bounds with multiplicative logarithmic factors rather than a sharp two-sided high-probability minimax $\ell_p$ characterization with additive confidence cost across heterogeneous multi-judge cost–variance arrays.

2. **Ishaq Aden-Ali, Yeshwanth Cherapanamjeri, Mikael Møller Høgsgaard, Kasper Green Larsen, and Nikita Zhivotovskiy (2026).** *Phase Transitions in Heavy-Tailed Mean Estimation under $\ell_p$ Norms.* arXiv:2611.20176 (Nov 2026), accepted at NeurIPS 2026 (`https://arxiv.org/abs/2611.20176`).
   - **Closest results:** Establishes sharp phase transitions in heavy-tailed $\ell_p$ mean estimation ($p > 2$) using coordinatewise median-of-means and contrasts projection-based Lugosi–Mendelson estimators.
   - **Exact mismatch:** Studies the **fixed-sample i.i.d. vector observation** model (each draw reveals an entire $d$-dimensional vector from a distribution with finite covariance $\Sigma$, with fixed sample count $n$ across all coordinates), not the **budgeted coordinate-and-judge sampling** model where an adaptive learner chooses scalar query–judge pairs $(k_t, j_t)$ under a shared pathwise cost budget $B$ with heterogeneous judge prices $c_j$, query-judge variances $\sigma_{kj}^2$, and $[0, R]$-bounded laws. As explicitly noted in `question.json` (`boundary`), fixing an allocation for vector observations changes the sampling problem fundamentally—the multi-judge optimization over $w_k = \min_j c_j \sigma_{kj}^2$, the dual-exponent budget splitting ($b_k^{(1)} \propto w_k^{p/(p+2)}$, $b_k^{(2)} \propto w_k^{\min(p,2)/2}$), the sorted head–tail budget threshold $(\star)$, and adaptive trajectory lower bounds against arbitrary sequential judge selection do not appear in vector-observation mean estimation.

3. **Tao Jin, Yue Wu, Quanquan Gu, and Farzad Farnoud (2025).** *Ranking with Multiple Oracles: From Weak to Strong Stochastic Transitivity.* ICML 2025 (PMLR 267); related catalogue question `FRL-518`.
   - **Exact mismatch:** Active exact ranking from binary pairwise comparisons under strong stochastic transitivity (fixed-confidence sample complexity for recovering a total order), distinct from fixed-budget $\ell_p$ score-vector estimation.

### Foundational Heavy-Tailed Mean Estimation and Budgeted Active Estimation Literature

- **General-norm sub-Gaussian mean estimation (fixed i.i.d. vector samples):**
  - Gábor Lugosi and Shahar Mendelson, *Near-optimal mean estimators with respect to general norms* (*Probab. Theory Relat. Fields*, 2019) and *Mean estimation and regression under heavy-tailed distributions: a survey* (*Found. Comput. Math.*, 2019).
  - Jules Depersin and Guillaume Lecué, *Optimal robust mean and location estimation via convex programs with respect to any pseudo-norms* (arXiv:2102.00995; *Probab. Theory Relat. Fields*, 2022) — characterizes fixed-sample vector-observation deviation rates via Gaussian mean width $\ell^*(\Sigma^{1/2} S)$ plus weak-variance term $\sup_{v \in S} \|\Sigma^{1/2} v\|_2 \sqrt{\log(1/\delta)/N}$.
  - Jasper C. H. Lee and Paul Valiant (2022) on $1 + o(1)$ sub-Gaussian mean estimation; Stanislav Minsker (COLT 2023; *Math. Stat. Learn.* 2023) and Minsker & Strawn (*SIMODS* 2024) on U-statistics / geometric median-of-means; Daniel Bartl and Shahar Mendelson on generic-chaining uniform mean estimation; Yeshwanth Cherapanamjeri, Samuel B. Hopkins, et al. on computationally efficient sub-Gaussian estimators.
  - **Mismatch:** All operate on i.i.d. full-vector observations with a single shared sample size $N$, rather than adaptive budgeted query–judge sampling with heterogeneous costs $c_j$, per-pair variances $\sigma_{kj}^2$, pathwise budget $B$, and bounded $[0, R]$ exact-variance classes $\mathcal{P}(\sigma, R)$. Our proof builds directly on the Lugosi–Mendelson weak-variance principle (`Lemma U1`–`U2`) as one component inside the multi-judge budget-allocation framework, combined with two-stage pilot clipping on the tail ($2 < p < \infty$), non-uniform sorted head MoM, and adaptive trajectory-likelihood lower bounds.

- **Active mean estimation, bandit variance allocation, and multifidelity Monte Carlo:**
  - András Antos, Varun Grover, and Csaba Szepesvári (ALT 2008 / *Mach. Learn.* 2010), *Active learning in multi-armed bandits*; Alexandra Carpentier, Alessandro Lazaric, Mohammad Ghavamzadeh, Rémi Munos, and Peter Auer (ALT 2011), *Upper-confidence-bound algorithms for active learning in multi-armed bandits*; Alexandra Carpentier and Rémi Munos (NeurIPS 2011 / *JMLR* 2015), *Finite-time analysis of stratified sampling for Monte Carlo*; James Neufeld, András György, Csaba Szepesvári, and Dale Schuurmans (ICML 2014), *Adaptive Monte Carlo via bandit allocation*; adaptive Neyman allocation (e.g., *Clip-OGD* / *Sigmoid-FTRL* analyses).
  - Benjamin Peherstorfer, Karen Willcox, and Max Gunzburger (*SIAM J. Sci. Comput.* 2016; *SIAM Review* 2018), *Optimal model management for multifidelity Monte Carlo estimation*.
  - **Mismatch:** Classical active bandit mean estimation and stratified sampling focus on $J = 1$ (one source per arm/stratum), MSE or $\ell_\infty$ upper bounds with multiplicative $\log(K/\delta)$ factors, or asymptotic variance regret (Neyman regret) for scalar means ($K = 1$ in multifidelity Monte Carlo). None establishes the sharp two-sided non-asymptotic high-probability $\ell_p$ minimax characterization across all $p \in [1, \infty]$ and $\delta \in (0, 1/4]$ for $K$ queries and $J$ priced judges with exact-variance bounded laws.

### Public Solution Archives and Automated Proof Registries
- Checked `FrontierRL-public/solutions/FRL-560*`: **0 existing solutions** (zero overlap).
- Targeted web queries across arXiv, OpenReview, and public AI-proof registries (`Hexagon`, `We-Solve`, `MathAudit`) located no prior published resolution or formal proof of FRL-560.

---

## 2. Search Log (2026-12-23)

All queries below were executed on 2026-12-23 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"2605.23362" OR "Instance-Optimal Estimation with Multiple LLM Judges on a Budget"` | Confirmed primary arXiv:2605.23362 and OpenReview record (IVWE, EST-IVWE, local Assouad expectation lower bound). |
| 2 | `"Junghyun Lee" "Sanghwa Kim" "Yassir Jedra" "Alexandre Proutiere" "Se-Young Yun" judges` | Confirmed full author list and paper metadata on OpenReview. |
| 3 | `"multiple LLM judges" "budget" minimax "high-probability" OR "confidence" "lp" OR "l_p"` | Returned arXiv:2605.23362 and Saha et al. (AISTATS 2026); no sharp high-probability $\ell_p$ resolution found. |
| 4 | `"Lugosi" "Mendelson" "mean estimation" "lp" OR "ell_p" "budget" OR "allocation" OR "heterogeneous variance"` | Surfaced Lugosi–Mendelson (2019) general-norm MoM and NeurIPS 2026 heavy-tailed $\ell_p$ phase-transition paper (`2611.20176`). |
| 5 | `"2605.23362" v2 OR v3 OR cited OR citing OR "Section 5.3" OR "Section 8"` | Confirmed arXiv:2605.23362v2 (Nov 2026); no v3 or citing resolution located. |
| 6 | `"Junghyun Lee" "Alexandre Proutiere" 2026 OR "Se-Young Yun" 2026 "judges" OR "minimax" OR "estimation"` | Confirmed arXiv:2605.23362 / OpenReview; no follow-up resolving §5.3/§8. |
| 7 | `"heavy-tailed" "mean estimation" "l_p" OR "ell_p" "phase transition" "p > 2" OR "coordinate-wise median-of-means"` | Identified Aden-Ali, Cherapanamjeri, Høgsgaard, Larsen, Zhivotovskiy (arXiv:2611.20176, NeurIPS 2026) — fixed-sample vector model. |
| 8 | `"active" OR "budget" "mean estimation" "l_p" OR "ell_p" "high-probability" minimax "adaptive" "variances"` | Returned active learning / variance-adaptive bandit papers; no multi-judge $\ell_p$ quantile characterization. |
| 9 | `"Lugosi" "Mendelson" "Mean estimation and regression under heavy-tailed distributions" OR "Near-optimal mean estimators with respect to general norms"` | Verified PTRF 2019 and FoCM 2019 fixed-sample vector-observation scope. |
| 10 | `"2611.20176" OR "Phase Transitions in Heavy-Tailed Mean Estimation under"` | Verified full author list and NeurIPS acceptance of arXiv:2611.20176; fixed i.i.d. vector observations. |
| 11 | `"2605.23362" "Theorem 5.1" OR "Theorem 5.2" OR "Proposition 3.1" OR "Theorem 3.2" OR "openreview"` | Confirmed Theorem 3.2 optimal allocation $A_p^*(\sigma, c)$ and $j^*(k) = \arg\min_j c_j \sigma_{kj}^2$. |
| 12 | `"Carpentier" "active learning" "multi-armed bandits" OR "Antos" "Grover" "Szepesvari" "mean estimation" "l_p" OR "ell_p" OR "high-probability"` | Confirmed Antos–Grover–Szepesvári (2008/2010) and Carpentier et al. (ALT 2011) single-judge variance-adaptive active learning scope. |
| 13 | `"active mean estimation" OR "budgeted mean estimation" "l_p" OR "ell_p" "high-probability" OR "minimax" "adaptive"` | No paper matching multi-judge budgeted $\ell_p$ high-probability minimax characterization. |
| 14 | `"FRL-560" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "noisy judges" OR "2605.23362"` | Zero matches in public proof registries. |
| 15 | `"LLM judges" "budget" "minimax" "variance" 2025 OR 2026 arxiv` | Confirmed two primary papers: Saha et al. (arXiv:2602.15481) and Lee et al. (arXiv:2605.23362). |
| 16 | `"LLM-as-Judge on a Budget" Saha arxiv OR PMLR 2026` | Verified Saha, Wagde, Kveton (AISTATS 2026, PMLR 300:4375–4383, arXiv:2602.15481), single-judge ROBIN/ROBIN-HOOD. |
| 17 | `site:arxiv.org "2605.23362" OR "Instance-Optimal Estimation with Multiple LLM Judges on a Budget"` | Confirmed arXiv:2605.23362 abstract and scope. |
| 18 | `"2605.23362" "high-probability" OR "Gaussian" OR "delta" OR "Section 5.3" OR "joint confidence"` | No external paper or addendum resolving §5.3 indexed. |
| 19 | `"Junghyun Lee" OR "Sanghwa Kim" OR "Yassir Jedra" 2026 arxiv estimation OR judge OR minimax` | Confirmed NeurIPS 2026 and ICML 2026 CTB Workshop appearances of arXiv:2605.23362. |
| 20 | `"2611.20176" "high probability" OR "confidence" OR "budget" OR "allocation" OR "adaptive" OR "Theorem"` | Confirmed arXiv:2611.20176 studies fixed-sample vector observations with no budget allocation or multi-judge selection. |
| 21 | `"Alexandre Proutiere" 2026 papers OR publications OR arxiv` | Checked all 2026 papers by Proutière (diffusion RL, drifting RHC, random delays, linear sys-ID, Markov-chain clustering, LLM judges); no follow-up resolving FRL-560. |
| 22 | `"Se-Young Yun" 2026 arxiv OR NeurIPS "judges" OR "estimation"` | Confirmed arXiv:2605.23362 (NeurIPS 2026 / ICML 2026 CTB Workshop Best Paper); no follow-up resolving FRL-560. |
| 23 | `"Instance-Optimal Estimation with Multiple LLM Judges on a Budget" cited OR citations OR follow-up OR 2026` | No citing resolution found. |
| 24 | `"Near-optimal mean estimators with respect to general norms" "weak variance" OR "Gaussian mean width" OR "ell_p" OR "l_p"` | Confirmed Lugosi–Mendelson (2019) vector-sample general-norm framework. |
| 25 | `"adaptive" "Neyman allocation" OR "active mean estimation" "l_p" OR "ell_p" "lower bound" "minimax"` | Checked adaptive Neyman allocation (Clip-OGD / Sigmoid-FTRL) — variance/Neyman regret for scalar or fixed-norm mean estimation, distinct from FRL-560. |
| 26 | `"Bartl" "Mendelson" OR "Depersin" "Lecue" OR "Lee" "Valiant" "mean estimation" "l_p" OR "ell_p" "high probability"` | Verified fixed-sample vector-observation literature (Bartl–Mendelson, Depersin–Lecué, Lee–Valiant, Bartlett–Cherapanamjeri). |
| 27 | `"Depersin" "Lecue" "general norms" OR "l_p" OR "ell_p" "mean estimation" arxiv` | Confirmed arXiv:2102.00995 (PTRF 2022) Gaussian mean-width + weak-variance characterization for fixed i.i.d. vector samples. |
| 28 | `"Carpentier" "Munos" "stratified sampling" OR "Antos" "Grover" "Szepesvari" "Active learning in multi-armed bandits" "ell_p" OR "l_p" OR "minimax"` | Confirmed single-source stratified sampling / bandit active learning scope. |
| 29 | `"multi-judge" OR "multiple judges" "high-probability" "lower bound" "minimax" "score" OR "estimation" 2025 OR 2026` | Confirmed only arXiv:2605.23362 matches; leaves FRL-560 open. |
| 30 | `"Neufeld" "Gyorgy" "Szepesvari" OR "Aznag" "Goyal" "Perchet" "active" "mean estimation" "budget" "lower bound"` | Verified Neufeld et al. (ICML 2014) adaptive Monte Carlo bandit allocation (scalar mean MSE, distinct model). |
| 31 | `"2605.23362" "2026" "v3" OR "December 2026" OR "November 2026" OR "cited by"` | Confirmed v2 (Nov 2026) is the latest revision; no December 2026 v3 or citing resolution indexed. |
| 32 | `"Peherstorfer" "Willcox" "Gunzburger" "Multifidelity" "budget" OR "variance" "minimax"` | Confirmed SIAM 2016/2018 multifidelity Monte Carlo focuses on scalar mean MSE via control variates. |
| 33 | `"Cherapanamjeri" "Hopkins" "mean estimation" "general norms" OR "l_p" "STOC" OR "NeurIPS"` | Verified fixed-sample vector-observation sub-Gaussian estimation lineage. |
| 34 | `"Minsker" "mean estimation" "l_p" OR "ell_p" OR "median-of-means" "sub-Gaussian" 2023 OR 2024 OR 2025 OR 2026` | Verified Minsker (COLT 2023 / MSL 2023) and Minsker–Strawn (SIMODS 2024) fixed-sample MoM refinements. |

*(One combined author query for Proutière/Yun returned an empty search-tool error and was immediately split and completed as queries #21 and #22.)*

---

## 3. Limitations

Web search cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived seminar notes, or non-public OpenReview discussion threads. Direct full-text inspection of `arXiv:2611.20176` appendices and `arXiv:2605.23362` OpenReview discussion threads was limited to indexed summaries and bibliographic records. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature verification and priority confirmation remain pending.
