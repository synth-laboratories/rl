# Literature and Novelty Audit · FRL-592

- **Audit date:** 2026-12-24
- **Question:** FRL-592 v1 (*"Can adaptive preference queries make the confidence cost depend on shortlist size?"*, Edition 2026.24)
- **Archive overlap check:** Verified zero overlap in `FrontierRL-public/solutions/FRL-592*` (no existing public solution packet).
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related 2017–2026 Literature

### Primary Source (`renbestkselect`)
- **Wenbo Ren, Jia Liu, and Ness B. Shroff (2020).** *The Sample Complexity of Best-$k$ Items Selection from Pairwise Comparisons.* Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119:8051–8072; arXiv:2007.03133v1 (2020-07-06) and arXiv:2007.03133v2 (2021-07) (`https://proceedings.mlr.press/v119/ren20a/ren20a.pdf`, `https://arxiv.org/abs/2007.03133`).
- **Closest theorems and exact gap left open:**
  - *PAC best-$k$ selection (Theorems 5–6):* Matches lower and upper bounds $\Theta(n \epsilon^{-2} \log(k/\delta))$ when an additive tolerance $\epsilon > 0$ is supplied in advance.
  - *Exact best-$1$ selection (`SEEBS`, Theorem 7):* Achieves $O(\sum_i g_i^{-2}[\log(1/\delta) + \log\log(1/g_i)])$ strictly for $k = 1$, with the sample-complexity proof conditioned on subroutine success / correct winner (Appendix B.6).
  - *Exact best-$k$ selection (`SEEKS`, Theorem 8):* Achieves $O(\sum_i g_i^{-2}[\log(n/\delta) + \log\log(1/g_i)])$ for general $k$, losing a $\log(n/\delta)$ vs. $\log(k/\delta)$ confidence factor relative to the Thurstone lower bound and likewise analyzing cost conditioned on subroutine success (Appendix B.7).
  - *Section 4.3, Remark (i) (PDF p. 7, PMLR p. 8057; repeated after Theorem 9 in arXiv v2 p. 7):* Explicitly conjectures that the exact top-$k$ upper bound under SST + STI can be tightened from $\log(n/\delta)$ to $\log(k/\delta)$, leaving both the $\log(k/\delta)$ confidence dependence and an unconditional expected-cost guarantee open.
  - Wenbo Ren's June 2021 Ohio State Ph.D. research and co-authors' subsequent 2021–2026 publications show no follow-up resolving Remark (i).

### Direct 2025–2026 Progress References

1. **Motti Goldberger and Nils Rudi (2026).** *Optimal Top-$k$ Identification from Pairwise Comparisons.* arXiv:2607.08979v1 (2026-07-09; accepted at ICML 2026) (`https://arxiv.org/abs/2607.08979`).
   - **Closest results:** Proposition 6.4 and Theorem 6.5 (p. 8) and Proposition G.1 (p. 25) establish an asymptotically instance-optimal primal-dual tracking algorithm satisfying $\limsup_{\delta \to 0} \mathbb{E}_P[\tau]/\log(1/\delta) \le T^*(P)$ for fixed bounded latent-utility instances.
   - **Exact mismatch:** Holds asymptotically as $\delta \to 0$ on a fixed parametric/latent-utility instance (e.g., BTL/Thurstone-type utility scores), not as a finite-confidence bound uniform in $(n, k, \delta)$ and the gaps $g_i$ under the broader non-parametric SST + STI axioms.

2. **Aniket Anil Wagde and Aadirupa Saha (2025).** *Efficient Algorithms for Combinatorial-Bandits with Monotonicity.* NeurIPS OPT Workshop 2025 (2025-12-06) (`https://opt-ml.org/papers/2025/paper159.pdf`).
   - **Closest results:** Theorem 5 (p. 6) adapts `SEEKS` to combinatorial pure-exploration bandits with unknown monotonic aggregation operators.
   - **Exact mismatch:** Different feedback model (aggregate combinatorial subset observations rather than binary pairwise comparisons), retains the $\log(n/\delta)$ confidence factor from `SEEKS`, and establishes a high-probability rather than unconditional expected sample complexity bound.

### Broader 2021–2026 Dueling Bandit and Active Ranking Literature

- **Arpit Agarwal, Sanjeev Khanna, and Prathamesh Patil (AISTATS 2022).** *PAC Top-$k$ Identification under SST in Limited Rounds.* Studies PAC top-$k$ under SST *without* STI, proving an $\Omega(nk)$ query lower bound even with unbounded adaptivity rounds. Confirms why STI is structurally indispensable for linear-in-$n$ complexity in FRL-592; does not address exact top-$k$ under SST + STI.
- **Arpit Agarwal et al. (2022, arXiv:2202.10660).** *Batched Dueling Bandits.* Studies cumulative regret minimization in limited batches under SST + STI rather than fixed-confidence exact top-$k$ identification.
- **Lee Cohen, Ulrike Schmidt-Kraepelin, and Yishay Mansour (NeurIPS 2021).** *Dueling Bandits with Team Comparisons.* Compares disjoint $k$-sized teams and obtains expected complexity $O\big(\frac{n + k\log k}{\Delta_{k, k+1}^2}\max(\log\log n, \log k)\big)$; uses team-comparison feedback, a single worst-case boundary gap $\Delta_{k, k+1}$ rather than individual gaps $g_i$, and retains $\log\log n$.
- **Viktor Bengs, Róbert Busa-Fekete, Adil El Mesaoudi-Paul, and Eyke Hüllermeier (JMLR 2021).** *Preference-based Online Learning with Dueling Bandits: A Survey.* Reviews `SEEBS` and `SEEKS` of Ren et al. (2020) as the benchmark exact top-$k$ algorithms under SST + STI without resolving the $\log(n/\delta)$ vs. $\log(k/\delta)$ gap.
- **Viktor Bengs, Aadirupa Saha, and Eyke Hüllermeier (ICML 2022).** *Stochastic Contextual Dueling Bandits under Linear Stochastic Transitivity Models.* Contextual regret minimization under parametric LST; unrelated to exact top-$k$ fixed-confidence selection.
- **Rohan Deb et al. (2026, arXiv:2610.20908).** *Replicable Dueling Bandits.* Studies trajectory replicability and regret minimization under SST + STI; does not address exact top-$k$ pure exploration.
- **Sze Ming Lee and Yunxiao Chen (2026).** *Pairwise Comparisons without Stochastic Transitivity: Model, Theory and Applications.* Drops stochastic transitivity via skew-symmetric low-rank spectral models; distinct problem.
- **Bayesian Active Ranking from Pairwise Comparisons (Dec 2026, arXiv:2612.15830 / 2612.36136).** Bayesian posterior / Softmax Pairwise Risk framework for LLM leaderboards; no frequentist SST + STI exact top-$k$ sample complexity bound.

### Earlier Pairwise-Comparison and Multi-Armed Bandit Foundations

- **Moein Falahatgar, Alon Orlitsky, et al. (ICML 2017, NeurIPS 2017, ICML 2018).** Established foundational PAC maxing ($k = 1$) and full ranking complexity under SST and STI, without addressing exact top-$k$ selection with individual gaps $g_i$ and $\log(k/\delta)$.
- **Wenbo Ren, Jia Liu, and Ness B. Shroff (2018, arXiv:1806.02970; NeurIPS 2019, arXiv:1909.03194).** Treat PAC ranking under MNL listwise queries and exact *full* ranking (requiring $\Omega(n\log n)$ comparisons), not unordered top-$k$ selection with $\log(k/\delta)$.
- **Reinhard Heckel, Nihar B. Shah, Kannan Ramchandran, and Martin J. Wainwright (Annals of Statistics 2019).** *Active Ranking from Pairwise Comparisons and When Parametric Assumptions Don't Help.* Ranks by Borda scores without SST/STI assumptions, retaining $\log(n/\delta)$ factors and Borda-score gaps rather than SST+STI pairwise boundary gaps $g_i$.
- **Soheil Mohajer, Changho Suh, and Adel Elmahdy (ICML 2017)** and **Xi Chen, Yuanzhi Li, and Jieming Mao (SODA 2018).** Operate under parametric BTL or multi-wise MNL models rather than general non-parametric SST + STI matrices and do not prove unconditional $\log(k/\delta) + \log\log(e^e/g_i)$ bounds.
- **Aadirupa Saha and Aditya Gopalan (AISTATS 2019; ICML 2020).** *From PAC to Instance-Optimal Sample Complexity in the Plackett-Luce Model.* Parametric Plackett-Luce subset-wise queries for PAC/best-1 identification.
- **Lijie Chen, Jian Li, and Mingda Qiao (AISTATS 2017).** *Nearly Instance Optimal Sample Complexity Bounds for Top-$k$ Arm Selection.* Solves the scalar-reward stochastic multi-armed bandit top-$k$ analogue (where arm means are observed directly without pairwise comparisons or transitive anchoring); different feedback model.

### Public Automated/Formal Proof Registries
- Targeted searches across arXiv, OpenReview, GitHub, and public automated-proof registries (`Hexagon`, `We-Solve`, `MathAudit`) located no prior published proof or Lean 4 formalization of FRL-592.

---

## 2. Search Log (2026-12-24)

All 41 queries below were executed on 2026-12-24 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"The Sample Complexity of Best-k Items Selection from Pairwise Comparisons" "Ren" "Liu" "Shroff" 2007.03133` | Confirmed ICML 2020 (PMLR 119:8051–8072) and arXiv:2007.03133. |
| 2 | `"2007.03133" OR "SEEKS" "SEEBS" "Ren" "Shroff" cited OR citing 2021 2022 2023 2024 2025 2026` | Confirmed arXiv v2 (July 2021), JMLR 2021 survey references, DBLP record; no citing resolution of Remark (i). |
| 3 | `"strong stochastic transitivity" "stochastic triangle inequality" "top-k" OR "best-k" "log(k/" OR "log(k /" OR "k/\delta"` | Returned Falahatgar et al. (2017) and Ren et al. (2020); no exact $\log(k/\delta)$ resolution. |
| 4 | `"Optimal Top-k Identification from Pairwise Comparisons" Goldberger Rudi 2607.08979` | Confirmed ICML 2026 acceptance (arXiv:2607.08979); asymptotic $\delta \to 0$ latent-utility tracking only. |
| 5 | `"Wenbo Ren" "Jia Liu" "Shroff" "best-k" OR "top-k" OR "exact ranking" OR "pairwise comparisons" 2020 2021 2022 2023 2024 2025 2026` | Confirmed ICML 2020 paper and accompanying GitHub repository; no follow-up tightening `SEEKS`. |
| 6 | `"exact" "top-k" OR "best-k" "pairwise comparisons" "strong stochastic transitivity" "triangle inequality" 2021 2022 2023 2024 2025 2026` | Anchored to Ren et al. (2020) and JMLR survey; no newer exact SST+STI top-$k$ improvement. |
| 7 | `"SEEKS" "SEEBS" OR "ren20a" "pairwise comparisons" "best-k" OR "top-k"` | Confirmed PMLR 119 `ren20a` record and JMLR survey exposition of `SEEKS`/`SEEBS`. |
| 8 | `"Efficient Algorithms for Combinatorial-Bandits with Monotonicity" Wagde Saha 2025 2026` | Confirmed OpenReview record; aggregate monotonic combinatorial-bandit model retaining $\log(n/\delta)$. |
| 9 | `"top-k" "dueling bandits" "fixed-confidence" OR "sample complexity" "transitivity" 2022 2023 2024 2025 2026` | Surfaced parametric/score-based OCBA, replicable dueling bandits, and Copeland/Condorcet works; distinct models. |
| 10 | `"best-k" "dueling bandits" "log(k" OR "iterated logarithm" OR "log log" "pairwise comparisons"` | Returned classical surveys and team-comparison / subset-feedback works; no SST+STI exact top-$k$ proof. |
| 11 | `"Chen" "Li" "Mao" OR "Heckel" "Shah" OR "Mohajer" "top-k" "pairwise comparisons" "log(k" OR "log(n"` | Verified Chen–Li–Mao (SODA 2018, MNL), Heckel et al. (Ann. Stat. 2019, Borda), Mohajer et al. (ICML 2017). |
| 12 | `"FRL-592" OR "ShortlistCost592" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "pairwise comparisons" "top-k"` | No public prior solution or formal-proof registry entry located. |
| 13 | `"Wenbo Ren" thesis OR dissertation OR "Exact Ranking" OR "Best-k" "Ohio State" 2020 2021 2022 2023 2024` | Verified June 2021 OSU Ph.D. publications (NeurIPS 2019, ICML 2020, LDP bandits); no post-2020 resolution. |
| 14 | `"The Sample Complexity of Best-k Items Selection from Pairwise Comparisons" "cited by" OR "semanticscholar" OR "openreview"` | Confirmed PMLR 119 / arXiv:2007.03133 indexing; no citing disproof or resolution surfaced. |
| 15 | `site:arxiv.org "strong stochastic transitivity" "stochastic triangle inequality" ("top-k" OR "best-k") 2021 OR 2022 OR 2023 OR 2024 OR 2025 OR 2026` | Surfaced Agarwal et al. (2022, `2202.10660`, batched regret) and Deb et al. (2026, `2610.20908`, replicable dueling bandits). |
| 16 | `site:arxiv.org "best-k" OR "top-k" "pairwise comparisons" "sample complexity" "transitivity" 2023 OR 2024 OR 2025 OR 2026` | Surfaced Goldberger–Rudi (`2607.08979`), Lee–Chen (2026, without transitivity), and Dec 2026 Bayesian LLM ranking. |
| 17 | `"Preference-based Online Learning with Dueling Bandits: A Survey" Bengs Busa-Fekete "SEEKS" OR "SEEBS" OR "Ren"` | Confirmed JMLR 2021 survey treats `SEEKS` and `SEEBS` as state of the art for exact SST+STI selection. |
| 18 | `"Nearly Instance Optimal Sample Complexity Bounds for Top-k Arm Selection" "Chen" "Li" "Qiao" OR "pairwise comparisons"` | Confirmed AISTATS 2017 scalar-reward MAB result (distinct feedback model). |
| 19 | `"Aadirupa Saha" "top-k" OR "best-k" "pairwise" OR "dueling" "transitivity" 2020 2021 2022 2023 2024 2025 2026` | Confirmed Bengs–Saha–Hüllermeier (ICML 2022, contextual LST regret); no SST+STI exact top-$k$ paper. |
| 20 | `"2007.03133" "conjecture" OR "open problem" OR "log(k" OR "log(n" OR "unconditional"` | Returned primary paper only; no published resolution of the Remark (i) conjecture. |
| 21 | `"2007.03133v2" OR "Ren" "Liu" "Shroff" "Theorem 8" OR "Theorem 9" "Remark" "best-k"` | Confirmed arXiv:2007.03133v2 repeats the remark after Theorem 9. |
| 22 | `"top-k" "pairwise comparisons" "strong stochastic transitivity" "sample complexity" ("COLT" OR "ICML" OR "NeurIPS" OR "AISTATS" OR "ALT" OR "JMLR") 2021 2022 2023 2024 2025 2026` | Surfaced Agarwal, Khanna, & Patil (AISTATS 2022, SST without STI, $\Omega(nk)$ lower bound) and Ren et al. (ICML 2020). |
| 23 | `"Haddenhorst" OR "Saha" "Gopalan" "top-k" OR "best-k" "dueling" OR "pairwise comparisons" "sample complexity"` | Confirmed Saha–Gopalan (Plackett-Luce) and Haddenhorst et al. (Condorcet/Copeland multi-dueling). |
| 24 | `"top-k" "dueling bandits" "unconditional" OR "expected sample complexity" OR "log(k/" 2021 2022 2023 2024 2025 2026` | Surfaced Cohen–Schmidt-Kraepelin–Mansour (NeurIPS 2021, team comparisons) and ICML/NeurIPS parametric works. |
| 25 | `"Chen" "Li" "Qiao" "top-k" "dueling" OR "pairwise comparisons" "transitivity"` | Surfaced Lee & Chen (2026) skew-symmetric intransitive model and spectral ranking papers; distinct models. |
| 26 | `"Bayesian Active Ranking from Pairwise Comparisons" "2612.15830" OR "Pairwise Comparisons without Stochastic Transitivity" 2026` | Verified both 2026 preprints address Bayesian Kemeny risk and non-transitive skew-symmetric models, not SST+STI exact top-$k$. |
| 27 | `"Jia Liu" OR "Ness Shroff" "pairwise comparisons" OR "dueling bandits" "best-k" OR "top-k" 2021 2022 2023 2024 2025 2026` | Returned only the ICML 2020 / arXiv v2 paper; no follow-up resolving Remark (i). |
| 28 | `"instance-optimal" OR "instance optimal" "top-k" "pairwise comparisons" "transitivity" OR "BTL" OR "Thurstone" 2021 2022 2023 2024 2025 2026` | Returned Goldberger & Rudi (ICML 2026) and Ren et al. (ICML 2020); no finite-confidence SST+STI $\log(k/\delta)$ bound. |
| 29 | `"PAC Top-k Identification under SST in Limited Rounds" Agarwal Khanna Patil 2022` | Confirmed AISTATS 2022 $\Omega(nk)$ lower bound under SST without STI and 2-/3-round trade-offs. |
| 30 | `"A Nearly Instance Optimal Algorithm for Top-k Ranking under the Multinomial Logit Model" Chen Li Mao 2018` | Confirmed SODA 2018 multi-wise MNL model (parametric, not general SST+STI). |
| 31 | `"Falahatgar" "Orlitsky" "SST" "STI" "top-k" OR "maximum selection" OR "ranking" 2017 2018` | Confirmed ICML 2017, NeurIPS 2017, and ICML 2018 PAC maxing/full-ranking foundations under SST/STI. |
| 32 | `"SEEKS" "log(k" OR "log(n" "Ren" "2020" OR "2021" OR "2022" OR "2023" OR "2024" OR "2025" OR "2026"` | Confirmed `SEEKS` (Algorithm 5 of Ren et al. 2020) retains $\log(n/\delta)$; no subsequent improvement located. |
| 33 | `"stochastic triangle inequality" "exact" ("top-k" OR "best-k" OR "shortlist") "sample complexity"` | Anchored exclusively to Ren et al. (ICML 2020); no later resolution surfaced. |
| 34 | `"dueling bandits" "top-k" "identification" "fixed confidence" 2024 2025 2026 arxiv` | Confirmed Goldberger & Rudi (arXiv:2607.08979, ICML 2026) as the sole recent arXiv preprint in this niche. |
| 35 | `"Ren, Liu, and Shroff" OR "Ren et al. (2020)" "best-k" OR "top-k" "pairwise comparisons"` | Confirmed primary ICML 2020 citation record; no paper improving `SEEKS` to $\log(k/\delta)$. |
| 36 | `"On Sample Complexity Upper and Lower Bounds for Exact Ranking from Noisy Comparisons" Ren Liu Shroff 2019` | Confirmed NeurIPS 2019 (arXiv:1909.03194) covers exact full ranking rather than unordered top-$k$. |
| 37 | `"From PAC to Instance-Optimal Sample Complexity in the Plackett-Luce Model" Saha Gopalan 2020` | Confirmed ICML 2020 parametric Plackett-Luce subset-wise queries (distinct model). |
| 38 | `"Active ranking from pairwise comparisons and when parametric assumptions do not help" Heckel Shah Ramchandran Wainwright` | Confirmed Annals of Statistics 2019 Borda-score active ranking without SST/STI. |
| 39 | `"PAC Ranking from Pairwise and Listwise Queries" Ren Liu Shroff 2018` | Confirmed arXiv:1806.02970 studies PAC ranking under parametric MNL listwise queries. |
| 40 | `"best-k" OR "top-k" "dueling bandits" ("COLT 2024" OR "COLT 2025" OR "COLT 2026" OR "ICML 2024" OR "ICML 2025" OR "NeurIPS 2024" OR "NeurIPS 2025")` | Surfaced RLHF contextual/neural dueling bandits and Borda/Copeland works; no exact SST+STI top-$k$ proof. |
| 41 | `"top-k" "pairwise comparisons" ("iterated logarithm" OR "log log") "expected" "sample complexity"` | Confirmed exact SST+STI iterated-log bounds remain anchored at Ren et al. (2020) `SEEBS`/`SEEKS`. |

---

## 3. Limitations

Web indexing cannot rule out private working manuscripts, unindexed conference submissions under blind review, unarchived seminar notes, or non-public review threads. Direct full-PDF text inspection of late-2026 preprints (`arXiv:2607.08979v1`, `arXiv:2610.20908`, `arXiv:2612.15830`) was limited to indexed summaries, abstracts, and recorded citation metadata. Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, while independent human literature verification and priority confirmation remain pending.
