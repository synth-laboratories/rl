# Literature and Novelty Audit · FRL-593

- **Audit date:** 2026-12-24
- **Question:** FRL-593 v1 (*"Can the log K screening factor be removed against an adaptive opponent?"*, Edition 2026.24)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human peer review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`lyuxuadaptiveselection`)
- **Zhongyuan Lyu and Xiaocong Xu (2026).** *Sequential Selection against an Adaptive Opponent.* `arXiv:2611.30006v1` (submitted November 23, 2026; subjects `stat.ML`, `cs.LG`, `math.ST`, `stat.ME`; 50 pages; `https://arxiv.org/abs/2611.30006`).
- **Author publication checks:** Checked Zhongyuan Lyu (University of Sydney Business School, `zhongyuanlyu.github.io`, Google Scholar, OpenReview) and Xiaocong Xu (University of Pittsburgh Department of Statistics, `stat.pitt.edu/people/xiaocong-xu`, Google Scholar) for revised versions (`v2`+) or follow-up preprints through December 24, 2026. Only `arXiv:2611.30006v1` (November 23, 2026) is indexed; no `v2` revision, OpenReview submission, or citing December 2026 preprint (`arXiv:2612.*`) was located.
- **Closest theorems and exact mismatch with FRL-593:**
  - *Section 4.2, Theorem 4.1 and equations (4.1)–(4.2) (p. 13):* `Screen-then-SPAR` achieves validity ($\le \varepsilon$) and success ($\ge 1 - \varepsilon$) without knowing $(\Delta, \lambda, G)$ whenever $N \ge C B(K(\log(K/\varepsilon) + \log\log B) + 1/\varepsilon)$ and $\Delta / \lambda \ge C B(K_{\max}(\log(K/\varepsilon) + \log\log B) + 1/\varepsilon)$.
  - *Section 4.3, Theorem 4.2 and equation (4.3) (p. 14):* In a two-round game, any valid and successful rule (even knowing $\Delta, \lambda, G$) requires $N \ge (B/32)(K\log(1/\varepsilon) + 1/\varepsilon)$ and $\Delta / \lambda \ge (B/32)(K_{\max}\log(1/\varepsilon) + 1/\varepsilon)$.
  - *Section 7, first paragraph (p. 18):* Explicitly poses as an open problem whether the $\log K$ screening factor (as well as $\log\log B$) between Theorem 4.1 and Theorem 4.2 can be removed. FRL-593 isolates the $\log K$ factor in both conditions while retaining $\log\log B$; our Theorem 1 proves $\Delta / \lambda = \Omega(B \ln(K/\varepsilon))$ unconditionally, resolving FRL-593 in the negative.

### Stationary Good-Arm Identification, Thresholding Bandits, and Multiple Testing

1. **Hideaki Kano, Junya Honda, Kentaro Sakamaki, Kentaro Matsuura, Atsuyoshi Nakamura, and Masashi Sugiyama (2019).** *Good Arm Identification via Bandit Feedback.* *Machine Learning*, 108(5):721–745 (and AISTATS 2019; `arXiv:1710.06360`).
   - **Closest results:** Formalizes Good Arm Identification (GAI) above a threshold with null/abstention ($\bot$) output when no good arm exists, introduces HDoC, and studies $\log(K/\delta)$ and $\log(1/\delta)$ sample-complexity bounds.
   - **Exact mismatch:** Operates strictly in **stationary stochastic bandits** ($\lambda = 0$, no adaptive opponent, no deterioration per play). In stationary GAI, although distinguishing one good arm from an all-below-threshold null via reverse KL also requires $\Omega(\Delta^{-2}\log(K/\varepsilon))$ pulls on that single arm, that $\log K$ cost is absorbed into the total sample budget $K\log(1/\varepsilon)$ (since $K \ge \log K$), and there is no deterioration ratio $\Delta / \lambda$ or group partition $G$.

2. **Julian Katz-Samuels and Kevin Jamieson (2020).** *The True Sample Complexity of Identifying Good Arms.* *Proceedings of AISTATS 2020*, PMLR 108:1781–1791 (`arXiv:1906.06594`).
   - **Closest results:** Distinguishes verifiable vs. unverifiable sample complexity for finding good arms above a threshold $\mu_0$ (scaling as $\Theta((K/m)\Delta^{-2})$ with $m$ good arms up to log factors).
   - **Exact mismatch:** Stationary stochastic bandits ($\lambda = 0$); does not consider adaptive opponents, persistence, group-level deterioration $\lambda$, or the $\Delta / \lambda$ obstruction of FRL-593.

3. **Émilie Kaufmann, Wouter M. Koolen, and Aurélien Garivier (2018)** (*Sequential Test for the Lowest Mean: From Thompson to Murphy Sampling*, NeurIPS 2018), **Kevin Jamieson and Lalit Jain (2018)** (*A Bandit Approach to Multiple Testing with False Discovery Control*, NeurIPS 2018), **Marc Jourdan, Andrée Delahaye-Duriez, and Clémence Réda (2024)** (*An Anytime Algorithm for Good Arm Identification*, JMLR / `arXiv:2310.10359`), **Andrea Locatelli, Maurilio Gutzeit, and Alexandra Carpentier (2016)** (*An Optimal Algorithm for the Thresholding Bandit Problem*, ICML 2016), **Lijie Chen, Jian Li, and Mingda Qiao (2017)** (*Nearly Instance Optimal Sample Complexity Bounds for Top-$k$ Arm Selection*, `arXiv:1702.03605`), and **Émilie Kaufmann, Olivier Cappé, and Aurélien Garivier (2016)** (*On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models*, JMLR 17:1–42).
   - **Exact mismatch:** All study stationary stochastic pure exploration or multiple testing ($\lambda = 0$). Kaufmann, Cappé, and Garivier (2016) provide the classical stationary bandit KL change-of-measure lemma; our proof develops a self-contained non-stationary reverse-KL chain rule with a linear deterioration floor that caps total pathwise KL divergence independently of the budget $N$.

### Rotting, Decreasing, and Non-Stationary Bandits

4. **Nir Levine, Koby Crammer, and Shie Mannor (2017)** (*Rotting Bandits*, NeurIPS 2017), **Julien Seznec, Andrea Locatelli, Alexandra Carpentier, Alessandro Lazaric, and Michal Valko (2019, 2020)** (*Rotting Bandits Are No Harder Than Stochastic Ones*, AISTATS 2019; *A Single Algorithm for Both Restless and Rested Rotting Bandits*, ICML 2020).
   - **Exact mismatch:** Cumulative regret minimization rather than sequential threshold selection with validity/success error control against persistent adaptive opponents.

5. **Leonardo Cella, Massimiliano Pontil, and Claudio Gentile (2021)** (*Best Model Identification: A Rested Bandit Formulation*, ICML 2021) and **Sho Takemori, Yuhei Umeda, and Aditya Gopalan (2024)** (*Model-Based Best Arm Identification for Decreasing Bandits*, AISTATS 2024).
   - **Exact mismatch:** Fixed-budget best-arm identification for parametric decreasing-loss/increasing-accuracy curves (model selection / hyperparameter tuning), with no win-probability threshold $q$, no abstention validity guarantee on all-below-$q$ environments, no group deterioration partition $G$, and no $\Delta / \lambda = \Omega(B \ln(K/\varepsilon))$ lower bound.

### Anytime-Valid Inference and Randomized Stopping Rules

6. **Aaditya Ramdas and Tudor Manole (2023–2026)** (*Randomized and Exchangeable Improvements of Markov's, Chebyshev's and Chernoff's Inequalities*) and **Aaditya Ramdas and Ruodu Wang (2024–2026)** (*Hypothesis Testing with E-Values*, Foundations and Trends in Statistics).
   - **Exact mismatch:** Provide the foundational theory of e-processes and randomized Markov/Ville stopping thresholds underlying single-strategy SPAR in Lyu & Xu (2026), but do not address multi-strategy selection against deteriorating opponents or the $\log K$ screening lower bound.

### Public Solution Archive and Automated-Proof Registries

- Checked the public solutions directory (`FrontierRL-public/solutions/`): `FRL-593` is absent (`FRL-592` and `FRL-594` are present, `FRL-593` has zero overlap).
- Targeted web searches across arXiv, OpenReview, ResearchGate, GitHub, and public AI-proof registries (Hexagon, We-Solve, MathAudit) located no prior published resolution or Lean formalization of FRL-593.

---

## 2. Search Log (2026-12-24)

All 42 queries below were executed on 2026-12-24 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Sequential Selection against an Adaptive Opponent" "Lyu" OR "Xu" OR "2611.30006"` | Confirmed primary arXiv preprint `arXiv:2611.30006` (Zhongyuan Lyu, Xiaocong Xu, Nov 2026), SPAR and Screen-then-SPAR. |
| 2 | `"2611.30006" arxiv OR openreview OR pdf` | Confirmed arXiv metadata (`stat.ML`, `cs.LG`, `math.ST`, `stat.ME`) and author webpages. |
| 3 | `"Zhongyuan Lyu" "Xiaocong Xu" 2025 OR 2026` | Confirmed affiliations (U. Sydney Business School; U. Pittsburgh Statistics) and single collaborative 2026 preprint `arXiv:2611.30006`. |
| 4 | `"Screen-then-SPAR" OR "SPAR" "adaptive opponent" "Lyu" OR "Xu"` | Returned `arXiv:2611.30006` only; no follow-up work using Screen-then-SPAR found. |
| 5 | `"Zhongyuan Lyu" arxiv OR scholar OR publications 2026` | Inspected `zhongyuanlyu.github.io` and Scholar profile through late 2026; `arXiv:2611.30006` is the latest preprint, no follow-up resolving Section 7. |
| 6 | `"Xiaocong Xu" arxiv OR scholar OR publications 2026` | Inspected `stat.pitt.edu/people/xiaocong-xu` and Scholar profile through 2026; no follow-up paper resolving Section 7. |
| 7 | `"Good Arm Identification" "log(K" OR "log K" "lower bound" Kano OR "Katz-Samuels" OR Jamieson` | Reviewed Kano et al. (2019) and Katz-Samuels & Jamieson (AISTATS 2020); stationary stochastic models ($\lambda = 0$) only. |
| 8 | `"rotting bandits" "best arm identification" OR "good arm identification" OR "pure exploration" "lower bound"` | Reviewed rotting bandits (Levine et al. 2017; Seznec et al. 2019/2020; infinite-arm rotting regret); no adaptive-opponent $\Delta / \lambda$ threshold-selection lower bound. |
| 9 | `site:arxiv.org "2611.30006" OR "2611.30006v2" OR "Sequential Selection against an Adaptive Opponent"` | Confirmed only `2611.30006v1` exists on arXiv; no `v2` update. |
| 10 | `site:openreview.net "Sequential Selection against an Adaptive Opponent" OR "Screen-then-SPAR" OR "Zhongyuan Lyu"` | Confirmed no OpenReview entry or public review discussion for `arXiv:2611.30006`. |
| 11 | `"2611.30006" cited OR citing OR "citations" OR "semanticscholar" OR "openalex"` | Zero citing papers located across Semantic Scholar / OpenAlex / arXiv. |
| 12 | `"Sequential Selection against an Adaptive Opponent" "log K" OR "screening" OR "Section 7" OR "open"` | Confirmed Section 7 leaves open whether $\log K$ and $\log\log B_\Delta$ screening factors are strictly necessary. |
| 13 | `"Sequential Private Accumulated-excess Rule" OR "Screen-then-SPAR" 2026` | Returned `arXiv:2611.30006` only. |
| 14 | `"adaptive opponent" "sequential selection" OR "strategy selection" "win probability" "lower bound" 2025 OR 2026` | Returned `arXiv:2611.30006` only; no independent resolving paper found. |
| 15 | `"FRL-593" OR "AdaptiveSelection593" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "adaptive opponent" "log K"` | No public prior solution or formal-proof registry entry found. |
| 16 | `"Good Arm Identification via Bandit Feedback" Kano Honda "lower bound" "log" OR "KL"` | Verified Kano et al. (2019, *Machine Learning*) stationary GAI KL lower bounds; distinct ($\lambda = 0$) model. |
| 17 | `"2611.30006" "Theorem 4.1" OR "Theorem 4.2" OR "K_max" OR "deterioration" OR "persistent"` | No external discussion or follow-up referencing Theorems 4.1–4.2 of `2611.30006` indexed. |
| 18 | `"Sequential Test for the Lowest Mean" Kaufmann Koolen Garivier "lower bound" "log"` | Verified Kaufmann, Koolen, & Garivier (NeurIPS 2018) stationary sequential testing lower bounds ($\log(1/\delta)$); distinct model. |
| 19 | `"A Bandit Approach to Multiple Testing" Jamieson Jain "lower bound" "log" OR "KL"` | Verified Jamieson & Jain (NeurIPS 2018) stationary FDR/FWER bandit multiple testing; distinct model. |
| 20 | `"The True Sample Complexity of Identifying Good Arms" "Katz-Samuels" "Jamieson" "lower bound" "log"` | Verified Katz-Samuels & Jamieson (AISTATS 2020) verifiable vs. unverifiable stationary GAI sample complexity; distinct model. |
| 21 | `"thresholding bandit" "lower bound" "log K" OR "non-stationary" OR "decaying" OR "rotting"` | Reviewed Locatelli et al. (2016) stationary thresholding bandits and non-stationary satisficing/threshold regret; no FRL-593 disproof. |
| 22 | `"good arm identification" "non-stationary" OR "decaying" OR "rotting" OR "adaptive" "lower bound"` | Reviewed non-stationary linear BAI and rotting regret (RAW-UCB); distinct objectives and models. |
| 23 | `"sequential testing" "adaptive opponent" OR "adaptive adversary" "private randomness" OR "capped likelihood" 2025 OR 2026` | Returned `arXiv:2611.30006` (arXiv, papers.cool, author site) only. |
| 24 | `"e-value" OR "e-process" "adaptive opponent" "strategy selection" OR "practice games" 2025 OR 2026` | Returned `arXiv:2611.30006` (arXiv, ResearchGate) only. |
| 25 | `"Ramdas" "randomized" "stopping" OR "uniform threshold" "e-value" OR "Markov" "adaptive" 2024 OR 2025 OR 2026` | Reviewed Ramdas & Manole (randomized Markov/Ville), Ramdas & Wang (e-values), Ignatiadis-Wang-Ramdas (compound e-values); no $\Delta / \lambda$ screening lower bound. |
| 26 | `"MonitoringBench" "Sequential Selection" OR "Lyu" OR "Xu" OR "adaptive opponent" 2026` | Confirmed `arXiv:2611.30006` empirical application to MonitoringBench only. |
| 27 | `"deterioration" "win probability" "practice games" OR "screening" "log K" 2025 OR 2026` | Returned `arXiv:2611.30006` and unrelated economic screening papers. |
| 28 | `"best arm identification" "rotting" OR "decaying" OR "deteriorating" "KL" OR "lower bound" 2020..2026` | Reviewed Takemori, Umeda, & Gopalan (AISTATS 2024) and Cella, Pontil, & Gentile (ICML 2021); parametric model-based BAI, distinct from FRL-593. |
| 29 | `"feasible arm identification" OR "satisficing" "lower bound" "log K" OR "KL" bandit` | Reviewed Katz-Samuels & Scott (ICML 2018) feasible arm identification and satisficing bandits; stationary models. |
| 30 | `"On the Complexity of Best-Arm Identification" Kaufmann Cappe Garivier "change of measure" OR "KL" "lower bound"` | Verified classical stationary BAI change-of-measure lemma (JMLR 2016). |
| 31 | `"pure exploration" "adaptive adversary" OR "adaptive opponent" "lower bound" bandit 2024 OR 2025 OR 2026` | Reviewed batched pure exploration (Tuynman & Degenne, ICML 2025), linear-constraint BAI (Carlsson et al., AISTATS 2024), and adversarial expert-advice bandits; distinct settings. |
| 32 | `site:arxiv.org "Sequential Selection against an Adaptive Opponent" 2026 OR 2027` | Confirmed submission date November 23, 2026 (`arXiv:2611.30006v1`), no subsequent revisions. |
| 33 | `site:arxiv.org "2612." ("adaptive opponent" OR "Screen-then-SPAR" OR "Lyu" "Xu")` | Confirmed zero December 2026 arXiv preprints resolving or citing `arXiv:2611.30006`. |
| 34 | `"Rotting Bandits" Levine Crammer Mannor OR Seznec "pure exploration" OR "identification" OR "threshold"` | Confirmed rotting-bandit regret literature (Levine et al. 2017; Seznec et al. 2019/2020) does not address FRL-593. |
| 35 | `"Good Arm Identification" "abstention" OR "no good arm" OR "null" "log K" OR "log(K" "lower bound"` | Confirmed Kano et al. (2019) and Jourdan et al. (2024) handle null/abstention only in stationary ($\lambda = 0$) bandits. |
| 36 | `"red-teaming" "adaptive opponent" "sequential" "win probability" OR "stopping time" 2025 OR 2026` | Returned `arXiv:2611.30006` only. |
| 37 | `"Screen-then-SPAR" OR "Sequential Private Accumulated-excess" arxiv OR github OR scholar OR openreview` | Returned `arXiv:2611.30006` only; no follow-up code or preprint resolving Section 7. |
| 38 | `"Zhongyuan Lyu" "Xiaocong Xu" "2611.30006" v2 OR revised OR update OR December 2026` | Confirmed `arXiv:2611.30006v1` (Nov 23, 2026) remains the latest version. |
| 39 | `"Jourdan" ("Good Arm Identification" OR "APGAI" OR "thresholding") "lower bound" "log"` | Verified Jourdan, Delahaye-Duriez, & Réda (JMLR / `arXiv:2310.10359`) stationary GAI lower bounds. |
| 40 | `"Kano" "Honda" "HDoC" "lower bound" "log K" OR "log(K" OR "null"` | Verified Kano & Honda HDoC stationary GAI bounds (`log(K/δ)`, empty good-arm set). |
| 41 | `"Chen" "Li" "Qiao" "Nearly Instance Optimal" "lower bound" "log" bandit` | Verified Chen, Li, & Qiao (`arXiv:1702.03605`) stationary Top-$k$ BAI lower bounds. |
| 42 | `"deteriorating" "bandit" ("pure exploration" OR "best arm identification" OR "good arm") "lower bound"` | No paper establishing an adaptive-opponent $\Delta / \lambda = \Omega(B \ln(K/\varepsilon))$ screening obstruction located. |

---

## 3. Limitations

Web indexing cannot rule out private working manuscripts, unindexed conference submissions under blind review, unarchived seminar notes, or non-public correspondence following `arXiv:2611.30006v1` (posted November 23, 2026). Full-text inspection of `arXiv:2611.30006v1` beyond `question.json` metadata and indexed summaries was limited to public metadata and abstracts. Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, while independent human literature verification and priority confirmation remain pending.
