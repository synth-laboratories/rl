# Literature and Novelty Audit · FRL-348

- **Audit date:** 2026-12-24
- **Question:** FRL-348 v1 (*"Can one fixed-budget learner attain the best error exponent on every thresholding instance?"*, Edition 2026.15)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`degennefixedexist`)
- **Rémy Degenne (2023).** *On the Existence of a Complexity in Fixed Budget Bandit Identification.* Proceedings of the 36th Annual Conference on Learning Theory (COLT 2023), PMLR 195:1131–1154; arXiv:2303.09468 (`https://arxiv.org/abs/2303.09468`, `https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf`).
- **Closest theorems and exact mismatch:**
  - *Section 6 (Conclusion, p. 12 of v1; p. 13 of COLT 2023 proceedings)* explicitly leaves open whether a universal optimal complexity/algorithm exists for **fixed-budget thresholding bandits**.
  - *Theorem 1 (p. 6)* characterizes the exact large-deviation error exponent of static (non-adaptive) proportion algorithms, yielding $\Gamma_{\mathrm{sp}}(\mu) = (2\sum_{i=1}^K \mu_i^{-2})^{-1}$ for unit-variance Gaussian thresholding.
  - *Theorem 7 (p. 11)* proves that for Gaussian arms on any identification task having a local hyperplane decision boundary, every consistent algorithm $A$ satisfies $\sup_\mu H_A(\mu)/H^{\mathrm{sp}}(\mu) \ge 1$ (equivalently $\inf_\mu \Gamma_A(\mu)/\Gamma_{\mathrm{sp}}(\mu) \le 1$). As shown in Section 6 of our `manuscript.md`, this local hyperplane lower bound does **not** rule out a consistent family attaining $\frac{1}{2}\min_i \mu_i^2$ everywhere, because $\inf_\mu (\frac{1}{2}\min_i \mu_i^2)/\Gamma_{\mathrm{sp}}(\mu) = \inf_\mu ((\min_i \mu_i^2)\sum_j \mu_j^{-2}) = 1$ as one arm approaches zero.
  - Degenne's negative results in COLT 2023 cover two-armed Bernoulli best-arm identification and sufficiently large-$K$ Gaussian best-arm identification, **not** fixed-budget Gaussian thresholding bandits.
  - Review of Degenne's subsequent 2024–2026 publications on arXiv and HAL (including Poiani–Degenne–Kaufmann–Metelli–Restelli NeurIPS 2024, Poiani–Jourdan–Kaufmann–Degenne AISTATS 2025, Tuynman–Degenne ICML 2025, Degenne `arXiv:2510.04070`, Degenne–Ledvinka–Marion–Pfaffelhuber `arXiv:2511.20118`, and Yagouti–Degenne–Kaufmann June 2026) confirms no follow-up resolving the thresholding open problem.

### Other Cited Evidence Papers in `question.json`

1. **Reda Ouhamma, Rémy Degenne, Pierre Gaillard, and Vianney Perchet (2021).** *Online Sign Identification: Minimization of the Number of Errors in Thresholding Bandits.* NeurIPS 2021; arXiv:2110.09133 (`https://arxiv.org/abs/2110.09133`).
   - **Closest results:** Analyzes Frank-Wolfe-inspired fixed-budget thresholding algorithms with improved APT-type constants for aggregate sign errors and presents a toy problem illustrating that adaptive algorithms can empirically outperform the static oracle.
   - **Exact mismatch:** Does not determine the exact pointwise supremum $\sup_{A \text{ consistent}} \Gamma_A(\mu) = \frac{1}{2}\min_i \mu_i^2$, does not establish a uniform hypercube minimax ceiling $\frac{2K}{(K+1)^2}$, and does not prove nonexistence of a universally optimal consistent learner.

2. **Chao Qin and Wei You (2025).** *Dual-Directed Algorithm Design for Efficient Pure Exploration.* Operations Research; arXiv:2310.19319v3 (`https://arxiv.org/abs/2310.19319`).
   - **Closest results:** Section 3.6.2 (Theorem 6), Section 2.5.2, and Remark 4 show strong convergence of dual-directed sampling allocations to optimal static proportions for thresholding bandits and establish fixed-confidence asymptotic optimality.
   - **Exact mismatch:** Convergence of empirical sampling proportions does not identify the unconditional fixed-budget large-deviation error exponent, nor does it settle universal optimality over consistent fixed-budget learners.

3. **Motti Goldberger (2026).** *Fundamental Limitations of Fixed-Budget Best-Arm Identification.* arXiv:2607.11635v1 (July 2026) (`https://arxiv.org/abs/2607.11635`).
   - **Closest results:** Resolves Chao Qin's COLT 2022 open problem for **fixed-budget best-arm identification** with $K \ge 3$ arms in one-parameter natural exponential families, proving that every algorithm falls short of the **static oracle** rate on some instance by a multiplicative factor $(1 + \frac{\log K}{8})^{-1}$.
   - **Exact mismatch:** Addresses best-arm identification for $K \ge 3$ rather than all-sign thresholding for $K \ge 2$ (a boundary explicitly flagged in `question.json`). Goldberger's other 2026 works (Goldberger & Rudi, ICML 2026 `arXiv:2607.08979` on pairwise top-$k$ identification; `arXiv:2610.26407` on Bayesian fixed-budget top-$k$ selection) also concern top-$k$ selection rather than fixed-budget thresholding nonexistence.

### Foundational and Recent Pure-Exploration / Thresholding Literature (2013–2026)

- **Locatelli, Gutzeit, and Carpentier (ICML 2016, PMLR 48:1690–1698; arXiv:1605.08671),** *An optimal algorithm for the Thresholding Bandit Problem:* Introduces APT and proves order-optimal upper and minimax lower bounds in terms of $H_1 = \sum_i \Delta_i^{-2}$ up to universal constants; does not identify exact error exponents or settle universal optimality across consistent learners.
- **Cheshire, Ménard, and Carpentier (COLT 2020, PMLR 125:1228–1275; ICML 2021, PMLR 139:1846–1854):** Studies thresholding bandits under monotonicity and concavity shape constraints (MTBP/CTBP); distinct structured setting and up-to-constant complexity bounds.
- **Kaufmann, Cappé, and Garivier (JMLR 2016, 17(1):1–42)** and **Carpentier and Locatelli (COLT 2016, PMLR 49:590–604):** Foundational fixed-confidence and fixed-budget BAI complexity bounds (including the $\log K$ gap in fixed-budget BAI); neither studies universal nonexistence in fixed-budget thresholding.
- **Chao Qin (COLT 2022, PMLR 178),** *Open Problem: Optimal Best Arm Identification with Fixed Budget;* **Komiyama, Tsuchiya, and Honda (NeurIPS 2022),** *Minimax Optimal Algorithms for Fixed-Budget Best Arm Identification;* **Wang, Tzeng, and Proutiere (NeurIPS 2023/2024),** *Best Arm Identification with Fixed Budget: A Large Deviation Perspective;* **Wang, Ariu, and Proutiere (ICML 2024; arXiv:2308.12000),** *On Universally Optimal Algorithms for A/B Testing;* **Balagopalan, Li, Zhao, Nguyen, Daitche, Nassif, and Jun (ICML 2026),** *Fixed Budget is No Harder Than Fixed Confidence in Best-Arm Identification up to Logarithmic Factors:* All address best-arm identification (not all-sign thresholding), and none establishes the exact thresholding pointwise supremum $\frac{1}{2}\min_i \mu_i^2$ or hypercube minimax ceiling $\frac{2K}{(K+1)^2}$.
- **Recent 2024–2026 thresholding preprints:** Wu, Tsai, and Lin (`arXiv:2403.06230`, *LinearAPT*, fixed-budget linear thresholding upper bounds); Barbara, Lazzaro, and Pike-Burke (`arXiv:2507.23073`, locally differentially private thresholding bandits); Jiang et al. (`arXiv:2503.10386`, multi-thresholding good-arm identification); Xu et al. (`arXiv:2502.05145`, restless contextual thresholding); Mukherjee and Moharir (`arXiv:2603.04007`, grouped constrained BAI). All study distinct variants and upper/minimax rates up to constants rather than exact error-exponent nonexistence for FRL-348.
- **Active hypothesis testing:** Naghshvar and Javidi (IEEE JSTSP 2013; `arXiv:1211.2291`, *Sequentiality and Adaptivity Gains in Active Hypothesis Testing*) study adaptivity vs. sequentiality gains over finite hypothesis sets with finite action spaces, rather than continuous-parameter consistent families on $(\mathbb{R}\setminus\{0\})^K$.
- **Public solution archive & formal-proof registries:** Checked `FrontierRL-public/solutions/` (no existing solution for FRL-348) and web-indexed proof registries (Hexagon, We-Solve, MathAudit); no prior proof, disproof, or Lean formalization of FRL-348 was located.

---

## 2. Search Log (2026-12-24)

All 34 targeted web queries below were executed on 2026-12-24:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"On the Existence of a Complexity in Fixed Budget Bandit Identification" Degenne 2303.09468` | Confirmed COLT 2023 (PMLR 195:1131–1154), arXiv:2303.09468; negative results for Bernoulli BAI, thresholding left open. |
| 2 | `"2303.09468" citing OR cited OR "thresholding" 2024 2025 2026` | Confirmed thresholding and positivity tasks in Degenne (2023); no citing disproof of thresholding found. |
| 3 | `"Fundamental Limitations of Fixed-Budget Best-Arm Identification" Goldberger 2607.11635` | Confirmed July 2026 preprint; BAI for $K \ge 3$ falling short of static oracle by $(1 + \frac{\log K}{8})^{-1}$. |
| 4 | `"Motti Goldberger" bandit OR thresholding OR "fixed-budget" 2025 2026` | Checked all 2025–2026 Goldberger papers (`2607.11635`, `2607.08979`, `2610.26407`); all BAI or top-$k$, none thresholding. |
| 5 | `"Dual-Directed Algorithm Design for Efficient Pure Exploration" Qin You 2310.19319 thresholding` | Confirmed Operations Research / `2310.19319`; fixed-confidence optimality and allocation convergence, not fixed-budget exponent nonexistence. |
| 6 | `"Online Sign Identification" Ouhamma Degenne Gaillard Perchet 2110.09133` | Confirmed NeurIPS 2021 / `2110.09133`; Frank-Wolfe thresholding algorithms and empirical adaptivity toy problem. |
| 7 | `"fixed-budget" "thresholding bandit" "lower bound" OR "impossibility" OR "nonexistence" 2023 2024 2025 2026` | Returned Degenne (2023), structured TBP, and LinearAPT; no thresholding nonexistence proof found. |
| 8 | `"thresholding bandit" "fixed budget" "error exponent" OR "complexity" "consistent"` | Returned APT (2016), Ouhamma et al. (2021), Degenne (2023), LinearAPT (2024); no exact exponent supremum or disproof. |
| 9 | `"Rémy Degenne" "fixed budget" OR "thresholding" 2024 2025 2026` | Checked Ouhamma et al. (2021), Degenne (2023), Tuynman & Degenne (ICML 2025); no resolution of thresholding open problem. |
| 10 | `"degenne23a" OR "On the Existence of a Complexity in Fixed Budget" cited OR citing 2024 2025 2026` | Identified Goldberger (`2607.11635`) and Balagopalan et al. (ICML 2026); both BAI, not thresholding. |
| 11 | `"Po-An Wang" OR "Alexandre Proutiere" "fixed-budget" OR "fixed budget" "complexity" OR "thresholding" 2024 2025 2026` | Confirmed NeurIPS LDP BAI paper and ICML A/B testing universal optimality paper (`2308.12000`); BAI only. |
| 12 | `"Junpei Komiyama" OR "Junya Honda" OR "Taira Tsuchiya" "fixed-budget" OR "fixed budget" "thresholding" OR "complexity" 2023 2024 2025 2026` | Confirmed NeurIPS 2022 minimax BAI paper; no thresholding impossibility. |
| 13 | `"Locatelli" "Gutzeit" "Carpentier" "An optimal algorithm for the Thresholding Bandit Problem" 2016` | Confirmed ICML 2016 PMLR 48:1690–1698 (`1605.08671`); order-optimal up-to-constant APT bounds. |
| 14 | `"Cheshire" "Ménard" "Carpentier" "Thresholding Bandit" 2020 2021` | Confirmed COLT 2020 and ICML 2021 structured (monotone/concave) thresholding bandit papers. |
| 15 | `"Kaufmann" "Cappé" "Garivier" "On the Complexity of Best-Arm Identification" JMLR 2016 fixed budget` | Confirmed JMLR 2016 BAI complexity bounds and change-of-measure tools; no thresholding disproof. |
| 16 | `"2K/(K+1)^2" OR "2K / (K+1)^2" OR "4/9" "thresholding" OR "fixed budget" bandit` | No paper containing the hypercube minimax ceiling $\frac{2K}{(K+1)^2}$ for fixed-budget thresholding located. |
| 17 | `"Online Sign Identification" Ouhamma "toy problem" OR "adaptive" "oracle" "exponent" OR "better than"` | Confirmed Ouhamma et al. (2021) toy problem illustrates adaptive > static oracle empirically/qualitatively without proving universal nonexistence. |
| 18 | `"On the Existence of a Complexity in Fixed Budget Bandit Identification" "thresholding" "Section 6" OR "Theorem 7" OR "positivity"` | Verified Theorem 7 (local hyperplane boundary) and Section 6 (Conclusion) in Degenne (2023). |
| 19 | `"2607.11635" "thresholding" OR "Degenne" OR "sign identification" OR "conclusion"` | Confirmed Goldberger (`2607.11635`) does not resolve thresholding bandits. |
| 20 | `"Atsidakou" OR "Kato" OR "Barrier" OR "Jourdan" "fixed-budget" OR "fixed budget" "thresholding" OR "sign" 2023 2024 2025 2026` | Checked Bayesian/nonparametric/top-two fixed-budget BAI works; no thresholding impossibility. |
| 21 | `"Chao Qin" OR "Daniel Russo" OR "Sandeep Juneja" OR "Peter Glynn" "fixed budget" "thresholding" OR "static oracle" 2023 2024 2025 2026` | Checked Qin & You (2025), Qin & Russo (2024), Juneja & Glynn LDP framework; no thresholding disproof. |
| 22 | `site:arxiv.org "fixed-budget" "thresholding" "bandit" 2024 OR 2025 OR 2026` | Returned `2403.06230` (LinearAPT), `2507.23073` (LDP thresholding), `2603.04007` (grouped constrained BAI); distinct problems. |
| 23 | `site:arxiv.org "On the Existence of a Complexity in Fixed Budget" OR "does not admit a complexity" 2024 OR 2025 OR 2026` | Returned only Degenne (`2303.09468`); no newer arXiv paper resolving thresholding complexity existence. |
| 24 | `site:openreview.net "fixed-budget" ("thresholding" OR "existence of a complexity") 2024 OR 2025 OR 2026` | Confirmed OpenReview records for LinearAPT, LDP thresholding, and change-point identification; no disproof of FRL-348. |
| 25 | `"fixed-budget" "bandit" "adaptive" "beats" OR "outperforms" "static oracle" "thresholding" OR "sign"` | Returned Ouhamma et al. (2021) only. |
| 26 | `"FRL-348" OR "Thresholding348" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "thresholding" "fixed-budget"` | No prior public solution or formal-proof registry entry located. |
| 27 | `"Carpentier" "Locatelli" "Tight (Lower) Bounds for the Fixed Budget Best Arm Identification" COLT 2016` | Confirmed COLT 2016 PMLR 49:590–604 $\log K$ fixed-budget BAI lower bound. |
| 28 | `"Balagopalan" "fixed-budget" OR "fixed budget" bandit ICML 2026` | Confirmed ICML 2026 *FC2FB* reduction for structured BAI up to log factors; does not resolve exact thresholding exponents. |
| 29 | `"Degenne" "thresholding" "Section 6" OR "Conclusion" "open" "2303.09468"` | Confirmed Degenne (2023) Section 6 leaves existence of a complexity in thresholding bandits open. |
| 30 | `"Ouhamma" "Degenne" "Gaillard" "Perchet" "Section 5" OR "Section 6" OR "toy" OR "beats" "non-adaptive" "2110.09133"` | Confirmed `2110.09133` scope (Frank-Wolfe constant-factor guarantees and toy explanation). |
| 31 | `"adaptive" "fixed-budget" "thresholding" OR "sign identification" "min_i" OR "minimum" "mu_i^2" OR "supremum"` | No prior derivation of $\sup_{A \text{ consistent}} \Gamma_A(\mu) = \frac{1}{2}\min_i \mu_i^2$ located. |
| 32 | `"Naghshvar" "Javidi" OR "Castro" "Nowak" "adaptive" "sign" OR "thresholding" "fixed" "error exponent"` | Confirmed Naghshvar & Javidi (IEEE JSTSP 2013) and Castro/Nowak distilled sensing use different finite-hypothesis / sparse-recovery models. |
| 33 | `"Emilie Kaufmann" OR "Aurélien Garivier" "fixed-budget" OR "fixed budget" "thresholding" OR "complexity" 2023 2024 2025 2026` | Confirmed Kaufmann & Garivier lineage (JMLR 2016, COLT 2016, Qin 2022, Degenne 2023); no thresholding disproof. |
| 34 | `"Poiani" OR "Jourdan" OR "Ariu" OR "Kato" "fixed-budget" "existence of a complexity" OR "thresholding" 2024 2025 2026` | Confirmed unimodal BAI (AISTATS 2025) and two-arm small-gap BAI (2022); no thresholding disproof. |

*(Additional targeted verification queries on `2607.11635` citations, `site:arxiv.org` 2025–2026 thresholding/sign preprints, `Naghshvar & Javidi 2013`, `Wang–Ariu–Proutiere 2024`, `Rémy Degenne` 2024–2026 HAL publications, `Chao Qin` COLT 2022, and `Degenne 2023` Theorems 1 and 7 were also executed on 2026-12-24 and incorporated into Section 1 above.)*

---

## 3. Limitations

Web indexing cannot rule out private manuscripts, blind-review submissions not posted publicly, unpublished seminar notes, or non-public correspondence. Inspection of full appendices of `arXiv:2607.11635v1`, `arXiv:2310.19319v3`, and `arXiv:2110.09133v1` relied on indexed bibliographic summaries, abstracts, and `question.json` evidence records. Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, with independent human literature review and priority confirmation remaining pending.
