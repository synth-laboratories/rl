# Literature and Novelty Audit · FRL-569

**Audit Date:** 2026-12-24  
**Question:** FRL-569 — *Can we find the nearest change to a Pareto set efficiently?*  
**Target Claim:** Given $K \ge 2$ arms with mean matrix $\mu \in \mathbb{R}^{K \times d}$ ($d \ge 1$) and positive weights $w \in \mathbb{R}_{>0}^K$ ($\sum_{i=1}^K w_i = 1$), let $P(x)$ denote the Pareto set (equal maximal rows all retaining their indices) and $A(\mu) := \{\lambda \in \mathbb{R}^{K \times d} : P(\lambda) \neq P(\mu)\}$. Can a single algorithm compute
$$V_w(\mu) = \inf_{\lambda \in A(\mu)} \frac{1}{2} \sum_{i=1}^K w_i \|\mu_i - \lambda_i\|_2^2$$
exactly and return a matrix $\lambda^* \in \overline{A(\mu)}$ attaining it, in at most $f(d) K^c$ real arithmetic operations and comparisons for a finite computable function $f$ and universal constant $c$?  
**Novelty Verdict:** **NO MATCHING PRIOR RESOLUTION LOCATED AS OF 2026-12-24** *(provisional; independent human peer review and priority confirmation pending).*

---

## 1. Status of Cited Sources in `question.json`

1. **Crépon, Garivier, and Koolen (`creponpareto`)** — *Sequential learning of the Pareto front for multi-objective bandits*, **AISTATS 2024** (PMLR 238, pp. 3583–3591, April 2024; deposited on arXiv as `arXiv:2501.17513`, January 2025).
   - **What it proves:** Instantiates asymptotically sample-optimal Track-and-Stop for fixed-confidence Pareto front identification in multi-objective Gaussian bandits. Theorem 1 (p. 4, Appendix D pp. 15–18) gives an exact algorithm for the inner minimization running in $O\big((K(p + d) + d^3 p)\binom{p + d - 1}{d - 1}\big)$ operations with $p = |P(\mu)|$ maximal arms (plus a faster $d = 2$ routine), whose polynomial degree in $K$ grows linearly with $d$ when $p = \Theta(K)$.
   - **Open problem & tie gap:** Section 5 (p. 9, printed p. 3591) explicitly poses whether the polynomial degree in $K$ can be made independent of the number of objectives $d$ (FRL-569). Additionally, the final cycle-reversing argument in Appendix C (pp. 14–15) assumes reversing a nonnegative cycle yields a strictly negative cycle, leaving zero-weight cycles under coordinate ties unresolved (`FRL-569-E2`). Web verification of `arXiv:2501.17513` and subsequent publications of Crépon, Garivier, and Koolen through December 2026 confirms that neither the Section 5 complexity question nor the Appendix C tie gap has been resolved by the authors.

2. **Koné, Jourdan, and Kaufmann (`psipslinear`)** — *Pareto Set Identification With Posterior Sampling*, **AISTATS 2025** (PMLR 258, pp. 1000–1008, May 2025).
   - **What it proves:** Proposes PSIPS for transductive linear multi-objective bandits with potentially correlated objectives, using posterior draws to approximate best responses and stopping statistics without running an exact inner oracle.
   - **Why it does not resolve FRL-569 (`FRL-569-E3`):** Posterior sampling draws an approximate answer-changing model rather than computing the exact infimum $V_w(\mu)$ and closure minimizer for arbitrary supplied weights $w$.

3. **Koné, Kaufmann, and Richert (`koneconstrainedpareto`)** — *Constrained Pareto Set Identification with Bandit Feedback*, `arXiv:2506.08127v1` (June 2025), **ICML 2025** (see also Koné, Kaufmann, Richert, *Bandit Pareto Set Identification in a Multi-Output Linear Model*, AISTATS 2025 / `arXiv:2507.04255`, and Cyrille Koné's PhD dissertation *Efficient Multi-Objective Pure Exploration: Pareto Set Identification and Applications to Clinical Trials*, Université de Lille, defended December 9, 2025).
   - **What it proves:** Extends fixed-confidence PSI to linearly constrained feasible sets (and multi-output linear models).
   - **Why it does not resolve FRL-569 (`FRL-569-E4`):** For adding an arm to the Pareto set (Appendix B.3, Lemma B.5 and equations (12)–(13), pp. 14–16), the exact enumeration algorithm still has a polynomial degree in $K$ depending on $d$, and neither the papers nor the thesis establishes $\mathrm{W[1]}$-hardness, $\mathrm{ETH}$ / $\mathrm{ETH}_{\mathbb{R}}$ lower bounds, or an $f(d) K^c$ algorithm.

4. **Das, Shukla, and Basu (`frappepreference`)** — *FraPPE: Fast and Efficient Preference-based Pure Exploration*, `arXiv:2508.16487v1` (August 2025), **NeurIPS 2025** (building on Shukla & Basu, *Preference-based Pure Exploration*, `arXiv:2412.02988`, PreTS).
   - **What it proves:** Accelerates preference-cone Track-and-Stop via Frank–Wolfe optimization and scalar projections onto neighboring policies (Sections 3.1–3.3, equations (3)–(5), Appendix B.3), achieving $O(K L \min\{K, L\})$ runtime for $L$-dimensional cone-ordered rewards.
   - **Why it does not resolve FRL-569 (`FRL-569-E5`):** Equation (5) optimizes scalar cone projections and neighboring-policy surrogates rather than computing the exact full weighted squared Euclidean distance $V_w(\mu)$ over changes to the entire Pareto set $A(\mu)$.

5. **Xue, Cheng, Wan, and Qiu (`xueorderpareto`)** — *When More Objectives Make Identification Easier: The Role of Preferences and Feedback*, `arXiv:2610.18577v1` (October 2026).
   - **What it proves:** Introduces Order-Aware Track-and-Stop (OATS) and analyzes asymptotic sample complexity across Pareto, linear, and lexicographic preference orders.
   - **Why it does not resolve FRL-569 (`FRL-569-E6`):** Its stopping statistic (Equation (13), Theorem 2, p. 9) retains an infimum over alternative models whose exact computational complexity is left separate.

---

## 2. Distinction from Adjacent Literature (2008–2026)

| Research Line | Representative Works | Why It Does Not Resolve FRL-569 |
| --- | --- | --- |
| **Multi-objective BAI & 2025–2026 Pareto bandits** | Auer, Chiang, Ortner, Drugan (AISTATS 2016); Chen, Karthik, Chee, Tan (`arXiv:2501.13607`, Jan 2025); Saerens et al. (`arXiv:2606.18785`, Jun 2026, TTPFTS); Gutowski et al. (`arXiv:2607.26273`, Jul 2026, Top-$k$ hypervolume); late-2026 arXiv (`2608.04333`, `2609.23092`, `2610.35551`, `2611.29808`) | Identify single best arm per objective (using surrogate proportions), perform anytime Bayesian Thompson sampling, study hypervolume slate regret, or analyze adversarial/cost-aware/balanced Pareto regret; none addresses exact computation or parameterized complexity of $V_w(\mu)$. |
| **Klee's Measure Problem & Hypervolume Indicator** | Chan (FOCS 2008 / JACM 2010); Bringmann & Friedrich (GECCO 2008 / Algorithmica 2010, `arXiv:0809.3652`); Bringmann (*Bringing Order to Special Cases of Klee's Measure Problem*, `arXiv:1203.0054`, Algorithmica 2013) | Proves `#P`-hardness, $\mathrm{W[1]}$-hardness in $d$, and $n^{\Omega(d)}$ $\mathrm{ETH}$ lower bounds for computing the *volume* (measure / hypervolume) of a union of axis-aligned boxes or orthants. Volume integration is a counting problem distinct from the continuous weighted $L_2^2$ distance $V_w(\mu)$ to the nearest Pareto-set change. |
| **Combinatorial pure exploration & Track-and-Stop hardness** | Garivier & Kaufmann (COLT 2016); Degenne, Koolen, Ménard (NeurIPS 2019); combinatorial / MDP Track-and-Stop papers (2019–2026) | Studies computational intractability in combinatorial super-arm structures (e.g., matchings, matroids, graphical models) or bypasses exact inner solvers via saddle-point/mirror-descent games; does not analyze unstructured multi-objective Pareto set identification parameterized by $d$. |
| **Database skyline / geometric orthant covering** | Skyline perturbation and geometric set cover for orthants in $\mathbb{R}^d$ | Studies discrete point-deletion / set-cover problems or database indexing rather than continuous weighted squared Euclidean perturbations of arm-mean matrices $\mu \in \mathbb{R}^{K \times d}$ under exact real arithmetic. |
| **Blum–Shub–Smale (BSS) digital nondeterminism** | Blum, Cucker, Shub, Smale (*Complexity and Real Computation*, 1998); Cucker & Matamala (1996); Meer; Bürgisser & Cucker | Develops the general structural theory of $\mathrm{P}_{\mathbb{R}}^0, \mathrm{DNP}_{\mathbb{R}}^0, \mathrm{D}\Sigma_2^{\mathbb{R}, 0}$ and real-constant counterparts $\mathrm{P}_{\mathbb{R}}, \mathrm{DNP}_{\mathbb{R}}, \mathrm{D}\Sigma_2^{\mathbb{R}}$; no prior work applies a $\mathrm{D}\Sigma_2^{\mathbb{R}, 0}$ oracle reduction as a barrier for Pareto-set Track-and-Stop. |

Additionally, inspecting `FrontierRL-public/solutions/` confirmed zero existing solution for `FRL-569` (zero Codex overlap).

---

## 3. Exact Search Log (46 Queries Executed on 2026-12-24)

All 46 targeted queries were executed on `2026-12-24` using `search_web` across arXiv, OpenReview, PMLR, AISTATS, ICML, NeurIPS, COLT, ALT, ICLR, HAL, Semantic Scholar, institutional repositories, and author homepages. All 46 queries returned grounded summaries.

| # | Exact Query | Key Finding |
| --- | --- | --- |
| 1 | `"Sequential learning of the Pareto front for multi-objective bandits" Crepon Garivier Koolen` | Confirmed AISTATS 2024 (PMLR 238) and arXiv deposit `arXiv:2501.17513`; runtime depends on $p$ and $d$ with exponent growing in $d$. |
| 2 | `"Pareto set identification" "computational complexity" OR "NP-hard" OR "W[1]" OR "polynomial"` | Returned multi-objective combinatorial optimization (treewidth / output-polynomial DP); zero results on bandit $V_w(\mu)$ parameterized by $d$. |
| 3 | `Kone Kaufmann Richert "Constrained Pareto Set Identification" 2025 2026` | Confirmed ICML 2025 (`arXiv:2506.08127`); degree in $K$ still grows with $d$; no $f(d)K^c$ algorithm or hardness proof. |
| 4 | `Das Shukla Basu "FraPPE" "Preference-based Pure Exploration" 2025 2026` | Confirmed NeurIPS 2025 (`arXiv:2508.16487`) building on Shukla & Basu (`arXiv:2412.02988`); $O(KL\min\{K,L\})$ applies to Frank–Wolfe / preference-cone scalar projections, not exact $V_w(\mu)$. |
| 5 | `Xue Cheng Wan Qiu "When More Objectives Make Identification Easier" 2026` | Confirmed `arXiv:2610.18577` (Oct 2026, OATS); analyzes sample complexity across preference orders, leaving inner infimum cost separate. |
| 6 | `Kone Jourdan Kaufmann "Pareto Set Identification With Posterior Sampling" 2025 2026` | Confirmed AISTATS 2025 (PMLR 258:1000–1008, PSIPS); sampling approximation, not exact $V_w(\mu)$. |
| 7 | `"2501.17513" Crepon Garivier Koolen` | Confirmed `arXiv:2501.17513` (Jan 2025) is the arXiv deposit of the AISTATS 2024 paper; no resolution of Section 5. |
| 8 | `"Sequential learning of the Pareto front for multi-objective bandits" "open" OR "degree" OR "polynomial" OR "exponential"` | Confirmed Crépon–Garivier–Koolen's polynomial complexity with degree growing in $d$; no sequel reducing degree to a constant $c$. |
| 9 | `"alternative" "Pareto" "bandits" "NP-hard" OR "W[1]" OR "hardness" OR "intractable"` | Returned combinatorial/slate hypervolume NP-hardness and Pareto regret; zero parameterized hardness proofs for $V_w(\mu)$. |
| 10 | `"best response" "Pareto set" "bandit" "computational" OR "complexity" OR "exact"` | Returned Crépon et al. (2024) and constrained PSI follow-ups; no constant-degree exact algorithm or hardness reduction. |
| 11 | `"union of orthants" "closest point" OR "nearest point" OR "projection" OR "Euclidean" "NP-hard" OR "W[1]"` | General discussion of non-convex orthant projections; no matching W[1]-hardness / ETH theorem for $V_w(\mu)$. |
| 12 | `"complement of a union of" "orthants" OR "boxes" "projection" OR "minimum norm" OR "nearest"` | Pointed to Klee's measure problem and largest empty boxes (Chan); no weighted $L_2^2$ Pareto-change distance reduction. |
| 13 | `"min_c" OR "minimum over coordinates" "squared" "orthant" "Pareto" "NP-hard" OR "W[1]"` | No matching theorem or paper located. |
| 14 | `"zero-weight cycle" OR "zero weight cycle" "Pareto" "Crepon" OR "Garivier" OR "Koolen"` | Zero prior literature identifying or fixing the Appendix C zero-weight-cycle tie gap in Crépon–Garivier–Koolen. |
| 15 | `"Elise Crepon" OR "Élise Crépon" Pareto bandit 2024 2025 2026` | Returned only AISTATS 2024 / `arXiv:2501.17513`; no sequel resolving Section 5. |
| 16 | `"Wouter Koolen" OR "Wouter M. Koolen" Pareto bandit 2024 2025 2026` | Returned only AISTATS 2024 (`crepon24a`, PMLR 238:3583–3591); no follow-up resolving FRL-569. |
| 17 | `"Aurelien Garivier" OR "Aurélien Garivier" Pareto bandit 2024 2025 2026` | Returned only AISTATS 2024 / `arXiv:2501.17513`; no follow-up resolving FRL-569. |
| 18 | `"Cyrille Kone" OR "Cyrille Koné" Pareto 2025 2026 thesis OR arxiv OR ICML OR NeurIPS OR COLT` | Located Dec 9, 2025 PhD thesis (Université de Lille), ICML 2025 (`2506.08127`), AISTATS 2025 (`2507.04255`, PSIPS), NeurIPS 2023. |
| 19 | `"Pareto front" "Track-and-Stop" OR "Track and Stop" 2025 2026 arxiv OR openreview` | Surfaced `arXiv:2501.17513`, `arXiv:2412.02988` (PreTS), `arXiv:2610.18577` (OATS), and `arXiv:2501.13607` (Chen–Chee–Tan). |
| 20 | `"Pareto set identification" "best response" OR "closest alternative" OR "alternative set" 2025 2026` | Surfaced constrained PSI (ICML 2025) and PSIPS (AISTATS 2025); no resolution of FRL-569. |
| 21 | `"nearest" "Pareto" "Euclidean" "W[1]-hard" OR "ETH" OR "k-Clique" OR "Multicolored Clique"` | Generic parameterized complexity and evolutionary GD/IGD metrics; zero matching reductions. |
| 22 | `"skyline" OR "dominance" "perturbation" "minimum" "NP-hard" OR "W[1]" OR "parameterized"` | Database skyline / perturbation-resilience literature; distinct discrete problems. |
| 23 | `"2501.13607" "Optimal Multi-Objective Best Arm Identification" computational OR complexity OR Pareto OR alternative` | Confirmed Chen–Karthik–Chee–Tan (Jan 2025) identifies the single best arm *per objective* and uses surrogate proportions to bypass exact max-min optimization. |
| 24 | `"2507.04255" "Bandit Pareto Set Identification in a Multi-Output Linear Model" computational OR complexity OR polynomial` | Confirmed linear optimal-design PSI (Koné–Kaufmann–Richert, AISTATS 2025); distinct structured setting, does not compute exact unstructured $V_w(\mu)$. |
| 25 | `"Efficient Multi-Objective Pure Exploration" Kone thesis Crepon OR complexity OR NP-hard OR polynomial` | Confirmed Koné's Dec 2025 thesis covers his published PSI papers; no resolution of Crépon et al. Section 5. |
| 26 | `"2412.02988" Shukla Basu "Preference-based Pure Exploration" computational OR complexity OR Crepon` | Confirmed PreTS (`arXiv:2412.02988`) and FraPPE (`arXiv:2508.16487`) address preference-cone surrogates rather than exact full-Pareto-set $V_w(\mu)$. |
| 27 | `"Sequential learning of the Pareto front" "cited by" OR "Crepon" 2025 2026 arxiv OR openreview OR proceedings` | Confirmed AISTATS 2024 / `arXiv:2501.17513` citations; no paper claiming to settle Section 5's degree-in-$K$ question. |
| 28 | `"Chan" OR "Bringmann" "Klee" "W[1]-hard" OR "ETH" "orthant" OR "box" dimension d` | Confirmed Chan (2008/2010) and Bringmann (`arXiv:1203.0054`) prove $\mathrm{W[1]}$-hardness / $n^{\Omega(d)}$ ETH lower bounds for *volume* (Klee's measure / hypervolume), distinct from $V_w(\mu)$. |
| 29 | `"pareto" "alternative" "GLRT" OR "Chernoff" "bandit" "O(K" OR "polynomial" OR "exponential" 2024 2025 2026` | Returned EGE, constrained PSI, and combinatorial bandits; no exact $f(d) K^c$ solver or hardness theorem for $V_w(\mu)$. |
| 30 | `"minimum norm" OR "closest point" "Pareto" "dominate" OR "dominated" "W[1]-hard" OR "NP-hard" dimension d` | Returned MGDA convex-hull minimum norm and Pareto pruning; zero matching reductions for $V_w(\mu)$. |
| 31 | `"Track-and-Stop" OR "Track and Stop" "NP-hard" OR "W[1]-hard" OR "computational complexity" bandit pure exploration` | Confirmed general awareness of Track-and-Stop computational bottlenecks in combinatorial pure exploration; no parameterized hardness proof for Pareto set identification. |
| 32 | `"Pareto set identification" OR "Pareto front" bandit 2026 arxiv OR ICML OR COLT OR NeurIPS OR AISTATS OR ALT` | Surfaced `arXiv:2606.18785` (Saerens et al., Jun 2026), `arXiv:2607.26273` (Gutowski et al., Jul 2026), `arXiv:2506.08127`, `arXiv:2507.04255`; none resolves FRL-569. |
| 33 | `"FraPPE" "Das" "Shukla" "Basu" "equation (5)" OR "scalar" OR "cone" OR "Crepon"` | Confirmed FraPPE uses preference-cone / polar-cone structure and scalarizations, matching `FRL-569-E5`. |
| 34 | `"Bringmann" "Friedrich" "hypervolume" "NP-hard" OR "W[1]-hard" OR "#P-hard" Pareto` | Confirmed `#P`-hardness, $\mathrm{NP}$-hardness of least contributor, and $\mathrm{W[1]}$-hardness of hypervolume indicator (distinct from $V_w(\mu)$). |
| 35 | `"DNP" "Blum-Shub-Smale" OR "BSS" "digital nondeterminism" "polynomial hierarchy" Cucker OR Meer OR Burgisser` | Confirmed standard BSS terminology ($\mathrm{DNP}_{\mathbb{R}}, \mathrm{D}\Sigma_2^{\mathbb{R}}$) from Blum–Cucker–Shub–Smale (1998), Cucker–Matamala (1996), Meer; no prior application to bandits. |
| 36 | `"ETH" "real RAM" OR "Blum-Shub-Smale" "W[1]-hard" OR "k-Clique" computational geometry` | Confirmed standard fine-grained / geometric complexity background; no prior reduction to Pareto-set Track-and-Stop. |
| 37 | `"Remy Degenne" OR "Rémy Degenne" OR "Emilie Kaufmann" "Pareto" 2024 2025 2026` | Returned multi-fidelity BAI (NeurIPS 2024), unimodal BAI (AISTATS 2025), and Koné–Kaufmann PSI works; none resolves FRL-569. |
| 38 | `"closest" OR "nearest" "alternative" "bandit" "NP-hard" OR "W[1]-hard" OR "computational" pure exploration` | Returned general combinatorial / MDP pure exploration; no matching proof for multi-objective Pareto set identification. |
| 39 | `"minimum" "Euclidean" "not dominated" OR "nondominated" OR "undominated" "NP-hard" OR "W[1]-hard"` | Returned multi-objective combinatorial optimization and geometric dominating sets; distinct from $V_w(\mu)$. |
| 40 | `"Auer" "Chiang" "Ortner" "Drugan" "Pareto" bandit "computational complexity" OR "alternative"` | Confirmed AISTATS 2016 foundational paper on UCB-style Pareto front identification; does not study exact Track-and-Stop inner minimization $V_w(\mu)$. |
| 41 | `"degree of the polynomial" OR "polynomial of degree" "Pareto" "Crepon" OR "Garivier" OR "Koolen"` | Confirmed only Crépon–Garivier–Koolen (AISTATS 2024) itself; no follow-up resolving the degree-in-$K$ question. |
| 42 | `"2606.18785" OR "2607.26273" "Pareto" bandit computational complexity OR alternative` | Confirmed Saerens et al. (TTPFTS, Jun 2026) and Gutowski et al. (THV-UCB slate hypervolume regret, Jul 2026) do not compute exact $V_w(\mu)$. |
| 43 | `"Pareto" "bandit" ("2608." OR "2609." OR "2610." OR "2611." OR "2612.") arxiv` | Surfaced `2608.04333` (cost-aware LLM), `2609.23092` (adversarial Pareto regret), `2610.35551` (balanced top-two), `2611.29808` (Bayesian information-theoretic Pareto regret); none addresses FRL-569. |
| 44 | `"closest point" OR "nearest point" "complement" "orthants" OR "orthant" "NP-hard" OR "W[1]" OR "Euclidean"` | No prior theorem matching the staircase-on-a-circle W[1]-hardness / ETH reduction for $V_w(\mu)$. |
| 45 | `"minimum norm" OR "smallest ball" "avoiding" "orthants" OR "boxes" "NP-hard" OR "W[1]-hard" OR "ETH"` | Returned geometric set cover for orthants and lattice problems; distinct from $V_w(\mu)$. |
| 46 | `"Pareto front" "minimum" "perturbation" "Euclidean" OR "L2" "NP-hard" OR "complexity"` | Returned discrete multi-objective optimization and adversarial robustness; zero prior resolutions of FRL-569. |
