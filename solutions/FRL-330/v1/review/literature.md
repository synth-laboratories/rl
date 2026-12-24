# Literature and Novelty Audit · FRL-330

- **Audit date:** 2026-12-24
- **Question:** FRL-330 v1 (*"How does minimax regret depend on the number of structured arms?"*, Edition 2026.14)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human peer review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`itocardinality`)
- **Shinji Ito (2024).** *On the Minimax Regret for Contextual Linear Bandits and Multi-Armed Bandits with Expert Advice.* *Advances in Neural Information Processing Systems (NeurIPS 2024)*, Vol. 37, pp. 1–20 (DOI `10.52202/079017-1974`; OpenReview poster).
- **Author publication checks (2024–2026):** Checked Shinji Ito (The University of Tokyo / RIKEN AIP) across arXiv, DBLP, OpenReview, Google Scholar, COLT 2025/2026, NeurIPS 2025, EWRL 2026, TMLR 2026, and late-2026 ICLR 2027 submissions:
  - *Zachary Chase, Shinji Ito, and Idan Mehalel (COLT 2026 / Oct 2025 arXiv):* *A Tight Lower Bound for Non-stochastic Multi-armed Bandits with Expert Advice* (PMLR 336:1075–1087). Settles the classic non-stochastic **multi-armed bandits with expert advice** (MwE) rate $\Theta(\sqrt{T K \log(N/K)})$ when advice is observed before arm selection, but does **not** treat non-contextual finite-arm linear bandits (`FRL-330`).
  - *Other 2025–2026 bandit papers by Shinji Ito:* COLT 2025 (zero-sum games, BoBW stability-penalty matching, corrupted dynamics), NeurIPS 2025 (differentially private bandits), `arXiv:2504.08200` (influential bandits), `arXiv:2508.13679` (heavy-tailed linear bandits), EWRL 2026 (unconstrained linear bandits), May 2026 arXiv (learning to sparsify stochastic linear bandits), TMLR June 2026 (replicable MAB), OpenReview 2026 (cascading bandits, Tsallis-INF corruption). None resolves the fixed-action-set linear bandit $\Omega(\sqrt{d T \max\{1, \log(K/d)\}})$ lower bound across $d \le K \le 2^d$.
- **Closest theorems in Ito (NeurIPS 2024) and exact gap resolved by FRL-330:**
  - *Corollary 1, first bound (p. 7):* For a singleton context ($S = 1$), Ito's Tsallis-FTRL algorithm achieves $O(\sqrt{d T \log_+(K/d)} + \lambda_0 T^{(1-\beta)/2})$ where $\log_+(x) = \max(1, \log x)$, $\beta = \Theta(1/\log_+(K/d))$, and $\lambda_0 \le d$.
  - *Theorem 4 and Corollary 2 (p. 10):* Proves a matching contextual lower bound $\Omega(\sqrt{d T \log_+(K S / d)})$ in the parameter range $K \le 2^d \le K S$ using $S$ independently presented contexts (with $d = d_0 S$, $K = 2^{d_0}$). At $S = 1$, the condition $K \le 2^d \le K S$ collapses to $K = 2^d$ alone.
  - *Section 1, discussion following Table 1 (p. 2):* Explicitly leaves open whether the non-contextual finite-arm lower bound $\Omega(\sqrt{d T \max\{1, \log(K/d)\}})$ holds across $d \le K \le 2^d$.

### Classical Finite-Arm and Online Linear Bandit Literature

1. **Varsha Dani, Thomas P. Hayes, and Sham M. Kakade (2007, 2008).** *The Price of Bandit Information for Online Optimization* (NeurIPS 2007, Theorem 4.3, p. 8) and *Stochastic Linear Optimization under Bandit Feedback* (COLT 2008).
   - **Closest results:** Establishes the $\Omega(d \sqrt{T})$ bounded-loss lower bound on the unit binary hypercube $\{0, 1\}^d$ (cardinality $K = 2^d$) for sufficiently large $T$.
   - **Exact mismatch:** Establishes only the exponential-cardinality endpoint $K = 2^d$, not the intermediate finite-cardinality regime $d < K < 2^d$ interpolating smoothly via $\sqrt{d T \max\{1, \log(K/d)\}}$.

2. **Sébastien Bubeck, Nicolò Cesa-Bianchi, and Sham M. Kakade (2012).** *Towards Minimax Policies for Online Linear Optimization with Bandit Feedback* (COLT 2012, Theorem 4, p. 6).
   - **Closest results:** Upper bound $O(\sqrt{d T \log K})$ via EXP2 with John's ellipsoid exploration for finite fixed action sets.
   - **Exact mismatch:** Upper bound only (with $\log K$ rather than $\log_+(K/d)$); provides no $\Omega(\sqrt{d T \max\{1, \log(K/d)\}})$ lower bound for $d \le K \le 2^d$.

3. **Paat Rusmevichientong and John N. Tsitsiklis (2010)** (*Linearly Parameterized Bandits*, MOR 2010), **Yasin Abbasi-Yadkori, Dávid Pál, and Csaba Szepesvári (2011)** (*Improved Algorithms for Linear Stochastic Bandits*, NeurIPS 2011), **Ohad Shamir (2015)** (*On the Complexity of Bandit Linear Optimization*, COLT 2014 / JMLR 2015), **Elad Hazan and Zohar Karnin (2016)** (*Volumetric Spanners*, JMLR 2016), **Tor Lattimore and Csaba Szepesvári (2017, 2020)** (*The End of Optimism?*, AISTATS 2017; *Bandit Algorithms*, Cambridge University Press 2020, Chapters 22, 24, 27), **Tor Lattimore and András György (2021)** (*Mirror Descent and the Information Ratio*, COLT 2021), **Julian Zimmert and Tor Lattimore (2022)** (*Return of the Bias*, COLT 2022), and **Tor Lattimore (2023)** (*A Lower Bound for Linear and Kernel Regression with Adaptive Covariates*, COLT 2023).
   - **Exact mismatch:** Study infinite/compact action sets ($\Omega(d\sqrt{T})$ on hypercube or $\ell_2$-sphere), upper bounds $O(\sqrt{d T \log K})$ or $\tilde{O}(d\sqrt{T})$, instance-dependent asymptotic $\log T$ bounds, or continuous-domain pitfalls. None establishes the cardinality-interpolating fixed-action-set minimax lower bound $\Omega(\sqrt{d T \max\{1, \log(K/d)\}})$ for arbitrary $d \le K \le 2^d$.

4. **Jean-Yves Audibert, Sébastien Bubeck, and Gábor Lugosi (2014)** (*Regret in Online Combinatorial Optimization*, MOR 2014) and **Alon Cohen, Tamir Hazan, and Tomer Koren (2017)** (*Tight Bounds for Bandit Combinatorial Optimization*, COLT 2017).
   - **Exact mismatch:** Study combinatorial subsets of $\{0, 1\}^d$ of weight $k$ (minimax rate $\tilde{\Theta}(k^{3/2}\sqrt{dT})$ under bandit feedback), not arbitrary $K$-element subsets of $\mathbb{R}^d$ under $|x \cdot \theta_t| \le 1$.

### Contextual / Time-Varying Linear Bandits and Bandits with Expert Advice

5. **Wei Chu, Lihong Li, Lev Reyzin, and Robert E. Schapire (2011)** (*Contextual Bandits with Linear Payoff Functions*, AISTATS 2011) and **Yingkai Li, Yining Wang, and Yuan Zhou (2019, 2024)** (*Nearly Minimax-Optimal Regret for Linearly Parameterized Bandits*, COLT 2019 / IEEE TIT 2024).
   - **Closest results:** Li, Wang, and Zhou establish $\Omega(\sqrt{d T (\log T)(\log K)})$ for finite action sets of size $K \le 2^{d/2}$.
   - **Exact mismatch:** Critically relies on **time-varying / contextual** action sets $\mathcal{A}_t$ changing across rounds, yielding an extra $\sqrt{\log T}$ factor that is impossible in the fixed-action-set setting of FRL-330 (where Corollary 1 of Ito 2024 achieves $O(\sqrt{d T \log_+(K/d)})$ with no $\sqrt{\log T}$ multiplier).

6. **Yevgeny Seldin and Gábor Lugosi (2016)** (*A Lower Bound for Multi-Armed Bandits with Expert Advice*, EWRL 2016), **Nicolò Cesa-Bianchi, Khaled Eldowa, Emmanuel Esposito, and Julia Olkhovskaya (2024, 2025)** (*Improved Regret Bounds for Bandits with Expert Advice*, `arXiv:2406.16802` / JAIR 2025), and **Zachary Chase, Shinji Ito, and Idan Mehalel (2026)** (*A Tight Lower Bound for Non-stochastic Multi-armed Bandits with Expert Advice*, COLT 2026).
   - **Exact mismatch:** Resolve the multi-armed bandit with expert advice (MwE) rate $\Theta(\sqrt{K T \log_+(N/K)})$ under restricted and standard feedback; MwE uses time-varying expert recommendations and does not imply a fixed-action-set linear bandit lower bound in $\mathbb{R}^d$.

### Recent 2025–2026 Linear Bandit Preprints and Submissions

7. **Raymond Zhang et al. (2025)** (*Linear Bandits on Ellipsoids: Minimax Optimal Algorithms*, `arXiv:2502.17175`, COLT 2025): Studies continuous ellipsoidal action sets, not finite $K$-arm sets.
8. **Jiafan He and Quanquan Gu (2025)** (*Variance-Dependent Regret Lower Bounds for Contextual Bandits*, `arXiv:2503.12020`, March 2025): Establishes variance-dependent $\Omega((d/\mathrm{polylog})\sqrt{\sum \sigma_k^2})$ lower bounds for contextual and fixed linear bandits, not the cardinality-interpolating $\sqrt{d T \log_+(K/d)}$ lower bound.
9. **Tianyuan Jin (2026)** (*Nearly Minimax-Optimal Regret for Linear Contextual Bandits with Arbitrary Adaptive Action Sets*, `arXiv:2609.15170`, September 2026): Studies **arbitrary adaptive time-varying** action menus ($\tilde{\Theta}(K^{1/4}\sqrt{dT})$ for $K \le d$ and $d^{3/4}\sqrt{T}$ for polynomial $K \ge d$), a fundamentally different regime from fixed $X$.
10. **GATE (OpenReview, late 2026)** (*Minimax-Optimal Regret with Near-Minimal Policy Updates in Linear Contextual Bandits*): Upper bound and policy-update lower bound for oblivious time-varying contextual action sets.
11. **Kun Wang (2026)** (*Arm Elimination is Optimal for Linear Bandits*, `arXiv:2612.23457`, December 2026): Proves a log-free upper bound $O(d\sqrt{T})$ for arbitrary compact fixed action sets via phased elimination with G-optimal exploration; does not establish a finite-$K$ $\Omega(\sqrt{d T \log_+(K/d)})$ lower bound.

### Public Solution Archive and Automated-Proof Registries

- Checked `FrontierRL-public/solutions/`: `FRL-330` is absent (zero overlap).
- Targeted web searches across arXiv, OpenReview, GitHub, and public automated-proof registries located no prior published resolution or Lean formalization of FRL-330.

---

## 2. Search Log (2026-12-24)

All 50 targeted web queries below were executed on 2026-12-24:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"On the Minimax Regret for Contextual Linear Bandits and Multi-Armed Bandits with Expert Advice" "Shinji Ito"` | Confirmed primary NeurIPS 2024 paper (The University of Tokyo / RIKEN AIP), MwE and CLB results. |
| 2 | `"Shinji Ito" "linear bandits" "log(K/d)" OR "log(K / d)" lower bound 2024 OR 2025 OR 2026` | Returned NeurIPS 2024 / OpenReview entry only; no follow-up resolving non-contextual $\log_+(K/d)$ lower bound. |
| 3 | `"On the Minimax Regret for Contextual Linear Bandits" cited OR citing OR citations 2025 OR 2026` | Identified DOI `10.52202/079017-1974` and citing 2025–2026 literature (Cesa-Bianchi et al. MwE; Jin 2026 adaptive contextual menus). |
| 4 | `site:arxiv.org "Shinji Ito" "linear bandits" 2024 OR 2025 OR 2026` | Listed Kato & Ito (`2312.16489`, `2403.03219`), Zhao–Ito–Li (`2508.13679`), Ichikawa–Ito (May 2026 sparse LB); none resolves FRL-330. |
| 5 | `site:openreview.net "On the Minimax Regret for Contextual Linear Bandits" OR "Shinji Ito" "linear bandits"` | Confirmed NeurIPS 2024 poster forum entry; no revised resolution of non-contextual $S=1$ lower bound. |
| 6 | `"linear bandit" OR "linear bandits" "minimax regret" "sqrt(dT log(K/d))" OR "sqrt(d T log(K/d))" OR "log(K/d)" lower bound` | Returned contextual bounds $\tilde{\Theta}(\sqrt{dT\min\{d,\log K\}})$ (Li–Wang–Zhou, Chu et al.); no fixed-arm $\sqrt{dT\log_+(K/d)}$ lower bound. |
| 7 | `"Nearly Minimax-Optimal Regret for Linearly Parameterized Bandits" "Li" "Wang" "Zhou" "lower bound" fixed OR contextual` | Verified Li, Wang, & Zhou (COLT 2019 / IEEE TIT 2024) proves $\Omega(\sqrt{dT(\log T)(\log n)})$ specifically for contextual time-varying action sets. |
| 8 | `"Nearly Minimax-Optimal Regret for Linear Contextual Bandits with Arbitrary Adaptive Action Sets" 2025 OR 2026` | Verified Tianyuan Jin (`arXiv:2609.15170`, Sep 2026) studies arbitrary adaptive changing menus ($\tilde{O}(K^{1/4}\sqrt{dT})$, $d^{3/4}\sqrt{T}$); distinct setting. |
| 9 | `"Bandit Algorithms" "Lattimore" "Szepesvari" "finite" "linear" "lower bound" "log" Chapter 24` | Verified Chapter 24 covers hypercube, unit ball, and sparse linear bandit lower bounds ($\Omega(d\sqrt{n})$). |
| 10 | `"Ito" "NeurIPS 2024" "Table 1" "linear bandits" "log(K/d)" OR "log_+" OR "open"` | Confirmed Table 1 upper bound $O(\sqrt{dT\log_+(K/d)})$ improving Bubeck et al. (2012) $O(\sqrt{dT\log K})$. |
| 11 | `"Bubeck" "Cesa-Bianchi" "Kakade" "Towards Minimax Policies for Online Linear Optimization" "lower bound" finite K` | Confirmed COLT 2012 establishes upper bound $O(\sqrt{dn\log N})$ via EXP2 + John's ellipsoid; no matching $K$-dependent lower bound. |
| 12 | `"finite-armed linear bandits" OR "finite-arm linear bandits" OR "linear bandits with finite arms" "lower bound" "log K" OR "log(K/d)"` | Confirmed literature covers $\Omega(d\sqrt{T})$ minimax and Lattimore–Szepesvári (2017) instance-dependent $\log T$ bounds, not $\Omega(\sqrt{dT\log_+(K/d)})$. |
| 13 | `"Bandit Algorithms" "Lattimore" "Theorem 24.1" OR "Theorem 24.2" OR "Theorem 24.3" OR "Exercise 24" "linear"` | Confirmed Theorems 24.1–24.3 cover hypercube ($\Omega(d\sqrt{n})$), unit sphere, and sparse parameters only. |
| 14 | `"Lattimore" "Szepesvari" "finite" "K" "sqrt(d n log K)" OR "sqrt(d T log K)" OR "log(K/d)" linear bandit lower bound` | Confirmed Chapters 22 & 24 and AISTATS 2017 contain no fixed-arm $\Omega(\sqrt{dT\log_+(K/d)})$ lower bound. |
| 15 | `"The Price of Bandit Information for Online Optimization" "Dani" "Hayes" "Kakade" "Theorem 4.3" OR "lower bound"` | Verified NeurIPS 2007 Theorem 4.3 gives $\Omega(d\sqrt{T})$ on the hypercube ($K = 2^d$ endpoint only). |
| 16 | `"Stochastic Linear Optimization under Bandit Feedback" "Dani" "Hayes" "Kakade" "lower bound" finite K` | Verified COLT 2008 focuses on ConfidenceBall upper bounds and $\Omega(\sqrt{dT})$ / $\Omega(d\sqrt{T})$ continuous/polytope bounds. |
| 17 | `"Return of the Bias" "Zimmert" "Lattimore" "linear bandits" "log K" OR "lower bound"` | Verified COLT 2022 proves high-probability FTRL-FB upper bounds $\tilde{O}(\sqrt{dT\log K})$; no lower bound for $d \le K \le 2^d$. |
| 18 | `"Welch bound" OR "equiangular" OR "low coherence" OR "polynomial code" "linear bandit" OR "linear bandits" "lower bound"` | Located no prior paper combining low-coherence quadratic polynomial codes with stopped-prefix reverse KL for finite-arm linear bandit lower bounds. |
| 19 | `"Shinji Ito" publications OR scholar OR dblp 2025 2026 "bandits"` | Reviewed full 2025–2026 DBLP/OpenReview/arXiv output of Shinji Ito (COLT 2025, NeurIPS 2025, EWRL 2026, TMLR 2026, ICLR 2027 sub); none resolves FRL-330. |
| 20 | `"log(K/d)" OR "log_+(K/d)" "linear bandits" OR "linear bandit" lower bound` | Returned Ito (NeurIPS 2024) and general contextual/covering literature; no prior fixed-arm $\Omega(\sqrt{dT\log_+(K/d)})$ proof. |
| 21 | `"Bandit Algorithms" "Lattimore" "Chapter 27" "Adversarial Linear Bandits" "lower bound" finite K` | Verified Chapter 27 covers Exp3-Linear $O(\sqrt{dT\log K})$ upper bound and standard $\Omega(\sqrt{dT})$ / $\Omega(d\sqrt{T})$ lower bounds. |
| 22 | `"On the Complexity of Bandit Linear Optimization" "Shamir" "lower bound" finite K` | Verified JMLR 2015 addresses continuous-domain pitfalls of finite loss sets, not finite-arm cardinality scaling. |
| 23 | `"Contextual Bandits with Linear Payoff Functions" "Chu" "Li" "Reyzin" "Schapire" "lower bound"` | Verified AISTATS 2011 proves $\Omega(\sqrt{dT})$ lower bound for contextual linear bandits; no $\log(K/d)$ factor. |
| 24 | `"Eldowa" "Cesa-Bianchi" "minimax regret" "linear bandits" OR "expert advice" 2024 OR 2025 OR 2026` | Verified Cesa-Bianchi, Eldowa, Esposito, & Olkhovskaya (`2406.16802` / JAIR 2025) and Eldowa et al. (JMLR 2024) treat MwE / mediator feedback only. |
| 25 | `"Bandit Algorithms" "Lattimore" "Chapter 22" "finitely many arms" "lower bound" OR "minimax"` | Verified Chapter 22 covers optimal-design upper bounds for finitely many arms, referring to Chapter 24 for lower bounds. |
| 26 | `"Improved Regret Bounds for Bandits with Expert Advice" "Cesa-Bianchi" "Eldowa" "linear" OR "Ito"` | Verified JAIR 2025 Vol. 83 treats MwE ($\Theta(\sqrt{KT\ln(N/K)})$) and cites Ito (NeurIPS 2024) as concurrent MwE work. |
| 27 | `"A Lower Bound for Multi-Armed Bandits with Expert Advice" "Seldin" "Lugosi" "linear" OR "log(N/K)"` | Verified EWRL 2016 posed the MwE $\log(N/K)$ open problem; distinct from fixed-arm linear bandits. |
| 28 | `"Linearly Parameterized Bandits" "Rusmevichientong" "Tsitsiklis" "lower bound" finite` | Verified MOR 2010 proves $\Theta(d\sqrt{T})$ on the continuous unit sphere; not finite $K$. |
| 29 | `"Regret in Online Combinatorial Optimization" "Audibert" "Bubeck" "Lugosi" "lower bound"` | Verified MOR 2014 studies combinatorial $\{0,1\}^d$ sets under semi-bandit and bandit feedback; distinct setting. |
| 30 | `"linear bandits" "fixed action set" "lower bound" "sqrt(dT" OR "log(K" OR "log K" 2024 OR 2025 OR 2026` | Identified Kun Wang (`arXiv:2612.23457`, Dec 2026) proving log-free $O(d\sqrt{T})$ upper bound for compact fixed action sets. |
| 31 | `"phased elimination" "G-optimal" "O(d" "without logarithmic" OR "log-free" "linear bandits" arxiv 2024 OR 2025 OR 2026` | Confirmed Kun Wang (`arXiv:2612.23457`, *Arm Elimination is Optimal for Linear Bandits*, Dec 2026) is an $O(d\sqrt{T})$ upper bound for compact sets. |
| 32 | `"Shinji Ito" "Chen" "lower bound" "contextual linear bandits" OR "expert advice" NeurIPS 2024` | Identified Chase, Ito, & Mehalel (COLT 2026) follow-up on MwE; no non-contextual linear bandit lower bound. |
| 33 | `"Tight Bounds for Bandit Combinatorial Optimization" "Cohen" "Hazan" "Koren" "lower bound"` | Verified COLT 2017 proves $\tilde{\Theta}(k^{3/2}\sqrt{dT})$ for $k$-sparse combinatorial subsets; distinct model. |
| 34 | `"FRL-330" OR "StructuredArms330" OR "How does minimax regret depend on the number of structured arms"` | Zero public prior solution or formalization hits; returned unrelated shape-constrained thresholding bandits. |
| 35 | `site:arxiv.org "linear bandits" "lower bound" "2^d" OR "log(K/d)" 2025 OR 2026` | Located Zhang et al. (`2502.17175`, ellipsoids), He & Gu (`2503.12020`, variance-dependent), and Liu et al. (`2608.14319`, quantum); none resolves FRL-330. |
| 36 | `"minimax regret" "linear bandits" "lower bound" "K arms" OR "K actions" COLT OR NeurIPS OR ICML OR ALT 2025 OR 2026` | Returned Jin (`2609.15170`), GATE (late 2026 contextual policy-update bound), and Ito (NeurIPS 2024); none resolves FRL-330. |
| 37 | `"Chase" "Ito" "Mehalel" bandits OR "linear" OR "expert advice" 2024 OR 2025 OR 2026` | Verified COLT 2026 (PMLR 336:1075–1087) settles non-stochastic MwE $\Theta(\sqrt{TK\log(N/K)})$ only. |
| 38 | `"2503.12020" OR "Variance-Dependent Regret Lower Bounds for Contextual Bandits" "linear" OR "fixed" OR "log(K/d)"` | Verified He & Gu (Mar 2025) proves variance-dependent $\Omega((d/\mathrm{polylog})\sqrt{\sum \sigma_k^2})$ lower bounds; does not treat $\log_+(K/d)$. |
| 39 | `"GATE" "minimax" "linear contextual bandits" "K actions" OR "policy updates" openreview OR arxiv 2025 OR 2026` | Verified OpenReview late-2026 paper studies contextual oblivious changing action sets and policy-update complexity; distinct model. |
| 40 | `"2502.17175" OR "Linear Bandits on Ellipsoids" "finite" OR "log(K/d)" OR "lower bound"` | Verified Zhang et al. (COLT 2025) treats continuous ellipsoids with $\Omega(d\sigma\sqrt{T})$; distinct model. |
| 41 | `"Lattimore" "Gyorgy" "Mirror Descent and the Information Ratio" "finite" "linear" "log K" OR "lower bound"` | Verified COLT 2021 studies exploration-by-optimization upper bounds via information ratio; no FRL-330 lower bound. |
| 42 | `("Hexagon" OR "We-Solve" OR "MathAudit" OR "Lean") "Ito" "linear bandits" OR "structured arms" OR "log(K/d)"` | Zero matches in public automated-proof or Lean repositories. |
| 43 | `"A Tight Lower Bound for Non-stochastic Multi-armed Bandits with Expert Advice" "Chase" "Ito" "Mehalel" "linear" OR "contextual"` | Confirmed COLT 2026 paper is strictly about non-stochastic MwE ($\Theta(\sqrt{TK\log(N/K)})$), not linear bandits. |
| 44 | `"On the Minimax Regret for Contextual Linear Bandits and Multi-Armed Bandits with Expert Advice" "Corollary 1" OR "Theorem 4" OR "Corollary 2" OR "open"` | Confirmed Theorem 4 uses $K = 2^{d_0}$, $d = d_0 S$, $|\mathcal{X}| = S$ ($\Omega(d_0\sqrt{ST})$), which forces $K = 2^d$ at $S = 1$. |
| 45 | `"Volumetric Spanners" "Hazan" "Karnin" "lower bound" linear bandits` | Confirmed JMLR 2016 studies volumetric spanners for convex action sets; no finite-$K$ $\log_+(K/d)$ lower bound. |
| 46 | `"Improved Algorithms for Linear Stochastic Bandits" "Abbasi-Yadkori" "Pal" "Szepesvari" "lower bound" finite` | Confirmed NeurIPS 2011 proves OFUL $\tilde{O}(d\sqrt{T})$ upper bounds via self-normalized martingales. |
| 47 | `"A Lower Bound for Linear and Kernel Regression with Adaptive Covariates" "Lattimore" OR "linear bandits" "finite" "log"` | Confirmed COLT 2023 proves continuous-time regression confidence-interval lower bounds; distinct question. |
| 48 | `"linear bandit" "lower bound" "finite action set" "d <= K <= 2^d" OR "K <= 2^d" OR "log(K/d)" OR "log_+(K/d)"` | Confirmed no fixed-arm $\Omega(\sqrt{dT\max\{1,\log(K/d)\}})$ lower bound across $d \le K \le 2^d$ is indexed. |
| 49 | `"Nearly Minimax-Optimal Regret for Linearly Parameterized Bandits" "time-varying" OR "changing" OR "fixed action set" "Li" "Wang" "Zhou"` | Confirmed Li, Wang, & Zhou (COLT 2019 / IEEE TIT 2024) relies crucially on changing contextual action sets $\mathcal{A}_t$. |
| 50 | `"7169e48889a07662f4168e3911c4a69e" OR "On the Minimax Regret for Contextual Linear Bandits" "non-contextual" OR "S = 1" OR "linear bandits" "open"` | Confirmed $S = 1$ specializes Corollary 1 to non-contextual linear bandits while Theorem 4 leaves $d < K < 2^d$ open. |
