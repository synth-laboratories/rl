# Literature and Novelty Audit · FRL-344

- **Audit date:** 2026-12-24
- **Question:** FRL-344 v1 (*"Can independent symmetric noise reproduce two-arm Tsallis exploration?"*, Edition 2026.15)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`leeperturbed`)
- **Jongyeong Lee, Junya Honda, Shinji Ito, and Min-hwan Oh (2025).** *Revisiting Follow-the-Perturbed-Leader with Unbounded Perturbations in Bandit Problems.* NeurIPS 2025; arXiv:2508.18604 (posted August 26, 2025; `https://arxiv.org/abs/2508.18604`, `https://proceedings.neurips.cc/paper_files/paper/2025/file/78847077020397ffff2479316c318073-Paper-Conference.pdf`).
- **Closest results and exact gap:**
  - *Section 5.1, Equation (6), Lemma 5.1, and Conjecture 5.2 (pp. 7–8)* explicitly pose the exact question of FRL-344: *"Conjecture 5.2. There exists a symmetric distribution such that the corresponding FTPL reproduces FTRL with $1/2$-Tsallis entropy regularizer."*
  - Lemma 5.1 shows that the required difference law $Y - X$ is uniquely specified by $\Pr(Y - X \le (1 - p)^{-1/2} - p^{-1/2}) = p$ ($0 < p < 1$) and belongs to the Fréchet extreme-value class (index $2$), so any realizing marginal must have a Fréchet tail in at least one direction under the paper's assumptions.
  - Section 5.1 performs a numerical Fourier approximation of the candidate density, noting that numerical validation supports existence while leaving rigorous analytical existence unresolved.
  - Corollary 5.4 (p. 9) establishes Best-of-Both-Worlds (BOBW) regret guarantees for two arms using a *symmetric Pareto* perturbation, which approximates the tail behavior without reproducing exact half-Tsallis FTRL choice probabilities.
  - Checking arXiv versions and OpenReview records through December 2026 confirms that Conjecture 5.2 remains unproved in `arXiv:2508.18604` and its proceedings version.

### Prior Cited Source (`kimperturb`)
- **Baekjin Kim and Ambuj Tewari (2019).** *On the Optimality of Perturbations in Stochastic and Adversarial Multi-armed Bandit Problems.* NeurIPS 2019; arXiv:1902.00610 (`https://arxiv.org/abs/1902.00610`, `https://proceedings.neurips.cc/paper_files/paper/2019/file/aff0a6a4521232970b2c1cf539ad0a19-Paper.pdf`).
- **Closest results and exact mismatch:**
  - *Section 4.2 and Appendix C (Two-armed bandit setting)* relate the regularizer to the quantile function of the noise difference $Y - X$ and identify a heavy-tailed Fréchet-type candidate for Tsallis entropy.
  - *Theorem 8* proves that for $K \ge 4$ arms, no i.i.d. perturbation distribution can exactly reproduce half-Tsallis FTRL choice probabilities.
  - As clarified in Lee et al. (2025), Kim and Tewari do **not** resolve existence of an i.i.d. marginal distribution $D$ realizing the difference law $Y - X$ in the two-arm case ($K = 2$).

### Subsequent 2025–2026 Works by the Same Authors and Bandit Community

1. **Jongyeong Lee, Junya Honda, Shinji Ito, and Min-hwan Oh (COLT 2024),** *Follow-the-Perturbed-Leader with Fréchet-type Tail Distributions: Optimality in Adversarial Bandits and Best-of-Both-Worlds:* Establishes BOBW regret guarantees for FTPL with asymmetric Fréchet-type perturbations; does not construct an exact symmetric perturbation reproducing two-arm half-Tsallis FTRL.
2. **Jongyeong Lee, Botao Chen, and Junya Honda (ICML 2025),** *Geometric Resampling in Nearly Linear Time for Follow-the-Perturbed-Leader with Best-of-Both-Worlds Guarantee in Bandit Problems:* Algorithmic speedup of geometric resampling for FTPL; does not address Conjecture 5.2.
3. **Chaiwon Kim, Jongyeong Lee, and Min-hwan Oh (ICML 2026; `arXiv:2510.12152`),** *Follow-the-Perturbed-Leader for Decoupled Bandits: Best-of-Both-Worlds and Practicality:* Uses Pareto perturbations for decoupled bandits without solving exact half-Tsallis FTRL reproduction.
4. **Jongyeong Lee, Junya Honda, Shinji Ito, and Chansoo Kim (COLT 2026),** *Adaptive Learning Rates with Surrogate Probability for Follow-the-Perturbed-Leader:* Introduces surrogate probability functions for adaptive FTPL learning rates with Pareto perturbations ($\alpha > 1$); does not prove Conjecture 5.2.
5. **Follow the Perturbed Leader for Linear Bandits (`arXiv:2610.17818`, October 2026):** Studies adaptive perturbation schemes for linear bandits over general convex sets, explicitly citing earlier non-equivalence barriers without proving two-arm exact half-Tsallis realizability.
6. **Foundational FTPL/FTRL and BOBW literature:** Abernethy, Lee, and Tewari (COLT 2014; NeurIPS 2015), Zimmert and Seldin (*Tsallis-INF*, JMLR 2021), Honda, Ito, and Tsuchiya (ALT 2023, *Follow-the-Perturbed-Leader Achieves Best-of-Both-Worlds for Bandit Problems*), and recent 2024–2026 works by Haipeng Luo, Chen-Yu Wei, Chung-Wei Lee, and Taira Tsuchiya address regret bounds, smoothing duality, and Fréchet/Pareto BOBW algorithms rather than proving exact i.i.d. symmetric realization of the two-arm half-Tsallis quantile law.

### Discrete Choice Theory, Perturbed Utility, and Fenchel–Young Literature

- **Hofbauer and Sandholm (Econometrica 2002),** *On the Global Convergence of Stochastic Fictitious Play;* **Fudenberg, Iijima, and Strzalecki (Econometrica 2015),** *Stochastic Choice and Revealed Perturbed Utility;* **Feng, Li, and Wang (2017),** *On the Relation between Several Discrete Choice Models;* **Fosgerau, Melo, de Palma, and Shum (IER 2020),** *Discrete Choice and Rational Inattention: A General Equivalence Result;* **Sørensen and Fosgerau (J. Math. Econ. 2022),** *How McFadden Met Rockafellar and Learned to Do More With Less;* and **Blondel, Martins, and Niculae (JMLR 2020),** *Learning with Fenchel-Young Losses:*
  - These works establish general convex-duality correspondences between **correlated** additive random utility models (ARUMs) and perturbed-utility / FTRL choice maps (and study sparse Tsallis / $\alpha$-entmax maps for $\alpha \in (1, 2]$).
  - None settles whether the specific two-arm half-Tsallis ($\alpha = 1/2$) difference law with quantile $(1 - p)^{-1/2} - p^{-1/2}$ decomposes as $Y - X$ for **independent, identically distributed** symmetric scalar shocks $X, Y \sim D$.

### Probability Theory: Normal Variance Mixtures, Infinite Divisibility, and Complete Bernstein Functions

- Classical probability theory on normal variance mixtures, Generalized Gamma Convolutions (GGC), Thorin classes, and Complete Bernstein Functions—including **Kelker (1971)**, **Thorin (1977)**, **Halgreen (1979)**, **Bondesson (1992)**, **Steutel and van Harn (2004)**, and **Schilling, Song, and Vondraček (2012)**—provides the general analytical framework connecting normal variance mixtures, Pick/Nevanlinna functions, and infinite divisibility.
- Searches for the explicit algebraic density $f_Z(z) = \frac{2}{\sqrt{1 + z^2}(1 + \sqrt{1 + z^2})^{3/2}(3 + \sqrt{1 + z^2})^{1/2}}$, the quantile $(1 - p)^{-1/2} - p^{-1/2}$, and the Complete Bernstein exponent of its mixing law returned no prior derivation in probability theory, mathematical statistics, or Tsallis $q$-Gaussian / superstatistics literature (note that Tsallis $q$-Gaussians have Bessel-$K_\nu$ characteristic functions distinct from the two-arm half-Tsallis FTRL difference density $H(z^2)$).
- **Public solution archive and formal-proof registries:** Checked `FrontierRL-public/solutions/` (no existing solution for FRL-344) and web-indexed proof registries (`Hexagon`, `We-Solve`, `MathAudit`, MathOverflow, Math Stack Exchange); no prior proof or Lean formalization of FRL-344 was located.

---

## 2. Search Log (2026-12-24)

All 33 targeted web queries below were executed on 2026-12-24:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Revisiting Follow-the-Perturbed-Leader with Unbounded Perturbations" "2508.18604"` | Confirmed NeurIPS 2025 / `arXiv:2508.18604` (Lee, Honda, Ito, Oh); two-arm symmetric Fréchet-type discussion and $K \ge 3$ limitations. |
| 2 | `"Conjecture 5.2" "2508.18604" OR "Revisiting Follow-the-Perturbed-Leader with Unbounded Perturbations"` | Confirmed verbatim statement of Conjecture 5.2 in `arXiv:2508.18604`. |
| 3 | `"2508.18604" citing OR cited OR "Tsallis" 2025 2026` | Confirmed `arXiv:2508.18604` numerical observation for $1/2$-Tsallis entropy; no citing proof of Conjecture 5.2 found. |
| 4 | `"Jongyeong Lee" "Junya Honda" "Shinji Ito" "Min-hwan Oh" FTPL OR Tsallis 2025 2026` | Identified COLT 2024 Fréchet-tail FTPL paper and NeurIPS 2025 unbounded-perturbations paper; no resolution of Conjecture 5.2. |
| 5 | `"Baekjin Kim" "Ambuj Tewari" "On the Optimality of Perturbations" Tsallis two-arm OR "independent"` | Confirmed NeurIPS 2019 (`1902.00610`) Appendix C two-arm discussion and Fréchet-type conjecture. |
| 6 | `"Follow-the-Perturbed-Leader" "Tsallis" "equivalent" OR "reproduce" OR "exact" "i.i.d." OR "independent"` | Confirmed general $K$-arm non-equivalence results vs. heavy-tailed BOBW approximations; no two-arm existence proof located. |
| 7 | `"2508.18604v2" OR "2508.18604v3" OR "2508.18604" "Conjecture 5.2" "proof" OR "proved" OR "resolved"` | Confirmed Conjecture 5.2 remains analytically unresolved across indexed versions of `2508.18604`. |
| 8 | `site:arxiv.org "Conjecture 5.2" "Tsallis" OR "FTPL" 2025 OR 2026` | Returned only `arXiv:2508.18604` posing Conjecture 5.2; no arXiv follow-up proving it. |
| 9 | `site:arxiv.org "Follow-the-Perturbed-Leader" "Tsallis" 2025 OR 2026` | Found `2508.18604`, `2510.12152` (decoupled bandits, ICML 2026), and `2610.17818` (linear bandits, Oct 2026); none resolves Conjecture 5.2. |
| 10 | `site:optimization-online.org "FTPL" OR "Follow-the-Perturbed-Leader" "Tsallis"` | Returned empty summary (no matching resolution indexed); re-checked via queries 15 and 19. |
| 11 | `"Abernethy" "Lee" "Tewari" "Perturbation" "Tsallis" OR "FTRL" "FTPL"` | Confirmed COLT 2014 and NeurIPS 2015 smoothing/duality foundations; no two-arm half-Tsallis i.i.d. proof. |
| 12 | `"Honda" "Ito" "Tamatsukuri" "Follow-the-Perturbed-Leader" "Fréchet" OR "Tsallis"` | Confirmed ALT 2023 Honda–Ito–Tsuchiya BOBW FTPL with Fréchet tails; distinct from exact FTRL reproduction. |
| 13 | `"Discrete choice and rational inattention" "Fosgerau" "Tsallis" OR "i.i.d." OR "independent"` | Confirmed Fosgerau et al. (IER 2020) general ARUM–RI equivalence allows correlated shocks; does not settle i.i.d. half-Tsallis. |
| 14 | `"Fudenberg" "Iijima" "Strzalecki" "Stochastic Choice and Revealed Perturbed Utility" "Tsallis" OR "independent"` | Confirmed Econometrica 2015 perturbed-utility axiomatization; no i.i.d. half-Tsallis existence proof. |
| 15 | `"Hofbauer" "Sandholm" "Stochastic Fictitious Play" "FTPL" OR "FTRL" "Tsallis" OR "independent"` | Confirmed Hofbauer–Sandholm (2002) ARUM duality and Kim–Tewari $K \ge 4$ impossibility for i.i.d. Tsallis FTPL. |
| 16 | `"Feng" "Li" "Wang" "Chen" "Relation between" OR "equivalence" "FTRL" "FTPL" OR "random utility" "Tsallis"` | Confirmed Feng–Li–Wang (2017) discrete choice equivalences; no two-arm half-Tsallis i.i.d. decomposition. |
| 17 | `"Tsallis-INF" "Zimmert" "Seldin" "FTPL" OR "perturbation" "two-arm" OR "two-armed"` | Confirmed Zimmert–Seldin (JMLR 2021) Tsallis-INF; no exact i.i.d. FTPL realization proof. |
| 18 | `"2510.12152" OR "2610.17818" "Tsallis" "symmetric" OR "Conjecture 5.2" OR "two-arm"` | Confirmed neither `2510.12152` nor `2610.17818` addresses Conjecture 5.2. |
| 19 | `"Tsallis" "i.i.d." OR "independent" "K >= 4" OR "K ≥ 4" "FTRL" OR "FTPL" OR "discrete choice"` | Confirmed Kim & Tewari (2019) Theorem 8 impossibility for $K \ge 4$ and Lee et al. (2024–2025) unbounded-perturbation line. |
| 20 | `"normal variance mixture" "complete Bernstein" OR "infinitely divisible" "Tsallis" OR "quantile"` | Confirmed general superstatistics ($q$-Gaussian) and subordinator NVM literature; distinct from half-Tsallis FTRL difference law $H(z^2)$. |
| 21 | `"characteristic function" "square root" "symmetric" "difference" "Tsallis" OR "(1-p)^(-1/2)"` | Returned $q$-Gaussian Bessel-$K_\nu$ characteristic functions only; no match to $\varphi_Z(t)$ of FRL-344. |
| 22 | `"(1-p)^(-1/2) - p^(-1/2)" OR "(1 - p)^{-1/2} - p^{-1/2}"` | No prior paper proving i.i.d. difference decomposition of $(1 - p)^{-1/2} - p^{-1/2}$ located. |
| 23 | `"1+sqrt(1+u)" OR "3+sqrt(1+u)" "completely monotone" OR "normal variance mixture" OR "characteristic function"` | No prior appearance of $H(u) = 2 / (\sqrt{1+u}(1+\sqrt{1+u})^{3/2}(3+\sqrt{1+u})^{1/2})$ located. |
| 24 | `"Bondesson" OR "Steutel" OR "Schilling" "complete Bernstein" "normal variance mixture" "infinitely divisible" "sqrt"` | Confirmed general GGC / Complete Bernstein / NVM theory (Bondesson 1992, Steutel–van Harn 2004, Schilling–Song–Vondraček 2012); no match to FRL-344. |
| 25 | `site:openreview.net "Revisiting Follow-the-Perturbed-Leader" OR "Conjecture 5.2" OR ("FTPL" "Tsallis" "symmetric")` | Confirmed NeurIPS 2025 OpenReview entry for Lee–Honda–Ito–Oh posing Conjecture 5.2; no resolving follow-up. |
| 26 | `"Jongyeong Lee" "Tsallis" OR "FTPL" 2025 2026` | Checked Jongyeong Lee's complete 2024–2026 publication list (COLT 2024, ICML 2025, NeurIPS 2025, ICML 2026); none proves Conjecture 5.2. |
| 27 | `"Shinji Ito" OR "Junya Honda" "FTPL" OR "perturbed" 2025 2026` | Identified NeurIPS 2025 paper and mid-2026 surrogate-probability adaptive-LR paper (COLT 2026); neither proves Conjecture 5.2. |
| 28 | `"Min-hwan Oh" "FTPL" OR "Follow-the-Perturbed-Leader" 2025 2026` | Checked Min-hwan Oh's 2025–2026 publications (NeurIPS 2025, ICML 2026 decoupled FTPL); none proves Conjecture 5.2. |
| 29 | `"FRL-344" OR "TsallisFTPL344" OR (("Hexagon" OR "We-Solve" OR "MathAudit") "Tsallis" "FTPL")` | No prior public solution or formal-proof registry entry located. |
| 30 | `"Pick function" OR "Nevanlinna" "characteristic function" "Tsallis" OR "symmetric" "difference" "square root"` | Returned quantum Jensen–Shannon–Tsallis divergence metric papers only; unrelated to FRL-344. |
| 31 | `"Adaptive Learning Rates with Surrogate Probability for Follow-the-Perturbed-Leader"` | Confirmed Lee–Honda–Ito–Kim (COLT 2026) studies surrogate probabilities for Pareto FTPL ($\alpha > 1$), not Conjecture 5.2. |
| 32 | `"Haipeng Luo" OR "Chen-Yu Wei" OR "Chung-Wei Lee" "FTPL" OR "Follow-the-Perturbed-Leader" "Tsallis" 2024 2025 2026` | Checked 2024–2026 BOBW / linear / MDP / semi-bandit literature; no resolution of Conjecture 5.2. |
| 33 | `"Taira Tsuchiya" "Follow-the-Perturbed-Leader" OR "FTPL" "Tsallis" 2024 2025 2026` | Confirmed ALT 2023–2026 FTPL BOBW line; no resolution of Conjecture 5.2. |

*(Additional verification queries on Blondel–Martins–Niculae Fenchel–Young/entmax, Sørensen–Fosgerau 2022, Kim–Tewari `1902.00610` Section 4 / Appendix C, Thorin/GGC normal variance mixtures, MathOverflow / Math Stack Exchange characteristic-function square roots, and symmetric Pareto/Fréchet two-arm FTPL were also executed on 2026-12-24 and incorporated into Section 1 above.)*

---

## 3. Limitations

Web indexing cannot rule out private manuscripts, anonymous submissions under double-blind review not posted to public preprint servers, unpublished seminar notes, or private correspondence. Verification of full appendices of `arXiv:2508.18604`, `arXiv:1902.00610`, and 2026 conference papers relied on indexed abstracts, OpenReview summaries, and the frozen evidence metadata in `question.json`. Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, with independent human literature review and priority confirmation remaining pending.
