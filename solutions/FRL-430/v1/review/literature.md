# Literature and Novelty Review · FRL-430

**Audit Date:** `2026-12-24`  
**Verdict:** **NO MATCHING PRIOR RESOLUTION LOCATED AS OF 2026-12-24** *(provisional; independent human peer review and priority confirmation remain pending).*

## Primary Source and Exact Open Question

- **Tor Lattimore (2017)**, *A Scale Free Algorithm for Stochastic Bandits with Bounded Kurtosis*, NeurIPS 2017, vol. 30, pp. 1584–1593 (`arXiv:1703.08937`, posted March 27, 2017).
  - **Exact locator:** Section 4 (*Optimal constants*, p. 8 / preprint p. 9) and Section 3, equation (6) (p. 6).
  - **Existing bounds in Lattimore (2017):**
    - Theorem 2 (p. 2): introduces a scale-free median-of-means / robust UCB policy under the inclusive kurtosis bound $\kappa(\nu_i) \le \kappa_0$, attaining logarithmic expected regret with leading coefficient $C \sum_{i : \Delta_i > 0} \Delta_i(\kappa_0 - 1 + \sigma_i^2/\Delta_i^2)$ for a universal constant $C$.
    - Section 3, equation (6) and Theorem 7 (p. 6): states the Burnetas–Katehakis information lower bound $\sum_{i : \Delta_i > 0} \Delta_i / D_{\kappa_0}(\nu_i, \mu^*)$ on the strict kurtosis class $\mathcal{H}_{\kappa_0}$, and obtains matching upper estimates on $D_{\kappa_0}$ (and thus lower bounds matching Theorem 2 up to universal constants) when $\kappa_0 \ge 7/2$ under additional interior conditions.
    - Section 4 explicitly leaves open whether a single consistent policy achieves the exact Burnetas–Katehakis leading constant $\sum_{i : \Delta_i > 0} \Delta_i / D_{\kappa_0}(\nu_i, \mu^*)$ for every known $\kappa_0 > 1$ and $K \ge 2$ across all instances in $\mathcal{H}_{\kappa_0}^K$.

## Related Literature Checked Through December 24, 2026

1. **Burnetas & Katehakis (1996)**, *Optimal Adaptive Policies for Sequential Allocation Problems*, Advances in Applied Mathematics 17(2), 122–142 (extending Lai & Robbins, 1985).
   - Establishes the general instance-dependent asymptotic regret lower bound in terms of infimum KL divergence to mean-exceeding alternatives, providing the converse bound referenced in `question.json` and Lattimore (2017, eq. (6)).
2. **Wesley Cowan, Junya Honda, and Michael N. Katehakis (JMLR 2018)**, *Normal Bandits of Unknown Means and Variances: Asymptotic Optimality, Finite Horizon Regret Bounds, and a Solution to an Open Problem*.
   - Resolves exact Burnetas–Katehakis optimality for the scale-free *parametric* Gaussian family (unknown means and unknown variances, fixed kurtosis $3$) via the Inflated Sample Mean (ISM) policy. Does not treat the nonparametric scale-free kurtosis class $\mathcal{H}_{\kappa_0}$.
3. **Shubhada Agrawal, Sandeep K. Juneja, and Wouter M. Koolen (COLT 2021, PMLR 134)**, *Regret Minimization in Heavy-Tailed Bandits*.
   - Introduces $\mathrm{KL}_{\inf}$-UCB for heavy-tailed reward distributions with a *known absolute $(1 + \varepsilon)$-moment bound* $B$ and known $\varepsilon > 0$ (Theorem 1 and Corollary 2, p. 6), matching the Burnetas–Katehakis lower bound for that convex, scale-dependent moment class. Does not address the non-convex scale-free kurtosis class $\mathcal{H}_{\kappa_0}$ where no scale, variance, or absolute moment bound is given.
4. **Subhodip Panda and Shubhada Agrawal (April 16, 2026)**, *Regret Tail Characterization of Optimal Bandit Algorithms with Generic Rewards* (`arXiv:2604.14876v1`).
   - Proves that generalized $\mathrm{KL}_{\inf}$-UCB attains the exact Burnetas–Katehakis information coefficient and characterizes regret tails for any nonparametric class satisfying two abstract empirical information-concentration inequalities (Theorem 3.1, p. 5; Assumptions 2.3–2.4, p. 4). The authors verify these assumptions only for bounded support and known absolute moment bounds, leaving scale-free non-convex classes such as $\mathcal{H}_{\kappa_0}$ unchecked.
5. **Aaditya Ramdas (December 2026)**, *Asymptotically optimal regret in stochastic bandits via log-optimal asymptotic e-values* (`arXiv:2612.15875`).
   - Characterizes when a generic nonparametric reward class admits an anytime policy matching the Burnetas–Katehakis lower bound in terms of the existence of log-optimal two-arm asymptotic e-processes/e-values. Gives a general equivalence framework rather than establishing strong slice duality, the universal ceiling $D_\infty(\kappa_0)$, or empirical concentration/e-processes for the non-convex bounded-kurtosis class $\mathcal{H}_{\kappa_0}$.
6. **Heavy-tailed and robust bandit follow-ups (2020–2026):** Subsequent literature on heavy-tailed bandits (e.g., Lattimore & Szepesvári, *Bandit Algorithms*, 2020; Catoni-estimator, truncated-mean, and best-of-both-worlds heavy-tailed algorithms by Lee et al., Huang et al., and follow-ups through 2026) improves finite-time or minimax/best-of-both-worlds rates under known moment bounds or unknown parameters, without establishing exact Burnetas–Katehakis instance optimality on $\mathcal{H}_{\kappa_0}$.
7. **Public catalogue check (`FrontierRL-public/solutions/`):** Confirmed `FRL-430` has no existing public solution directory as of commit `5e5fb41` (Wave 8).

## Search Coverage Summary

Executed targeted web searches on `2026-12-24` across arXiv, NeurIPS/COLT/ICML/JMLR proceedings, OpenReview, and Semantic Scholar querying:
- `"A Scale Free Algorithm for Stochastic Bandits with Bounded Kurtosis" Lattimore optimal constants OR KLinf`
- `"bounded kurtosis" bandit "exact" OR "asymptotically optimal" OR "instance-optimal" OR "KL_inf" regret`
- `"2604.14876" OR ("Subhodip Panda" "Shubhada Agrawal" "Regret Tail Characterization") kurtosis`
- `"Lattimore" "kurtosis" bandit "D_kappa" OR "Burnetas" OR "Lai-Robbins" 2024 OR 2025 OR 2026`
- `"Agrawal" "Juneja" "Koolen" "Regret Minimization in Heavy-Tailed Bandits" kurtosis OR scale-free`
- `"KLinf-UCB" OR "KL_inf-UCB" "kurtosis" OR "scale-free" OR "scale free" bandit`
- `"Tor Lattimore" "kurtosis" bandit citations OR follow-up OR "asymptotic optimality" 2022..2026`
- `"Burnetas" "Katehakis" "kurtosis" bandit OR "heavy-tailed" "scale-free" 2024..2026`
- `"Aaditya Ramdas" "Burnetas" OR "asymptotic e-values" bandit 2025 OR 2026`
- `"2612.15875" kurtosis OR "Lattimore" OR "heavy-tailed" OR "scale-free"`
- `"Asymptotically optimal regret in stochastic bandits via log-optimal asymptotic e-values"`
- `"1703.08937" kurtosis bandit 2023 OR 2024 OR 2025 OR 2026`
- `"nonparametric" OR "heavy-tailed" "kurtosis" "KL_inf" OR "minimum empirical divergence" bandit`
- `"Cowan" "Katehakis" "normal" OR "unknown variance" bandit "exact" logarithmic regret`

No published or preprint resolution establishing exact Burnetas–Katehakis asymptotic optimality for the scale-free bounded-kurtosis class $\mathcal{H}_{\kappa_0}$ across all $\kappa_0 > 1$ and $K \ge 2$ was located. Independent human peer review and priority confirmation remain pending.
