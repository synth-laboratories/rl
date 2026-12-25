# Literature and Novelty Review · FRL-335

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Question

- **Tor Lattimore (2015 / 2016)**, *Regret Analysis of the Finite-Horizon Gittins Index Strategy for Multi-Armed Bandits*, `arXiv:1511.06014v1` (November 18, 2015, p. 11) and *Proceedings of the 29th Conference on Learning Theory (COLT 2016)*, PMLR 49, pp. 1214–1245 (Section 4, *Discussion — Asymptotic optimality*, p. 12).
  - **What it proves:** Derives finite-time upper and lower bounds on the exact Gaussian finite-horizon Gittins index $\gamma(m, v, h) = m + \alpha(v, h)$ (Theorem 1), establishes near-optimal minimax regret $O(\sqrt{d n \log n})$, and proves in Theorem 12 and equation (19) (p. 11) that for arbitrary nondegenerate proper Gaussian priors, the frequentist regret satisfies $\limsup_{n \to \infty} R_\mu(n)/\log n \le c \sum_{i : \Delta_i > 0} \Delta_i^{-1}$ for a universal constant $c > 0$.
  - **Open question (FRL-335):** In Section 4 (*Asymptotic optimality*, COLT 2016 p. 12 / preprint p. 11), Lattimore notes that the zero-margin failure probability scales as $O((\log n)/n)$ rather than $O(1/n)$, preventing his proof from yielding the exact Lai–Robbins leading constant $c = 2$, and leaves open whether $\lim_{n \to \infty} R_\mu(n)/\log n = \sum_{i : \Delta_i > 0} 2/\Delta_i$ holds for the exact undiscounted finite-horizon Gittins index strategy.

---

## 2. Core Cited Evidence in `question.json`

1. **Aurélien Garivier, Pierre Ménard, and Gilles Stoltz (2018)**, *Explore First, Exploit Next: The True Shape of Regret in Bandit Problems*, `arXiv:1602.07182v3` (October 13, 2018; *Mathematics of Operations Research*, 2019).
   - **Role:** Theorem 1 (p. 9, using the fundamental information inequality on p. 6) establishes the sharp asymptotic lower bound $\liminf_{n\to\infty} R_\mu(n)/\log n \ge \sum_{i:\Delta_i>0} \Delta_i / \mathrm{KL}(\nu_i, \nu_{i^*})$ for uniformly efficient policies; for unit-variance Gaussians, $\mathrm{KL}(\mathcal{N}(\mu_i, 1), \mathcal{N}(\mu^*, 1)) = \Delta_i^2 / 2$, giving the benchmark $\sum_{i:\Delta_i>0} 2/\Delta_i$. (Our proof establishes the matching lower bound directly from first principles for the horizon-dependent sequence $(\pi_n)_{n\ge 1}$ in Lemma 7 and Theorem 2.)

2. **Emilie Kaufmann (2017 / 2018)**, *On Bayesian index policies for sequential resource allocation*, `arXiv:1601.01190v3` (November 6, 2017; *The Annals of Statistics*, Vol. 46, No. 2, pp. 842–865, 2018).
   - **Role:** Proves exact asymptotic optimality for `Bayes-UCB` and for two tractable approximate-Gittins index rules (`kl-UCB+` and `kl-UCB-H+`, Theorem 8, p. 11) in one-dimensional exponential families. Explicitly records in Section 4.2 (PDF p. 13) that exact asymptotic optimality of the *true* finite-horizon Gittins index policy remains unresolved.

---

## 3. Related Bayesian, Optimal-Stopping, and Frequentist Bandit Literature

| Work | Model / Policy | Main Result | Separation from FRL-335 |
| --- | --- | --- | --- |
| **Gittins (1979)**, *JRSS-B* 41(2); **Gittins & Jones (1974)** | Infinite-horizon geometrically discounted Bayesian bandits | Bayes-optimality of the discounted Gittins index policy | Addresses Bayesian discounted reward rather than undiscounted finite-horizon frequentist regret |
| **Lai & Robbins (1985)**, *Adv. Appl. Math.* 6(1) | Uniformly good frequentist bandit policies | Sharp asymptotic regret lower bound and asymptotically optimal UCB rules | Sets the asymptotic optimality benchmark; does not analyze the exact finite-horizon Gittins policy |
| **Chernoff (1961, 1965)**; **Breakwell & Chernoff (1964)** | Continuous-time Gaussian drift optimal stopping | Free-boundary PDE asymptotics for Brownian stopping boundaries | Continuous-time Brownian asymptotics; our proof avoids free-boundary PDEs entirely |
| **Chang & Lai (1987)**, *Adv. Appl. Probab.* 19(4); **Lai (1987)**, *Ann. Statist.* 15(3) | Discounted Gaussian Gittins index & approximate index policies | Diffusion approximations to discounted Gittins indices; asymptotic optimality of approximate/UCB-type index rules | Covers discounted or approximate indices rather than the exact undiscounted finite-horizon Gittins rule |
| **Brezzi & Lai (2002)**, *J. Econom. Dynam. Control* 27(1); **Yao (2006)**, *IMS LNMS* 52 | Closed-form approximations to discounted Gaussian Gittins indices | Sharp numerical and asymptotic diffusion approximations | Provides approximations to the index rather than exact frequentist optimality of the finite-horizon policy |
| **Farias & Gutin (2016 / 2022)**, *NIPS 2016* & *Operations Research* 70(6):3432–3456 | *Optimistic Gittins Indices* (OGI) with increasing geometric discount factors | Exact Lai–Robbins asymptotic optimality for optimistic discounted approximations | Modifies both the stopping problem (optimistic relaxation) and the horizon model (geometric discounting), rather than analyzing the exact undiscounted finite-horizon Gittins policy |
| **Lattimore (2015 / COLT 2016)** | Exact undiscounted finite-horizon Gittins policy, unit-variance Gaussian bandits | $O(\sqrt{d n \log n})$ minimax regret and $\limsup R_\mu(n)/\log n \le c\sum \Delta_i^{-1}$ | Left exact constant $c = 2$ open (FRL-335) |
| **Kaufmann (2017 / *Ann. Statist.* 2018)** | `Bayes-UCB`, `kl-UCB+`, `kl-UCB-H+` | Exact asymptotic optimality for approximate-Gittins indices | Explicitly identifies the exact finite-horizon Gittins rule as open (Section 4.2) |
| **This resolution (Theorems 1–3)** | Exact undiscounted finite-horizon Gittins index strategy, arbitrary $d \ge 2$, real means, proper Gaussian priors | $\lim_{n\to\infty} R_\mu(n)/\log n = \sum_{i:\Delta_i>0} 2/\Delta_i$ | Resolves FRL-335 directly from first principles with full Lean 4.24.0 verification (human technical review pending) |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across arXiv, COLT/NeurIPS/ICML proceedings, *Annals of Statistics*, *Operations Research*, *Mathematics of Operations Research*, and Semantic Scholar checked Lattimore (`1511.06014`, COLT 2016), Kaufmann (`1601.01190`, *Ann. Statist.* 2018), Garivier–Ménard–Stoltz (`1602.07182`), Farias–Gutin (*Oper. Res.* 2022), and 2020–2026 papers citing `1511.06014` or studying finite-horizon Gittins indices for Gaussian bandits. Checking `FrontierRL-public/solutions/` also confirmed that `FRL-335` has no existing public solution directory. No prior resolution establishing exact asymptotic optimality of the undiscounted finite-horizon Gittins index strategy with proper Gaussian priors was located. Human technical review is pending; no priority claim is made.
