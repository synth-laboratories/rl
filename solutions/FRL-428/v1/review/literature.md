# Literature and Novelty Review · FRL-428

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Question

- **Tor Lattimore (2018)**, *Refining the Confidence Level for Optimistic Bandit Strategies*, *Journal of Machine Learning Research* 19(20):1–32, July 2018 (Section 2, paragraph preceding Table 1, p. 4; Theorem 1(a)–(c), p. 5).
  - **What it proves:** Introduces `ADA-UCB`, a refined upper confidence bound strategy for unit-variance Gaussian bandits that simultaneously attains:
    1. minimax optimality $R_T^{\mathrm{wc}} = O(\sqrt{KT})$,
    2. uniform finite-time Sub-UCB regret $R_T(\mu) = O(\sum_{\Delta_i > 0}(\Delta_i + \frac{\log T}{\Delta_i}))$, and
    3. exact Lai–Robbins asymptotic optimality $\lim_{T\to\infty} R_T(\mu)/\log T = \sum_{\Delta_i > 0} 2/\Delta_i$.
  - **Open question (FRL-428):** Because `ADA-UCB`'s exploration level uses a quantity depending on the full vector of pull counts $(N_1(t - 1), \dots, N_K(t - 1))$ across all arms, Lattimore explicitly notes in Section 2 (p. 4, immediately before Table 1) that `ADA-UCB` is *not* a true index policy, and asks whether a true-index policy—where each arm's score depends solely on its own observations/count and public parameters $(K, T, t)$—can satisfy all three guarantees simultaneously.

---

## 2. Core Cited Evidence in `question.json`

1. **Tor Lattimore (2015 / 2016)**, *Optimally Confident UCB: Improved Regret for Finite-Armed Bandits*, NeurIPS 2015 (`arXiv:1507.07880v3`, February 24, 2016, Algorithm 1 and Theorems 1–2, p. 3).
   - **Role:** Introduces horizon-dependent `OCUCB`, a true-index policy combining public clock and count information to attain both $O(\sqrt{KT})$ minimax regret and uniform Sub-UCB regret. However, its theorems fix an exploration parameter $\alpha > 2$ and do not establish the exact asymptotic constant $2$.

2. **Pierre Ménard and Aurélien Garivier (2017)**, *A minimax and asymptotically optimal algorithm for stochastic bandits*, ALT 2017 (`arXiv:1702.07211v2`, September 20, 2017, Theorem 2 following Theorem 1 on p. 4, p. 5).
   - **Role:** Introduces `KL-UCB++`, a true-index policy using a count-scaled exploration level $g(T / (K N_i))$ that achieves simultaneous minimax optimality and exact asymptotic optimality for bounded-mean one-parameter exponential families (including Gaussian rewards). However, its $T / (K N_i)$ scaling breaks uniform Sub-UCB on sparse-hard instances where $K - 2$ bad arms stop early and $t \ll T$ while $N_{i^*} \approx T/K$, and its displayed finite-time bound does not supply the uniform Sub-UCB guarantee.

3. **Hao Qin, Kwang-Sung Jun, and Chicheng Zhang (2026)**, *Achieving Adaptivity and Optimality for Multi-armed Bandits using Exponential Kullback-Leibler Maillard Sampling*, accepted at TMLR (`arXiv:2502.14379v3`, November 4, 2026, p. 9, discussion of constant minimax ratio and Sub-UCB).
   - **Role:** Analyzes randomized `Exp-KL-MS` policies achieving asymptotic optimality, Sub-UCB, and variance-adaptive bounds, but (i) lies outside the deterministic true-index class (randomized sampling depending on empirical maxima across arms), (ii) incurs a $\sqrt{\log K}$ factor in its worst-case minimax ratio, and (iii) explicitly highlights as of November 2026 the continuing challenge of combining a constant minimax ratio with Sub-UCB.

---

## 3. Related Stochastic Bandit Literature

| Work | Policy / Framework | Minimax $O(\sqrt{KT})$ | Uniform Sub-UCB | Exact Asymptotic | Separation from FRL-428 |
| --- | --- | --- | --- | --- | --- |
| **Lai & Robbins (1985)**, *Adv. Appl. Math.* 6(1); **Burnetas & Katehakis (1996)** | Uniformly efficient bandit strategies | — | — | Sharp lower bound | Establishes the information-theoretic asymptotic lower bound $\sum_{\Delta_i > 0} 2/\Delta_i$ |
| **Auer, Cesa-Bianchi, & Fischer (2002)**, *Mach. Learn.* 47 | `UCB1` | No ($O(\sqrt{KT\log T})$) | Yes | No (suboptimal constant) | Standard true-index UCB; neither minimax-optimal nor asymptotically sharp |
| **Audibert & Bubeck (2009)**, COLT 2009 / *JMLR* 2010 | `MOSS` | Yes | No | No | True-index count scaling $T/(K N_i)$ achieves minimax optimality but fails Sub-UCB and exact asymptotic optimality |
| **Garivier & Cappé (2011)**, COLT 2011; **Cappé et al. (2013)**, *Ann. Statist.* 41 | `KL-UCB` | No ($O(\sqrt{KT\log T})$) | Yes | Yes | True-index policy achieving Sub-UCB and exact asymptotic optimality, but with $\sqrt{\log T}$ minimax overhead |
| **Lattimore (2015 / 2016)**, `arXiv:1507.07880v3` | `OCUCB` | Yes | Yes | No | True-index policy with exploration parameter $> 2$; does not attain exact asymptotic constant $2$ |
| **Ménard & Garivier (2017)**, ALT 2017 (`arXiv:1702.07211v2`) | `KL-UCB++` | Yes | No | Yes | True-index policy with $T/(K N_i)$ scaling; lacks uniform Sub-UCB |
| **Garivier, Ménard, & Stoltz (2018)**, `arXiv:1602.07182v3` / *Math. Oper. Res.* 2019 | Fundamental information inequality | — | — | Lower bound | Modern clean derivation of the Lai–Robbins / bandit KL lower bound |
| **Lattimore (2018)**, *JMLR* 19(20) | `ADA-UCB` | Yes | Yes | Yes | Achieves all three criteria but depends on the full vector of pull counts (non-index); posed FRL-428 |
| **Garivier, Hadiji, Ménard, & Stoltz (2022)**, *JMLR* 23(179) | `KL-UCB-switch` | Yes | No | Yes | Switches between `KL-UCB` and `MOSS`-style index; not uniform Sub-UCB |
| **Qin, Jun, & Zhang (2026)**, TMLR (`arXiv:2502.14379v3`) | `Exp-KL-MS` | $O(\sqrt{KT\log K})$ | Yes | Yes | Randomized non-index policy; retains $\sqrt{\log K}$ minimax factor |
| **This resolution (Theorem 1)** | **Hybrid clock-and-count iterated-log true-index $\pi_{K, T}$** | **Yes ($C_1 = 3120$)** | **Yes ($C_2 = 1.1\times 10^9$)** | **Yes (including ties)** | **Simultaneously achieves all three guarantees inside the deterministic measurable true-index class; machine-checked in Lean 4.24.0 (human review pending)** |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across JMLR, COLT, NeurIPS, ALT, TMLR, arXiv, and Semantic Scholar reviewed Lattimore (2016 `OCUCB`, 2018 `ADA-UCB`), Ménard & Garivier (2017 `KL-UCB++`), Garivier & Cappé (2011 `KL-UCB`), Audibert & Bubeck (2009 `MOSS`), Garivier–Hadiji–Ménard–Stoltz (2022 `KL-UCB-switch`), Qin–Jun–Zhang (2026 `Exp-KL-MS`), and 2018–2026 bandit literature citing `ADA-UCB` or studying simultaneous minimax, Sub-UCB, and exact asymptotic optimality. Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-428`. No prior work establishing all three guarantees simultaneously for a deterministic measurable true-index policy was located. Human technical review is pending; no priority claim is made.
