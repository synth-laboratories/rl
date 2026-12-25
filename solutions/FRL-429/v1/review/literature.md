# Literature and Novelty Review · FRL-429

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Question

- **Julian Zimmert and Yevgeny Seldin (2018 / 2019 / 2021 / 2022)**, *Tsallis-INF: An Optimal Algorithm for Stochastic and Adversarial Bandits*, first posted as `arXiv:1807.07623v1` (19 July 2018); conference version at AISTATS 2019 (*PMLR* 89:467–475); journal version in *Journal of Machine Learning Research* 22(19-753), 2021; `arXiv:1807.07623v6` (2 March 2022), Section 4.1 (discussion after Theorem 1, pp. 10–11) and Section 9 (p. 30).
  - **What it proves:** Introduces $1/2$-Tsallis-INF (FTRL/OMD with Tsallis entropy of power $1/2$ and learning rate $\eta_t \propto 1/\sqrt{t}$), achieving $O(\sqrt{KT})$ adversarial regret and $O(\sum_{i:\Delta_i > 0} \frac{\log T}{\Delta_i})$ stochastic regret simultaneously without knowing the regime or horizon. With reduced-variance loss estimators (centered around $1/2$), the stochastic leading constant for small-gap $\mathrm{Bernoulli}(\frac{1}{2} + \Delta_i)$ instances improves from $4$ to $1$ (while the stated reduced-variance adversarial bound also incurs an additive $K\log T$ term).
  - **Open question (FRL-429):** Because the Lai–Robbins information-theoretic lower bound for small-gap $\mathrm{Bernoulli}(\frac{1}{2} + \Delta_i)$ bandits has normalized coefficient $1/2$ (from $\mathrm{kl}(\frac{1}{2}+\Delta, \frac{1}{2}) = 2\Delta^2 + O(\Delta^4)$), a factor-of-$2$ gap ($1$ vs. $1/2$) remained. Zimmert and Seldin explicitly pose closing this factor-of-$2$ gap—either by constructing an adversarially robust policy attaining the exact small-gap coefficient $1/2$, or by proving a stronger lower bound in the self-bounding regime. `FRL-429` selects the stochastic-upper-bound route with universal minimax-order adversarial robustness $R(T) \le C\sqrt{KT}$ against all adaptive adversaries.

---

## 2. Core Cited Evidence in `question.json`

1. **Saeed Masoudian and Yevgeny Seldin (2021)**, *Improved Analysis of the Tsallis-INF Algorithm in Stochastically Constrained Adversarial Bandits and Stochastic Bandits with Adversarial Corruptions*, COLT 2021 (*PMLR* 134, Theorem 3, eq. (6), p. 6).
   - **Role:** Refines the time-and-gap dependence and adversarial corruption term for $1/2$-Tsallis-INF, but its iterated small-gap stochastic limit still yields normalized leading coefficient $1$ rather than $1/2$.

2. **Shinji Ito, Taira Tsuchiya, and Junya Honda (2022)**, *Adversarially Robust Multi-Armed Bandit Algorithm with Variance-Dependent Regret Bounds*, COLT 2022 (*PMLR* 178:1421–1422; `arXiv:2206.06810v1`, 14 June 2022, Theorem 1, p. 3; Section 6, p. 13).
   - **Role:** Introduces a variance-adaptive FTRL Best-of-Both-Worlds algorithm replacing the leading stochastic term with $\approx \frac{4\sigma_i^2}{\Delta_i}\log T$ (plus $\log(1/\Delta_i)$ factors). On $\mathrm{Bernoulli}(\frac{1}{2} + \Delta_i)$ instances ($\sigma_i^2 \to 1/4$), this still gives normalized small-gap coefficient $4 \cdot \frac{1}{4} = 1$ (2× Lai–Robbins), while its worst-case adversarial bound includes an extra $\sqrt{\log T}$ factor; Section 6 explicitly repeats the factor-of-$2$ stochastic challenge.

3. **Mengxiao Zhang (2026)**, *Achieving Minimax-Optimal First-Order and Best-of-Both-Worlds Regret Simultaneously in Multi-Armed Bandits*, `arXiv:2610.39457v1` (29 October 2026, Theorem 3.1, p. 6; Theorem 4.1, p. 8).
   - **Role:** Achieves a minimax-optimal first-order adversarial bound of order $\sqrt{K L^*} + K$ simultaneously with logarithmic gap-dependent stochastic regret, but the stochastic guarantee is an order bound and does not establish the sharp small-gap leading constant $1/2$.

---

## 3. Related Stochastic, Adversarial, and Best-of-Both-Worlds Bandit Literature

| Work | Policy / Framework | Adversarial Bound (Adaptive) | Stochastic Regret | Small-Gap Bernoulli Constant | Separation from FRL-429 |
| --- | --- | --- | --- | --- | --- |
| **Lai & Robbins (1985)**, *Adv. Appl. Math.* 6(1); **Burnetas & Katehakis (1996)** | Uniformly consistent stochastic bandits | — | Lower bound | $1/2$ (exact lower bound) | Establishes the converse small-gap constant $1/2$ via $\mathrm{kl}(\frac{1}{2}+\Delta, \frac{1}{2}) = 2\Delta^2 + O(\Delta^4)$ |
| **Honda & Takemura (2010)**, COLT 2010, pp. 67–79 | `DMED` (Minimum Empirical Divergence) | — (stochastic only) | $O(\log T)$ | $1/2$ (exact) | Asymptotically optimal on bounded-support stochastic bandits, but not adversarially robust |
| **Bubeck & Slivkins (2012)**, COLT 2012 (`arXiv:1202.4473`) | `SAO` (detect-and-switch) | $O(\sqrt{KT\log T})$ | $O((\log T)^2)$ | $> 1/2$ | Pioneered BoBW; incurs polylogarithmic stochastic and $\sqrt{\log T}$ adversarial overhead |
| **Auer & Chiang (2016)**, COLT 2016 (*JMLR W&CP* 49:116–120; `arXiv:1605.08722`) | `SAPO` & adaptive impossibility theorem | $O(K\sqrt{T\log T})$ | $O(\sum \frac{\log T}{\Delta_i})$ | $> 1/2$ | Proves impossibility for realized hindsight-best arm regret under adaptive adversaries (excluded by `boundary`); pseudo-regret bound has extra $\sqrt{K\log T}$ |
| **Seldin & Lugosi (2017)**, COLT 2017 (*PMLR* 65:1743–1759; `arXiv:1702.06103`) | `EXP3++` (building on Seldin & Slivkins 2014) | $O(\sqrt{KT\log K})$ | $O((\log T)^2)$ | $> 1/2$ | Eliminates $e^{1/\Delta^2}$ term, but retains $(\log T)^2$ stochastic scaling and $\sqrt{\log K}$ adversarial factor |
| **Wei & Luo (2018)**, COLT 2018 (*PMLR* 75:1263–1291) | Adaptive Log-Barrier OMD | $O(\sqrt{KT\log T})$ (plus variance/path-length) | $O(K\log^2 T/\Delta)$ | $> 1/2$ | Introduced adaptive log-barrier regularization in OMD; retains logarithmic overhead in both regimes |
| **Zimmert & Seldin (2018 / 2021 / 2022)**, AISTATS 2019 / *JMLR* 22 (`arXiv:1807.07623v6`) | `Tsallis-INF` ($1/2$-Tsallis FTRL/OMD) | $O(\sqrt{KT})$ (RV variant adds $K\log T$) | $O(\sum \frac{\log T}{\Delta_i})$ | $1$ | Posed FRL-429; fixed-scale Tsallis leaves factor-of-$2$ stochastic gap |
| **Masoudian & Seldin (2021)**, COLT 2021 (*PMLR* 134) | Refined `Tsallis-INF` | $O(\sqrt{KT})$ | $O(\sum \frac{\log T}{\Delta_i})$ | $1$ | Tightens corruption/gap analysis; small-gap coefficient remains $1$ |
| **Ito, Tsuchiya, & Honda (2022)**, COLT 2022 (*PMLR* 178; `arXiv:2206.06810v1`) | Variance-adaptive FTRL | $O(\sqrt{KT\log T})$ | $O(\sum \frac{4\sigma_i^2}{\Delta_i}\log T)$ | $1$ | Variance-adaptive; $\sqrt{\log T}$ adversarial factor; repeats factor-of-$2$ challenge |
| **Dann, Wei, & Zimmert (2023)**, COLT 2023 (*PMLR* 195:5503–5570) | Black-box BoBW reduction | $\tilde{O}(\sqrt{T})$ | $O(\log T)$ | Order bound only | General BoBW reduction for structured bandits and MDPs; does not target the sharp constant $1/2$ |
| **Zhang (2026)**, `arXiv:2610.39457v1` | First-order BoBW bandit policy | $O(\sqrt{KL^*} + K)$ | $O(\log T)$ | Order bound only | Minimax first-order + BoBW order bound; does not establish sharp leading constant |
| **This resolution (Policy $\Pi_K$, Theorem 1)** | **Hybrid Ada-Tsallis + Monotone Epoch-Adaptive Log-Barrier FTRL + Vanishing Exploration Floor** | **Yes ($R(T) \le 50\sqrt{KT}$, all $T \ge 1$)** | **Yes ($O(\log T)$, any $[0,1]^K$ law)** | **Yes ($\le 1/2$, uniform over orientations)** | **Simultaneously attains universal $O(\sqrt{KT})$ adversarial robustness, universal $O(\log T)$ stochastic regret, and the exact constant $1/2$; machine-checked in Lean 4.24.0 (human review pending)** |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across arXiv, JMLR, COLT, AISTATS, and NeurIPS reviewed Zimmert & Seldin (`Tsallis-INF`, 2018–2022), Masoudian & Seldin (COLT 2021), Ito, Tsuchiya, & Honda (COLT 2022), Wei & Luo (COLT 2018), Honda & Takemura (COLT 2010), Bubeck & Slivkins (COLT 2012), Auer & Chiang (COLT 2016), Seldin & Lugosi (COLT 2017), Dann, Wei, & Zimmert (COLT 2023), and Zhang (Oct 2026), as well as recent work analyzing fixed-scale Tsallis-INF constants. Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-429`. No prior work establishing simultaneous universal $O(\sqrt{KT})$ adaptive-adversarial pseudo-regret, universal $O(\log T)$ stochastic regret on $[0, 1]^K$, and the exact small-gap Bernoulli constant $\le 1/2$ for a single anytime policy was located. Human technical review is pending; no priority claim is made.
