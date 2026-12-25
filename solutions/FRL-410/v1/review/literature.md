# Literature and Novelty Review · FRL-410

**Audit Date:** `2026-12-24`  
**Verdict:** **NO MATCHING PRIOR RESOLUTION LOCATED AS OF 2026-12-24** *(provisional; independent human peer review and priority confirmation remain pending).*

## Primary Source and Exact Open Question

- **Yuval Filmus, Steve Hanneke, Idan Mehalel, and Shay Moran (2024)**, *Bandit-Feedback Online Multiclass Classification: Variants and Tradeoffs*, NeurIPS 2024 (`arXiv:2402.07453`, posted February 12, 2024; NeurIPS camera-ready December 2024).
  - **Exact locator:** Section 1.2 (after Theorem 1.6, p. 6 / preprint p. 7) and Section 4.1 (p. 10), posing the tight joint asymptotic order of $M(n, k, r)$ for $n \ge k \ge 2$ fallible experts with budget $r \ge 0$, correctness-only bandit feedback, and an oblivious adversary, between their established bounds $\Omega(k \log_k n + r)$ and $O(k \log_k n + k r)$.
  - **Adjacent results in the same paper:**
    - Theorem C.12 (p. 23): establishes the sharp bound $\Theta(k \log_k n + k r)$ when an **adaptive** adversary is permitted to satisfy the mistake budget only relative to the observed feedback (weak realizability).
    - Proposition E.2 (p. 25) & discussion (pp. 23, 26): proves the tight bound $\Theta(k + r)$ in the special case $n = k$ (constant experts).

## Related Literature Checked Through December 24, 2026

1. **Liad Erez, Alon Cohen, Tomer Koren, Yishay Mansour, and Shay Moran (COLT 2024, PMLR 247)**, *The Real Price of Bandit Information in Multiclass Classification* (`arXiv:2406.03897`).
   - Studies horizon-$T$ minimax regret in agnostic multiclass classification under bandit feedback, establishing $\widetilde{\Theta}(\min\{|\mathcal{H}| + \sqrt{T}, \sqrt{k T \log |\mathcal{H}|}\})$, and relates realizable deterministic bounds to the Bandit Littlestone Dimension. Does not resolve the horizon-uniform oblivious mistake bound $M(n, k, r)$ for fallible experts.
2. **Zeyuan Allen-Zhu, Sébastien Bubeck, and Yuanzhi Li (ICML 2018, PMLR 80)**, *Make the Minority Great Again: First-Order Regret Bound for Contextual Bandits* (`MYGA`).
   - Gives a first-order expected regret bound with an additive $O(k \log(n + T))$ term; the dependence on $T$ prevents a horizon-uniform $M(n, k, r)$ bound.
3. **Zachary Chase, Shinji Ito, and Idan Mehalel (Nov 2025)**, *A Tight Lower Bound for Non-stochastic Multi-armed Bandits with Expert Advice* (`arXiv:2511.00257`).
   - Settles the non-stochastic MAB with expert advice horizon-$T$ regret lower bound $\Omega(\sqrt{T K \log(N/K)})$ matching Kale (2014). Distinct problem (general losses, horizon-$T$ regret, not fallible-expert correctness-only multiclass mistake bounds).
4. **Classical deterministic/realizable multiclass bandit mistake bounds:** Daniely & Helbertal (COLT 2013), Long (COLT 2017 / JMLR 2020), and Raman, Subedi, & Tewari (2024) study the realizable ($r = 0$) or general Littlestone/Bandit-Littlestone setting rather than the oblivious fallible-expert rate $\Theta(k \log_k n + r)$ for large $r$.
5. **Public catalogue check (`FrontierRL-public/solutions/`):** Confirmed `FRL-410` has no existing public solution directory as of commit `5e5fb41` (Wave 8).

## Search Coverage Summary

Executed targeted web searches on `2026-12-24` across arXiv, NeurIPS/COLT/ICML/ALT proceedings, OpenReview, DBLP, and Semantic Scholar querying `"Bandit-Feedback Online Multiclass Classification" "Filmus" "Hanneke" "Mehalel" "Moran"`, `"2402.07453"`, `"fallible experts" bandit multiclass "k log_k n + r"`, `"oblivious" "bandit feedback" "multiclass" "mistake bound" 2025 OR 2026`, `"Idan Mehalel" OR "Yuval Filmus" "bandit" 2025 OR 2026`, and `"Real Price of Bandit" 2025 OR 2026`. No published or preprint resolution closing the oblivious $O(k \log_k n + r)$ upper bound for all $n \ge k \ge 2$ and $r \ge 0$ was found. Independent human peer review and priority confirmation remain pending.
