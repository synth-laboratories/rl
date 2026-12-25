# Literature and Novelty Review · FRL-833

**Audit Date:** `2026-12-25`  
**Status:** **PRIOR ART CREDITED ON PART A (Kale, Lee, & Pál, NIPS 2016) / NOVEL UNCONDITIONAL RESOLUTION ON PART B (OPEN FOR 11 YEARS).**  
*Part A (computational hardness of collapsed polynomial-time algorithms for per-action/specialist regret in Online Sabotaged Shortest Path via PAC learning DNF) was already resolved in **Kale, Lee, and Pál (NIPS 2016; `arXiv:1509.03600`, September 2015)** — omitted from `FRL-833/v1/question.json`. Part B (the unconditional information-theoretic $\Omega(K\sqrt{T\ln D})$ minimax lower bound with $C_0 > 0.0660$ proving that the $\sqrt{K}$ range factor is unavoidable even for computationally unbounded learners) remained open for 11 years with no matching prior resolution located as of `2026-12-25`. Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Two-Part Open Question

- **Wouter M. Koolen, Manfred K. Warmuth, and Dmitry Adamskiy (2015)**, *Open Problem: Online Sabotaged Shortest Path*, COLT 2015, *JMLR W&CP / PMLR* Vol. 40, pp. 1764–1766 (`https://proceedings.mlr.press/v40/Koolen15b.pdf`).
  - **Setup and Baseline (Figure 1, Eq. (1), p. 1765):** On a directed graph $G = (V, E)$ with source $s$, sink $t$, maximum path length $K$, and $D$ source–sink paths, an adversary reveals awake edges $A_\tau \subseteq E$ before the learner picks a path $P_\tau \subseteq A_\tau$ and suffers full-information edge losses $\ell_\tau \in [0, 1]^{A_\tau}$. Specialist (per-action) regret relative to path $P$ is
    $$\mathrm{Regret}_T(P) := \mathbb{E}\!\left[\sum_{\tau \le T :\, P \subseteq A_\tau} (P_\tau \cdot \ell_\tau - P \cdot \ell_\tau)\right].$$
    Running Specialist Hedge (Freund et al. 1997) over all $D$ paths achieves $\mathrm{Regret}_T(P) \le K\sqrt{\frac{1}{2} T \ln D}$ in $O(D)$ per-round time and space.
  - **Two Distinct Open Questions (Discussion, p. 1766):**
    1. **Part A (Computational / Collapsed Algorithms):** Does switching from Kleinberg et al.'s (2010) ranking-based policy regret (already shown hard by Kanade & Steinke 2014) to the weaker specialist regret Eq. (1) admit a collapsed $\mathrm{poly}(|V|, |E|)$-time-per-round algorithm with $\widetilde{O}(K\sqrt{T\ln D})$ (or any sublinear $\mathrm{poly}(|V|, |E|) T^{1-\gamma}$) regret under adversarial edge sabotage?
    2. **Part B (Statistical / Range Factor):** Even ignoring computational constraints, can the range factor $K$ in $K\sqrt{T\ln D}$ be improved by $\sqrt{K}$ to $\widetilde{O}(\sqrt{K T \ln D})$ under adversarial sabotage, matching Component Hedge (Koolen, Warmuth, & Kivinen 2010) in the unsabotaged setting?

---

## 2. Critical Prior-Art Finding: Kale, Lee, and Pál (NIPS 2016 / `arXiv:1509.03600`)

- **Satyen Kale, Chansoo Lee, and Dávid Pál (2016)**, *Hardness of Online Sleeping Combinatorial Optimization Problems*, *Advances in Neural Information Processing Systems (NIPS)* 29, pp. 2181–2189 (first posted on arXiv as `arXiv:1509.03600`, September 2015).
  - **What it proves:** Studies online combinatorial optimization in the adversarial sleeping setting under **per-action (specialist) regret** (precisely Eq. (1) of Koolen, Warmuth, & Adamskiy 2015). Proves a general reduction framework (Section 4, Theorem 1) showing that polynomial-time sublinear per-action regret algorithms for sleeping **Online Shortest Paths**, Minimum Spanning Tree, $k$-Subsets, $k$-Truncated Permutations, Minimum Cut, and Bipartite Matching are **at least as hard as distribution-free PAC learning of DNF expressions**.
  - **Direct impact on `FRL-833`:** Kale, Lee, and Pál's abstract explicitly states: *"The hardness result for the sleeping version of Online Shortest Paths solves an open problem presented at COLT 2015."*
  - **Audit consequence:**
    - `FRL-833/v1/question.json` omits Kale, Lee, and Pál (2016) from its `progress` list and asks primarily whether a collapsed $\mathrm{poly}(|V|, |E|)$-time algorithm exists for specialist regret or whether adversarial sabotage imposes a computational hardness barrier. **Part A did NOT remain open for 11 years**: the DNF-based computational hardness barrier for Online Sabotaged Shortest Path under specialist regret was already published in NIPS 2016 (`arXiv:1509.03600`, 3 months after COLT 2015).
    - **What Kale, Lee, and Pál (2016) did NOT resolve:** Kale, Lee, and Pál established **computational** hardness only. They did **not** resolve **Part B** — the unconditional information-theoretic question of whether a computationally unbounded learner can remove the $\sqrt{K}$ range factor to achieve $\widetilde{O}(\sqrt{K T \ln D})$ under adversarial sabotage. Nor did they provide a formal Lean 4 proof or the noisy $\Theta(\log n)$-parity / noisy decision-tree reductions on simple treewidth-$2$ series-parallel DAGs.

---

## 3. Core Cited Evidence in `question.json` and Contextual Literature

1. **Wouter M. Koolen, Manfred K. Warmuth, and Jyrki Kivinen (2010)**, *Hedging Structured Concepts*, COLT 2010, pp. 93–105; and **Jean-Yves Audibert, Sébastien Bubeck, and Gábor Lugosi (2013)**, *Regret in Online Combinatorial Optimization*, *Mathematics of Operations Research* 39(1), 2014 (`arXiv:1204.4710v2`, 2013, Theorem 4 & Section 3, pp. 11–13).
   - **Role:** Establish collapsed $\mathrm{poly}(|V|, |E|)$-time mirror-descent / Component Hedge algorithms in **unsabotaged** online combinatorial optimization achieving $O(\sqrt{K T \ln D})$ regret (eliminating the $\sqrt{K}$ range factor on path-like structures). Serves as the unsabotaged benchmark against which Part B proves an unconditional $\Theta(\sqrt{K})$ separation.

2. **Robert Kleinberg, Alexandru Niculescu-Mizil, and Yogeshwer Sharma (2010)**, *Regret Bounds for Sleeping Experts and Bandits*, *Machine Learning* 80(2–3):245–272 (COLT 2008); and **Varun Kanade and Thomas Steinke (2014)**, *Learning Hurdles for Sleeping Experts*, *ACM Transactions on Computation Theory* 6(3):11:1–11:16.
   - **Role:** Introduce ranking-based policy regret for sleeping experts and prove computational hardness (via agnostic learning of disjunctions) for that stronger regret notion. Explicitly excluded by the `boundary` clause of `question.json` because Koolen et al. (2015) asked whether weakening to specialist regret Eq. (1) restores tractability.

3. **Gergely Neu and Michal Valko (2014)**, *Online Combinatorial Optimization with Stochastic Decision Sets and Adversarial Losses*, NeurIPS/NIPS 27, pp. 2780–2788.
   - **Role:** Gives polynomial-time algorithms with $\widetilde{O}(\sqrt{K T \ln D})$ regret when edge/action availability is **i.i.d. stochastic** (and independent of adversarial losses). Explicitly excluded by `boundary` as not settling adversarial sabotage; our Proposition 4 formalizes the exact boundary showing why stage-wise independence + stationarity + independence from losses restores $O(|E|)$-time $\sqrt{\frac{1}{2} K T \ln D}$ regret, whereas violating cross-stage independence or loss independence triggers the barriers of Propositions 2–3 and Theorems 1–2.

4. **Amit Daniely and Shai Shalev-Shwartz (2016)**, *Complexity Theoretic Limitations on Learning DNF's*, COLT 2016, *PMLR* Vol. 49, pp. 815–830.
   - **Role:** Strengthens the complexity-theoretic implication of DNF hardness (Part A(A2)): distribution-free improper PAC learning of $\mathrm{poly}(n)$-size DNF formulas refutes the hardness of refuting random $k$-SAT / $k$-XOR formulas at sub-threshold clause density $n^{\varepsilon k}$ (for small $\varepsilon > 0$, e.g. $\varepsilon < 1/2$).

5. **Quan Nguyen and Nishant A. Mehta (2024)**, *Near-Optimal Per-Action Regret Bounds for Sleeping Bandits*, AISTATS 2024 (*PMLR* 238, Theorems 2 & 7, pp. 4–6); and **Francesco Orabona (2026)**, *Online Learning: A Modern Introduction Using Convex Optimization* (`arXiv:1912.13213v10`, Section 12.2 & Section 13.8).
   - **Role:** Refine per-action / specialist regret bounds and parameter-free reductions for unstructured sleeping experts and bandits, still scaling explicitly with $D$ coordinates rather than collapsing over graph edges.

6. **Foundational Reduction Primitives:** **Y. Freund, R. E. Schapire, Y. Singer, & M. K. Warmuth (1997)** (Specialist Hedge, STOC 1997); **L. G. Valiant (1984)** (DNF PAC learning); **O. Goldreich & L. A. Levin (1989)** and **E. Kushilevitz & Y. Mansour (1993)** (Fourier heavy-hitter recovery); **V. Feldman et al. (2006)** and **G. Valiant (2015)** (noisy $k$-parity / $k$-Sparse LPN hardness).

---

## 4. Literature Comparison Matrix

| Work | Part A (Collapsed Poly-Time Hardness, Specialist Regret) | Part B (Unconditional $\Omega(K\sqrt{T\ln D})$ Range-Factor Separation) | Structural Barriers & Dichotomy | Machine-Checked |
| --- | --- | --- | --- | --- |
| Koolen, Warmuth, & Kivinen (2010); Audibert et al. (2013) | Unsabotaged only | Unsabotaged upper bound $\sqrt{\frac{1}{2} K T \ln D}$ | — | No |
| Kleinberg et al. (2010); Kanade & Steinke (2014) | Ranking/policy regret only (stronger than Eq. (1)) | No | — | No |
| Neu & Valko (2014) | Positive under i.i.d. stochastic availability | No adversarial lower bound | Stochastic-availability positive regime | No |
| Koolen, Warmuth, & Adamskiy (COLT 2015) | Posed Part A open | Posed Part B open | Specialist Hedge $O(D)$ baseline $K\sqrt{\frac{1}{2} T \ln D}$ | No |
| **Kale, Lee, & Pál (NIPS 2016; `arXiv:1509.03600`)** | **Resolved via PAC learning DNF (prior art for Part A(A2))** | **Not addressed** | — | No |
| **This resolution (FRL-833 package)** | **Re-proves DNF on treewidth-$2$ $\widetilde{G}_n$ + new noisy $\Theta(\log n)$-parity & noisy decision-tree reductions** | **Novel: unconditional $\ge 0.0660 \cdot K\sqrt{T\ln D}$ on $G_{K, 2(m+1)}$ & simple treewidth-$2$ $\widetilde{G}_{K, 2(m+1)}$** | **1-round cross-ratio $-\eta$ (Prop. 2), $\ge T/4$ decoupled barrier (Prop. 3), Neu–Valko dichotomy (Prop. 4)** | **Yes (Lean 4.24.0, 18 targets)** |

---

## 5. Search Coverage and Editorial Attribution Scope

Targeted web and literature searches executed on `2026-12-25` across arXiv, NeurIPS/NIPS, COLT, PMLR, AISTATS, and JMLR identified **Satyen Kale, Chansoo Lee, and Dávid Pál (NIPS 2016, pp. 2181–2189; `arXiv:1509.03600`, September 2015)** as direct prior art resolving the **Part A computational-hardness question** of Koolen, Warmuth, and Adamskiy (COLT 2015) via reduction from PAC learning DNF expressions. Because the archived Edition 2026.36 record `questions/FRL-833/v1/question.json` is immutable and omitted Kale, Lee, and Pál (2016), this submission explicitly credits Kale, Lee, and Pál (NIPS 2016; `arXiv:1509.03600`) across all editorial documents for Part A's DNF-hardness barrier and makes clear that Part A did not remain open for 11 years.

By contrast, no prior publication resolving **Part B** — the unconditional information-theoretic $\Omega(K\sqrt{T\ln D})$ minimax lower bound (`C_0 > 0.0660`) proving that adversarial sabotage destroys the $\sqrt{K}$ range-factor improvement even for computationally unbounded learners on treewidth-$2$ series-parallel DAGs — was located. This submission's novel open-problem resolution therefore centers on **Part B** (open for 11 years), accompanied by our extended treewidth-$2$ reductions to noisy $\Theta(\log n)$-parities and noisy decision trees, Propositions 2–4 (1-round rank-$1$ barrier, decoupled linear regret, and the Neu–Valko dichotomy), and full 18-theorem Lean 4.24.0 kernel certification.
