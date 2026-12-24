# Literature and Novelty Audit: FRL-468 v1

**Audit date:** 2026-12-22
**Target question:** [FRL-468 v1](../../../../FrontierRL-public/questions/FRL-468/v1/question.json) — *Can KL-UCB-Switch violate the usual finite-time UCB regret bound?*
**Disposition:** **No matching prior resolution located as of 2026-12-22.** The closest prior adverse result is Lattimore's Gaussian MOSS counterexample (JMLR 2018; Lattimore & Szepesvári 2020), which concerns pure MOSS on unbounded Gaussian rewards rather than the bounded-$[0,1]$ `KL-UCB-Switch` policy with its empirical-$K_{\inf}$ branch. Direct full-text PDF inspection of several 2024–2026 papers was bounded by search-index access, so independent human priority review remains outstanding.

---

## 1. Source Conjecture and Subsequent Revisions

### Parent source (where the conjecture is posed)
- **Hao Qin, Kwang-Sung Jun, and Chicheng Zhang (2023).** *Kullback-Leibler Maillard Sampling for Multi-armed Bandits with Bounded Rewards.* NeurIPS 2023 (Vol. 36), pp. 1–13 ([proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2023/file/bdebb4549d5a79501bc151411abdb6d7-Paper-Conference.pdf#page=3); preprint [arXiv:2304.14989](https://arxiv.org/abs/2304.14989), versions v1 [2023-04-28], v2 [2023-07-26], v3 [2024-02-06], v4 [2024-04-11]).
- **Locator:** Table 1 (p. 3, double-star footnote `**` next to KL-UCB-Switch: *"We conjecture that the algorithm is not sub-UCB"*), p. 4 under *Sub-UCB*, and Section 3 on p. 5.
- **Status in later versions:** Versions v3 and v4 (February–April 2024) incorporate camera-ready updates for NeurIPS 2023; we located no update resolving the double-star conjecture for KL-UCB-Switch.

### Author follow-up (2025–2026)
- **Hao Qin, Kwang-Sung Jun, and Chicheng Zhang (2026).** *Achieving Adaptivity and Optimality for Multi-armed Bandits using Exponential-Kullback Leibler Maillard Sampling.* Transactions on Machine Learning Research (TMLR) 2026 ([arXiv:2502.14379](https://arxiv.org/abs/2502.14379)).
- **Scope and mismatch:** Extends Maillard Sampling to one-parameter exponential distribution (OPED) families (`Exp-KL-MS`), achieving asymptotic optimality, minimax optimality up to $\sqrt{\ln K}$, sub-UCB, and variance-adaptive bounds, benchmarked against parametric exponential-family policies such as `KL-UCB++`. It does not construct a counterexample or proof resolving the non-parametric bounded-$[0, 1]$ `KL-UCB-Switch` sub-UCB conjecture.

---

## 2. Parent Algorithm Paper and Its Guarantees

- **Aurélien Garivier, Hédi Hadiji, Pierre Ménard, and Gilles Stoltz (2022).** *KL-UCB-Switch: Optimal Regret Bounds for Stochastic Bandits from Both a Distribution-Dependent and a Distribution-Free Viewpoints.* Journal of Machine Learning Research 23(179):1–66, 2022 ([JMLR PDF](https://jmlr.org/papers/volume23/20-717/20-717.pdf#page=9); preprint [arXiv:1805.05071](https://arxiv.org/abs/1805.05071) / HAL `hal-01785705`).
- **Closest theorems:**
  - **Theorem 1 (p. 9):** Fixed-horizon KL-UCB-Switch achieves distribution-free minimax regret $R_T(\nu) \le K - 1 + 23\sqrt{KT}$ uniformly over all reward laws on $[0, 1]$.
  - **Theorem 2 (p. 9):** For a *fixed* instance $\nu$ with interior optimal mean, $\mathbb{E}_\nu[N_a(T)] \le (\log T - \log\log T)/K_{\inf}(\nu_a, \mu^*) + O(1)$ for sufficiently large $T$ depending on $\nu$.
- **Exact mismatch with FRL-468:** Theorem 1 gives a $O(\sqrt{KT})$ minimax bound (which exceeds $\sum_{a:\Delta_a>0} (\log T)/\Delta_a$ on instances with $T = K^3$ and gaps $\Delta_2 = \Theta(1/K)$, $\Delta_a = \Theta(1)$ for $a \ge 3$, where $\sqrt{KT} = K^2$ vs. benchmark $\Theta(K\log K)$). Theorem 2 holds only asymptotically as $T \to \infty$ for a *fixed* $(K, \nu)$ and includes instance-dependent $O(1)$ and threshold terms, whereas FRL-468 tests the *uniform* finite-time sub-UCB ratio when $K$ and $\nu$ may vary jointly with $T$.
- **Related coauthor follow-up:** Hédi Hadiji and Gilles Stoltz, *Adaptation to the Range in $K$-Armed Bandits*, JMLR 24 (2023), studies unknown reward-support ranges $[m, M]$, a separate problem.

---

## 3. Closest Prior Adverse Results and Adjacent Literature

### Lattimore's MOSS counterexample (closest prior result)
- **Tor Lattimore (2018).** *Refining the Confidence Level for Optimistic Bandit Strategies.* JMLR 19(20):1–32, 2018 ([JMLR PDF](https://jmlr.org/papers/volume19/17-513/17-513.pdf#page=8); earlier preprint [arXiv:1510.00757](https://arxiv.org/abs/1510.00757)). Section 3 (*The failure of MOSS*, p. 8).
- **Tor Lattimore and Csaba Szepesvári (2020).** *Bandit Algorithms*, Cambridge University Press, Chapter 9, Note 2 (p. 120).
- **What is established:** For pure **MOSS** (Audibert & Bubeck, 2009) on a $K$-arm unit-variance Gaussian bandit with horizon $T = K^3$ (one optimal arm, one near-optimal arm at gap $\Theta(1/K)$, and $K - 2$ arms at gap $\Theta(1)$), MOSS is reported to incur regret $\Omega(K^2)$ while the sub-UCB benchmark is $O(K\log K)$, showing MOSS is not sub-UCB.
- **Exact mismatch with FRL-468:**
  1. *Different policy:* Lattimore analyzes pure MOSS (which uses the MOSS confidence term at all pull counts $n \ge 1$), whereas KL-UCB-Switch uses the non-parametric empirical-$K_{\inf}$ KL-UCB index whenever $n \le \lfloor (T/K)^{1/5} \rfloor$ and switches to MOSS only for $n > \lfloor (T/K)^{1/5} \rfloor$. As noted in `FRL-468-E3`, the switch alters the index at small counts, so arm 2 can still lie in the $K_{\inf}$ branch when arm 1 reaches $n_0 = K^2 = T/K$; closing the argument requires proving $U_2 \ge m_2$ across *both* branches, including the strict-mean definition of $K_{\inf}$ in the KL-UCB branch.
  2. *Different reward domain:* Lattimore uses unbounded unit-variance Gaussian arms, whereas FRL-468 requires Borel probability laws supported on $[0, 1]$ with exact empirical-$K_{\inf}$ divergence and MOSS factor $\sqrt{h/2}$.
  3. *Proof completeness:* Our resolution proves a fully non-asymptotic, explicit lower bound $R_{K^3}(\nu^{(K)}) / \sum_{a:\Delta_a>0} (\log T)/\Delta_a > K / (768 \log K) > \sqrt{K} / 1536$ for every even $K \ge 4$, directly for bounded $[0, 1]$ laws and the exact KL-UCB-Switch policy (including deterministic smallest-label tie-breaking), and machine-checks every step in Lean 4.
- **Conceptual relationship:** Our proof transparently builds on the same underlying $T = K^3$, $n_0 = K^2 = T/K$ confidence-collapse mechanism that Lattimore identified for MOSS, demonstrating rigorously that KL-UCB-Switch's $K_{\inf}$ prefix at $n \le \lfloor (T/K)^{1/5} \rfloor$ does not prevent the $\Omega(K / \log K)$ violation of the sub-UCB ratio. We make no claim to inventing the MOSS $T = K^3$ failure geometry.

### Statistical instability of KL-UCB-Switch (2025)
- **Samya Praharaj and Koulik Khamaru (2025).** *On Instability of Minimax Optimal Optimism-Based Bandit Algorithms.* Preprint [arXiv:2511.18750](https://arxiv.org/abs/2511.18750) (November 2025).
- **What is established:** Establishes general structural conditions under which minimax-optimal optimism-based policies violate the **Lai–Wei stability condition** (so adaptive sample means fail to satisfy a Central Limit Theorem). Explicitly lists `KL-UCB-SWITCH`, `Anytime KL-UCB-SWITCH`, `MOSS`, `ADA-UCB`, `OC-UCB`, `KL-MOSS`, and `KL-UCB++` as unstable.
- **Exact mismatch with FRL-468:** Statistical instability (non-normality of sample means) is distinct from violating the uniform finite-time sub-UCB regret bound. In particular, Lattimore's `ADA-UCB` satisfies the sub-UCB regret bound yet is also proven Lai–Wei unstable in Praharaj & Khamaru (2025). Thus arXiv:2511.18750 does not prove a regret lower bound or settle FRL-468.

### Other related bandit works (2017–2024)
- **Pierre Ménard and Aurélien Garivier (2017).** *A minimax and asymptotically optimal algorithm for stochastic bandits.* ALT 2017 ([arXiv:1705.00442](https://arxiv.org/abs/1705.00442)). Introduces `kl-UCB++` for 1-parameter exponential families; separate policy and reward class, and likewise has no sub-UCB upper bound.
- **Jie Bian and Kwang-Sung Jun (2022).** *Maillard Sampling: Boltzmann Exploration Done Optimally.* AISTATS 2022 ([PMLR 151](https://proceedings.mlr.press/v151/bian22a.html); [arXiv:2105.13426](https://arxiv.org/abs/2105.13426)). Formalizes the sub-UCB criterion following Lattimore (2018), proves Maillard Sampling is sub-UCB, and notes MOSS fails sub-UCB; does not analyze `KL-UCB-Switch`.
- **Tianyuan Jin, Pan Xu, Jieming Shi, Xiaokui Xiao, and Quanquan Gu (2021)** (`MOTS`, ICML 2021) and **Tianyuan Jin, Pan Xu, Xiaokui Xiao, and Anima Anandkumar (2022)** (`ExpTS` / `ExpTS+`, NeurIPS 2022, [arXiv:2202.08949](https://arxiv.org/abs/2202.08949)). Study minimax- and asymptotically-optimal Thompson Sampling variants; neither proves a sub-UCB failure theorem for `KL-UCB-Switch`.

### Public formal-proof and AI-solution registries
- Searches targeting Lean 4 repositories, We-Solve, MathAudit, Hexagon, and `frontierrltheory.com` / `FRL-468` located no prior formalization or published resolution of FRL-468 as of 2026-12-22.

---

## 4. Search Log (2026-12-22)

All queries were executed on **2026-12-22** via `search_web`:

| # | Query | Key sources / leads inspected | Outcome |
|---:|---|---|---|
| 1 | `"KL-UCB-Switch" "sub-UCB"` | Garivier et al. (JMLR 2022 / arXiv:1805.05071), Qin et al. (NeurIPS 2023), Bian & Jun (PMLR 2022) | Confirms sub-UCB criterion and notes MOSS/switch strategies suspected to fail; no proof for KL-UCB-Switch. |
| 2 | `"Kullback-Leibler Maillard Sampling for Multi-armed Bandits with Bounded Rewards" "KL-UCB-Switch"` | NeurIPS 2023 / arXiv:2304.14989; JMLR 2022 | Confirms relationship between KL-MS and KL-UCB-Switch. |
| 3 | `"KL-UCB-Switch" "Lattimore" OR "failure of MOSS" OR "conjecture"` | Lattimore (JMLR 2018), Praharaj & Khamaru (arXiv:2511.18750) | Surfaces Praharaj & Khamaru (Nov 2025) on Lai–Wei instability; no sub-UCB proof for KL-UCB-Switch. |
| 4 | `"Kullback-Leibler Maillard Sampling" Qin Jun Zhang arXiv OR citing OR 2024 OR 2025 OR 2026` | arXiv:2304.14989 (NeurIPS 2023); arXiv:2502.14379 (TMLR 2026) | Surfaces author follow-up `Exp-KL-MS` (TMLR 2026). |
| 5 | `"KL-UCB-Switch" 2024 OR 2025 OR 2026 regret bound` | JMLR 2022 / arXiv:1805.05071 | Only Garivier et al.'s bi-optimality bounds; no new sub-UCB lower bound located. |
| 6 | `"KL-UCB-Switch" Lean OR formal OR "We-Solve" OR "MathAudit" OR "Hexagon"` | GitHub / arXiv / JMLR | No prior Lean formalization or AI registry claim for KL-UCB-Switch. |
| 7 | `"2502.14379" "KL-UCB-Switch" OR "Sub-UCB" OR "conjecture"` (and domain `arxiv.org`) | arXiv:2502.14379 (Qin, Jun, Zhang, TMLR 2026) | Covers OPED families (`Exp-KL-MS`, `KL-UCB++`); does not resolve bounded KL-UCB-Switch conjecture. |
| 8 | `"2304.14989" "KL-UCB-Switch" "Sub-UCB" "conjecture" OR "Table 1"` (and verbatim query on double-star footnote) | arXiv:2304.14989 / author web page | Verifies Table 1 `**` footnote: *"We conjecture that the algorithm is not sub-UCB."* |
| 9 | `"Praharaj" "Khamaru" "KL-UCB-Switch" OR "KL-UCB-SWITCH"` (and query on main theorems of `2511.18750`) | arXiv:2511.18750 (Nov 2025) | Confirms theorem proves Lai–Wei statistical instability (failure of CLT), not a sub-UCB regret lower bound. |
| 10 | `"failure of MOSS" Lattimore "Refining the Confidence Level" "K^3" OR "K^2"` + `"Bandit Algorithms" "Chapter 9" "MOSS" "K^3"` | Lattimore (JMLR 2018 §3); Lattimore & Szepesvári (2020, Ch. 9 Note 2, p. 120) | Confirms Gaussian MOSS example ($T = K^3$, $\Omega(K^2)$ vs. $O(K\log K)$); distinct policy and reward model. |
| 11 | `"KL-UCB-Switch" "not sub-UCB" OR "fail to be sub-UCB" OR "violates sub-UCB"` + `"Theorem" OR "Proposition"` | arXiv, JMLR, PMLR, OpenReview | No published theorem or proof establishing sub-UCB failure for KL-UCB-Switch. |
| 12 | `"2304.14989" versions history v2 v3 v4 2024 2025 "KL-UCB-Switch"` | arXiv:2304.14989 version log | Confirms v1 (2023-04-28) through v4 (2024-04-11, NeurIPS 2023 camera-ready); conjecture unchanged. |
| 13 | `"Hao Qin" "Kwang-Sung Jun" "Chicheng Zhang" 2024 OR 2025 OR 2026 bandits` | Author publications | Lists TMLR 2026 (`Exp-KL-MS`) and contextual partial monitoring; no resolution of FRL-468. |
| 14 | `"Hédi Hadiji" OR "Gilles Stoltz" OR "Pierre Ménard" "KL-UCB-Switch" OR "sub-UCB" 2023 OR 2024 OR 2025 OR 2026` | JMLR 2022, JMLR 2023 (range adaptation) | No follow-up resolving sub-UCB for KL-UCB-Switch. |
| 15 | `"ExpTS" OR "ExpTS+" "sub-UCB" "MOSS" "KL-UCB-Switch" OR "KL-UCB++"` & `"Bian" "Jun" "2022" "sub-UCB"` | Jin et al. (2021, 2022); Bian & Jun (AISTATS 2022) | Different algorithms/families; no resolution of KL-UCB-Switch. |
| 16 | `"frontierrltheory.com" "FRL-468" OR "frl-468"` | Public search index | No external public claim indexed. |

---

## 5. Coverage Limitations and Priority Notice

- Indexed web searches were performed through **2026-12-22** across arXiv, JMLR, NeurIPS, PMLR, OpenReview, HAL, author pages, and public formal-proof indexes.
- Direct byte-level inspection of the full PDF texts of `arXiv:2304.14989v4`, `arXiv:2502.14379`, and `arXiv:2511.18750` was not performed (summaries and metadata were checked via search results alongside the archived metadata in `question.json`). Unindexed preprints, workshop notes, thesis chapters, and private correspondence can escape web searches.
- Accordingly, while no prior proof resolving FRL-468 was located as of 2026-12-22, independent human literature verification and priority confirmation remain outstanding.
