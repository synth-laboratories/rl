# Literature & Novelty Audit — FRL-500 v1

**Audit date:** 2026-12-23  
**Frozen target:** FRL-500 v1 (*When does offline forward-KL learning leave the fast-rate regime?*)  
**Novelty disposition:** **No matching resolution located as of 2026-12-23** for the open complementary sample-size region $1 \le n < \eta^2 S \lfloor (A - 1)/2 \rfloor C^3$ or the uniform three-regime sharp minimax risk
$$
\mathcal{R}_n(S, A, \eta, C) = \widetilde{\Theta}\!\left(\min\!\left\{1,\; \sqrt{\frac{C S A}{n}},\; \frac{\eta S A C^2}{n}\right\}\right)
$$
over all integers $S \ge 1, A \ge 3, n \ge 1$ and reals $\eta \ge 4, C \ge 4$.

---

## 1. Parent Papers and Direct Prior Progress

### 1.1 Zhao, Ji, Zhao, and Gu (2026) — Origin of the open transition question
- **Citation:** Qingyue Zhao, Kaixuan Ji, Heyang Zhao, and Quanquan Gu (UCLA), *Fast Rates for Offline Contextual Bandits with Forward-KL Regularization under Single-Policy Concentrability*, [arXiv:2605.09214](https://arxiv.org/abs/2605.09214) (v1: 2026-05-09, [PDF p. 9](https://arxiv.org/pdf/2605.09214v1#page=9); v3: 2026-11-09, [PDF](https://arxiv.org/pdf/2605.09214v3); NeurIPS 2026 Spotlight).
- **Closest theorems and locators:**
  - *Theorem 3.2* (v3, p. 6): High-probability tabular upper bound $\widetilde{O}(\eta (C^*)^2 S A / \varepsilon)$ for their pessimistic algorithm (FKL-PCB) for sufficiently small target suboptimality $\varepsilon$.
  - *Theorem 4.1* (v3, p. 7) and *Appendix D.2, Theorem D.3* (v3, p. 18): Expected lower bound $\Omega(\eta S A / n)$ for even $A$, $n > \max\{16 S A, 4 \eta^2 S A\}$, and a **uniform** logging policy (constant coverage $C^* = O(1)$); plus a two-action ($A = 2$) expected lower bound $\Omega(\min\{\eta / n, 1 / \sqrt{n}\})$ under uniform logging for $n > 16$.
  - *Appendix E.4, Proposition E.3 and discussion* (v3, pp. 24–25), with *Section 4* (p. 7) and *Section 6 item (ii)* (p. 10): Proves simultaneous high-probability upper bounds $\widetilde{O}(\eta (C^*)^2 S A / n)$ and $\widetilde{O}(\sqrt{C^* S A / n})$, yielding an upper-bound crossover at $\eta \asymp \sqrt{n / ((C^*)^3 S A)}$ (equivalently $n \asymp \eta^2 (C^*)^3 S A$). Explicitly flags the gap between this general $C^*$-dependent crossover and their two-action uniform-logging lower bound.
- **Exact mismatch with FRL-500 v1:**
  - Does not establish the $C^2$ dependence in the fast-rate lower bound for general $C \ge 4$.
  - Does not establish the $C$-dependent slow-to-fast transition at $n \asymp \eta^2 C^3 S A$ for general $A \ge 3$ and $C \ge 4$.
  - Does not characterize the small-sample saturation regime $1 \le n \lesssim C S A$ uniformly over all $n \ge 1$.

### 1.2 Erol and Guo (Dec 2026) — Partial resolution in the large-$n$ regime
- **Citation:** Melihcan Erol and Chenghao Guo (MIT), *The Quadratic Price of Coverage in Forward KL Contextual Bandits*, [arXiv:2612.33664v1](https://arxiv.org/pdf/2612.33664v1) (2026-12-20; [abs](https://arxiv.org/abs/2612.33664); credits ChatGPT Astra with adapting earlier curvature arguments to contextual bandits and deriving appendix refinements).
- **Closest theorems and locators:**
  - *Theorem 1* (p. 4) and *Appendix B.C, Theorem B.3* (p. 16): For $S \ge 1$, $A \ge 3$, $\eta \ge 4$, $C \ge 4$, establishes the expected upper bound $\eta S A C^2 / [8(n + 1)]$ at all $n \ge 1$, and proves the matching expected lower bound $\eta S A C^2 / (32768 n)$ **under the explicit sample-size restriction** $n \ge \eta^2 S \lfloor (A - 1)/2 \rfloor C^3$.
- **Exact mismatch with FRL-500 v1:**
  - Explicitly leaves the complementary small and intermediate sample-size region $1 \le n < \eta^2 S \lfloor (A - 1)/2 \rfloor C^3$ **open** (this is the exact unknown region specified in FRL-500 v1).
  - Upper bound gives only the fast-rate branch $\eta S A C^2 / [8(n + 1)]$ (which diverges above $1$ and above $\sqrt{C S A / n}$ when $n < \eta^2 C^3 S A$), without the simultaneous $\sqrt{C S A / (2(n+1))}$ and $1$ bounds.
  - Technically, their coordinate-wise Assouad lower-bound argument decouples across action pairs by minimizing the forward-KL Bregman divergence over unconstrained per-pair masses, which shrinks to the harmonic mean $2 M_+ M_- / (M_+ + M_-) \approx 2 M_-$ when $2 \eta C \Delta \gg 1$ and loses the true $\Omega(\Delta)$ separation below $n \asymp \eta^2 C^3 S A$.

---

## 2. Closest Reverse-KL, $f$-Divergence, and Offline Bandit/RL Results

| Paper | Venue / ID | Closest theorem | Exact assumption / quantifier mismatch with FRL-500 v1 |
| --- | --- | --- | --- |
| Kaixuan Ji, Qiwei Di, Heyang Zhao, Qingyue Zhao, Quanquan Gu, *On the Optimal Sample Complexity of Offline Multi-Armed Bandits with KL Regularization* | [arXiv:2605.02141v2](https://arxiv.org/pdf/2605.02141v2) (2026-10-26) | Theorem 4.2 (p. 7), Theorems 5.1–5.2 & Remark 5.3 (p. 8) | Uses **reverse KL** $\mathrm{KL}(\pi \| b)$ rather than forward KL $\mathrm{KL}(b \| \pi)$. Sample complexity scales **linearly** in $C^*$ ($\widetilde{\Theta}(\eta S A C^* / \varepsilon)$ vs. forward KL's quadratic $C^2$), placing the fast-to-slow crossover at $n \asymp \eta^2 C^* S A$ instead of $n \asymp \eta^2 (C^*)^3 S A$, and imposes $C^* \le \exp(\eta / 4)$ or $C^* \le \exp(\eta / 2)$ in the lower bounds. |
| Qingyue Zhao, Kaixuan Ji, Heyang Zhao, Tong Zhang, Quanquan Gu, *Nearly Optimal Sample Complexity of Offline KL-Regularized Contextual Bandits under Single-Policy Concentrability* | [arXiv:2502.06051](https://arxiv.org/abs/2502.06051) (Feb 2025; rev. 2026) | Fast-rate upper & lower bounds for KL-PCB | **Reverse KL** ($\mathrm{KL}(\pi \| b)$) objective only; linear $C^*$ scaling; does not treat forward KL or its $C^2$ curvature / $\eta^2 C^3 S A$ crossover. |
| Chaoqi Wang, Yibo Jiang, Chenghao Yang, Han Liu, Yuxin Chen, *Beyond Reverse KL: Generalizing Direct Preference Optimization with Diverse Divergence Constraints* ($f$-DPO) | ICLR 2024, [arXiv:2309.16240](https://arxiv.org/abs/2309.16240) | KKT reward–policy bijection for $f$-divergences incl. forward KL | Formulates $f$-DPO and derives KKT optimality conditions for preference alignment; provides no tabular offline minimax risk characterization, single-policy coverage scaling, or fast-to-slow phase transition. |
| Wei Xiong, Hanze Dong, Chenlu Ye, Ziqi Wang, Han Zhong, Heng Ji, Nan Jiang, Tong Zhang, *Iterative Preference Learning from Human Feedback: Bridging Theory and Practice for RLHF under KL-Constraint* | ICML 2024, [arXiv:2312.11456](https://arxiv.org/abs/2312.11456) | Offline/online reverse-KL RLHF finite-sample bounds | Preference-feedback model with **reverse-KL** regularization; does not analyze forward-KL regularization, $C^2$ coverage penalty, or the three-regime tabular minimax rate. |
| Audrey Huang, Wenhao Zhan, Tengyang Xie, Jason D. Lee, Wen Sun, Akshay Krishnamurthy, Dylan J. Foster, *Correcting the Mythos of KL-Regularization: Direct Alignment without Overoptimization via Chi-Squared Preference Optimization* ($\chi$PO) | [arXiv:2407.13399](https://arxiv.org/abs/2407.13399) (2024) | Single-policy concentrability bounds for $\chi^2$-regularized alignment | Studies $\chi^2$-divergence and reverse-KL preference alignment (showing reverse KL fails to guarantee single-policy concentrability without pessimism); does not study forward-KL regularized contextual bandits or minimax sample-size transitions. |
| Banghua Zhu, Jiantao Jiao, Michael I. Jordan, *Principled Reinforcement Learning with Human Feedback from Pairwise or $K$-wise Comparisons* | ICML 2023, [PMLR v202](https://proceedings.mlr.press/v202/zhu23f.html) | Pessimistic MLE bounds for BTL/PL preference learning | Pairwise/$K$-wise preference feedback without forward-KL regularization in the objective; slow $O(1/\sqrt{n})$ rates. |
| Wenhao Zhan, Masatoshi Uehara, Nathan Kallus, Jason D. Lee, Wen Sun, *Provable Offline Preference-Based Reinforcement Learning* | ICLR 2024, [arXiv:2305.14816](https://arxiv.org/abs/2305.14816) | Pessimistic offline PbRL sample complexity | Unregularized / trajectory preference-based RL without forward-KL objective or fast-to-slow regularization crossover. |
| Paria Rashidinejad, Banghua Zhu, Cong Ma, Jiantao Jiao, Stuart Russell, *Bridging Offline Reinforcement Learning and Imitation Learning: A Tale of Pessimism* | NeurIPS 2021, [PDF](https://proceedings.neurips.cc/paper_files/paper/2021/file/60ce36723c17bbac504f2ef4c8a46995-Paper.pdf) | Theorems 1–2 (p. 5) | Unregularized offline bandits/MDPs ($\eta = \infty$); achieves $\widetilde{\Theta}(\sqrt{C^* S / n})$ slow rate (with $1/n$ only under near-expert $C^* \approx 1$), with no forward-KL penalty or $\eta$-dependent transition. |
| Tengyang Xie, Ching-An Cheng, Nan Jiang, Paul Mineiro, Alekh Agarwal, *Bellman-Consistent Pessimism for Offline Reinforcement Learning* | NeurIPS 2021 Oral, [arXiv:2106.06926](https://arxiv.org/abs/2106.06926) | Theorem 4.1 (Bellman-consistent pessimism) | Unregularized offline RL with general function approximation; no forward-KL regularization. |
| Gen Li, Laixi Shi, Yuxin Chen, Yuejie Chi, Yuting Wei, *Settling the Sample Complexity of Model-Based Offline Reinforcement Learning* | Annals of Statistics 2024, [arXiv:2204.05275](https://arxiv.org/abs/2204.05275) | Minimax-optimal unregularized tabular offline MDP rate | Unregularized tabular MDPs without burn-in cost; no forward-KL regularizer or $\eta$-controlled fast-to-slow crossover. |

---

## 3. Search Log (Executed 2026-12-23)

All searches below were executed via `search_web` on **2026-12-23** covering arXiv (through late December 2026), NeurIPS/ICML/ICLR/OpenReview proceedings, author metadata, and publicly indexed automated/formal proof records (Hexagon, MathAudit, We-Solve, FrontierRL).

| # | Date | Query | Scope / Domain | Key Findings |
| --- | --- | --- | --- | --- |
| 1 | 2026-12-23 | `"2605.09214" OR "Fast Rates for Offline Contextual Bandits with Forward-KL Regularization"` | Web / arXiv / NeurIPS | Confirmed arXiv:2605.09214 (v3, NeurIPS 2026 Spotlight) by Zhao, Ji, Zhao, Gu; no v4 or later resolution indexed. |
| 2 | 2026-12-23 | `"2612.33664" OR "The Quadratic Price of Coverage in Forward KL Contextual Bandits" Erol Guo` | Web / arXiv | Confirmed arXiv:2612.33664v1 (Dec 20, 2026) by Melihcan Erol & Chenghao Guo (MIT); resolves $\Theta(\eta S A C^2/n)$ only in the large-$n$ regime. |
| 3 | 2026-12-23 | `"2605.02141" OR "On the Optimal Sample Complexity of Offline Multi-Armed Bandits with KL Regularization"` | Web / arXiv / OpenReview | Confirmed arXiv:2605.02141v2 by Ji, Di, Zhao, Zhao, Gu; reverse-KL linear-$C^*$ rates only. |
| 4 | 2026-12-23 | `"forward KL" OR "forward-KL" "contextual bandits" offline minimax rate "fast rate" OR "slow rate" 2025 OR 2026` | Web / arXiv / NeurIPS | Returned Zhao et al. (2605.09214); no paper characterizing the small/intermediate-$n$ forward-KL transition. |
| 5 | 2026-12-23 | `"2612.33664" "open" OR "smaller sample sizes" OR "Theorem 1" OR "B.3" Erol Guo` | Web | No follow-up or erratum indexed; returned unrelated biostatistics results. |
| 6 | 2026-12-23 | `"2605.09214" "Proposition E.3" OR "Appendix E.4" OR "transition" OR "slow rate" Zhao Ji Gu` | Web / arXiv | Confirmed Appendix E.4 / Proposition E.3 in 2605.09214; no citing paper resolving the open transition. |
| 7 | 2026-12-23 | `("Xiong" OR "Zhu" OR "Zhan" OR "Rashidinejad" OR "Xie" OR "Li") "offline" ("KL regularization" OR "KL-regularized") ("contextual bandit" OR "RLHF") "minimax" "fast rate" OR "1/n"` | Web / arXiv / PMLR | Confirmed Rashidinejad et al. (2021), Xie et al. (2021), Xiong et al. (ICML 2024), and Zhao et al. (2502.06051); none treat forward-KL coverage crossover. |
| 8 | 2026-12-23 | `"2612.33664" OR "Quadratic Price of Coverage" Erol Guo` | `arxiv.org` | Confirmed arXiv:2612.33664v1 only (no v2 or citing arXiv preprint). |
| 9 | 2026-12-23 | `"forward KL" "contextual bandits" offline "single-policy" OR "concentrability" OR "minimax" 2026` | `arxiv.org` | Returned arXiv:2605.09214; no other 2026 arXiv preprint resolving the forward-KL transition. |
| 10 | 2026-12-23 | `("Zhu Jiao Jordan" "Principled Reinforcement Learning with Human Feedback") OR ("Zhan Uehara" "Offline Preference-Based") OR ("Li Shi Chen Chi Wei" "Settling the Sample Complexity") KL regularization` | Web / arXiv / PMLR | Verified Zhu–Jiao–Jordan (ICML 2023), Zhan–Uehara et al. (ICLR 2024), Li–Shi–Chen–Chi–Wei (AoS 2024); all differ in objective/divergence. |
| 11 | 2026-12-23 | `"FRL-500" OR ("Melihcan Erol" "Chenghao Guo" "forward KL") OR ("Qingyue Zhao" "Quanquan Gu" "forward-KL")` | Web | No public solution or formalization for FRL-500 located; only the two source preprints and unrelated industrial/regulatory acronyms. |
| 12 | 2026-12-23 | `"2605.09214" citing OR "v4" OR "v3" "forward-KL" "Zhao" "Gu"` | Web / arXiv | Confirmed v3 is the latest indexed version of 2605.09214. |
| 13 | 2026-12-23 | `"2612.33664" "v2" OR "v1" "Melihcan Erol" "Chenghao Guo"` | Web / arXiv | Confirmed v1 (Dec 20, 2026) is the latest indexed version of 2612.33664. |
| 14 | 2026-12-23 | `"forward KL" OR "forward-KL" "fast rate" "slow rate" "phase transition" OR "crossover" OR "concentrability" bandit OR RLHF 2025 OR 2026` | Web / arXiv | Returned Zhao et al. (2605.09214) only; no matching transition proof located. |
| 15 | 2026-12-23 | `("Hexagon" OR "MathAudit" OR "We-Solve" OR "FrontierRL") ("forward KL" OR "forward-KL" OR "2605.09214" OR "2612.33664")` | Web | No public AI-proof or formal-proof resolution indexed on Hexagon, MathAudit, We-Solve, or FrontierRL. |
| 16 | 2026-12-23 | `"forward-KL" OR "forward KL" "f-DPO" OR "f-divergence" "sample complexity" "offline" "bandits" OR "RLHF" 2024 OR 2025 OR 2026` | Web / arXiv / ICML / OpenReview | Confirmed $f$-divergence alignment & single-policy concentrability literature; none resolves tabular forward-KL minimax risk for $n < \eta^2 C^3 S A$. |
| 17 | 2026-12-23 | `"Quadratic Price of Coverage" OR "2612.33664" "smaller sample" OR "transition" OR "slow rate" OR "open"` | Web / arXiv | Confirmed Erol–Guo's exact threshold $n \ge \eta^2 S \lfloor (A - 1)/2 \rfloor C^3$ for $\Theta(\eta S A C^2 / n)$. |
| 18 | 2026-12-23 | `"Zhao" "Ji" "Gu" "Nearly Optimal Sample Complexity of Offline KL-Regularized Contextual Bandits" 2025 OR 2026` | Web / arXiv / OpenReview | Confirmed arXiv:2502.06051 (reverse-KL KL-PCB paper). |
| 19 | 2026-12-23 | `"Correcting the Mythos of KL-Regularization" OR "f-divergence" "single-policy concentrability" "offline" "fast rate" 2025 OR 2026` | Web / arXiv | Confirmed Huang et al. ($\chi$PO, arXiv:2407.13399); $\chi^2$ / reverse-KL focus. |
| 20 | 2026-12-23 | `"Melihcan Erol" OR "Chenghao Guo" "contextual bandits" OR "forward KL" 2026` | Web / arXiv | Confirmed Dec 20, 2026 release of arXiv:2612.33664v1; no second preprint or revision. |
| 21 | 2026-12-23 | `"Bellman-consistent pessimism" "Xie" "Cheng" "Jiang" "Mineiro" "Agarwal" offline RL` | Web / arXiv | Confirmed Xie et al. (NeurIPS 2021 Oral, arXiv:2106.06926); unregularized offline RL. |
| 22 | 2026-12-23 | `"Beyond Reverse KL" "Wang" "f-DPO" OR "forward KL" "offline" "bandits" minimax 2024 OR 2025 OR 2026` | Web / arXiv / NeurIPS | Confirmed Wang et al. ($f$-DPO, ICLR 2024, arXiv:2309.16240) and Zhao et al. (NeurIPS 2026 Spotlight). |
| 23 | 2026-12-23 | `"Beyond Reverse KL" "arXiv" "Wang" "f-DPO" AND "Iterative Preference Learning from Human Feedback" "arXiv" "Xiong"` | Web / arXiv | Verified exact arXiv IDs `2309.16240` and `2312.11456`. |
| 24 | 2026-12-23 | `"Correcting the Mythos of KL-Regularization" "arXiv" AND "Settling the Sample Complexity of Model-Based Offline" "arXiv"` | Web / arXiv | Verified exact arXiv IDs `2407.13399` and `2204.05275`. |

---

## 4. Limitations and Attribution Notice

- **Search coverage limits:** Our web audit through **2026-12-23** relies on publicly indexed repositories (arXiv, OpenReview, proceedings, GitHub, AI-proof registries). Because `arXiv:2612.33664v1` appeared on 2026-12-20, very recent unindexed follow-up preprints, private working drafts, or non-public correspondence within the three-day window could escape indexing. Direct full-PDF inspection of third-party paywalled/unarchived venues was not performed beyond verified arXiv/catalogue metadata.
- **Credit & priority:** Our proof builds directly on the forward-KL Bregman geometry and capped water-filling framework of Zhao, Ji, Zhao, and Gu (2026) and Erol and Guo (2026), resolving their explicitly open small- and intermediate-sample region $1 \le n < \eta^2 S \lfloor (A - 1)/2 \rfloor C^3$ via a global-simplex Bayes-posterior reduction and dual-monotonicity argument. Independent priority confirmation and human technical peer review remain pending.
