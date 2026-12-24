# Literature and Novelty Audit · FRL-559

- **Audit date:** 2026-12-23
- **Question:** FRL-559 v1 (*"Can a bandit ration feedback slots without knowing the horizon or delays?"*, Edition 2026.21)
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related 2025–2026 Literature

### Primary Source (`delaycapacity`)
- **Alexander Ryabchenko, Idan Attias, and Daniel M. Roy (2025).** *Capacity-Constrained Online Learning with Delays: Scheduling Frameworks and Regret Trade-offs.* arXiv:2503.19856v1 (2025-03-25), arXiv:2503.19856v2 (2025-06-26); published in *Proceedings of the 38th Annual Conference on Learning Theory (COLT 2025)*, PMLR 291:4973–5014 (`https://arxiv.org/abs/2503.19856`, `https://proceedings.mlr.press/v291/ryabchenko25a.html`).
- **Closest theorems and exact mismatch:**
  - *Section 6 (Discussion and Future Work, p. 15 of v1)* leaves open removing advance knowledge of horizon and delay parameters in the non-clairvoyant, non-preemptive capacity-constrained regime.
  - *Theorem H.1 and Corollary H.2 (pp. 39–40 of v2; Corollary 33, p. 39 of COLT 2025 proceedings)* establish the upper bound $4[T(D + T)K / C]^{1/3} + 2\sqrt{(D + T)\log K}$ for $C \le (D + T)/\sqrt{TK}$ in the non-clairvoyant, non-preemptive bandit protocol, **explicitly using known $T$ and $D$** to tune the admission probability $q(T, D) = (C^2 T K / (D + T)^2)^{1/3}$.
  - *Corollary H.3 (pp. 40–41 of v2)* replaces known $(T, D)$ with a batching scheduler using an advance upper bound $d_{\max}$ on the largest delay, assumes $C \ge 2$, and incurs a regret term scaling with $d_{\max}$ (which is trivial on our hard instances where $d_{\max} = T$).
  - The lower bounds in `delaycapacity` address clairvoyant and/or preemptive models with known $T$ (and fixed-delay minimax rates $\Theta(\sqrt{TK(1 + d/C) + Td\log K})$); they do **not** prove an impossibility result for unknown $(T, D)$ under non-clairvoyant, non-preemptive tracking.

### Direct 2026 Capacity-Constrained Follow-Up Papers

1. **Alexander Ryabchenko, Idan Attias, and Daniel M. Roy (2026).** *Capacity-Constrained Online Convex Optimization with Delayed Feedback.* arXiv:2606.11711v2 (2026-11-09); accepted at NeurIPS 2026 (`https://arxiv.org/abs/2606.11711`).
   - **Closest results:** Remark 4.2 (p. 8) and Appendices F–G (pp. 24–25) treat adaptive capacity-constrained delayed OCO and bandit OCO.
   - **Exact mismatch:** Adopts a **semi-clairvoyant** model in which delay expirations (completion notices) of **untracked** rounds are observed online, and allows clearing pending rounds on epoch restarts; the non-evicting variant requires an advance peak-backlog bound $\sigma_{\max}$ or current delay. All three relaxations are explicitly barred by FRL-559's boundary rules.

2. **Anling Xiang, Yuwen Yang, and Yang Shen (2026).** *Beyond Peak Backlog: Conditional Energy and Temporal Geometry in Capacity-Constrained Delayed Bandit Optimization.* arXiv:2608.16216v1 (2026-08-17) (`https://arxiv.org/abs/2608.16216`).
   - **Closest results:** Algorithm 1 and Theorem 6 (p. 6, with protocol on p. 3) give an adaptive bandit convex optimization bound for unknown total delay under $C \ge \ln T + 1$; the paper also constructs a continuous hard family mapping tracking capacity into a zeroth-order query budget ("capacity-starvation lower endpoint").
   - **Exact mismatch:** The upper bound requires known horizon $T$, assumes $C \ge \ln T + 1$, uses a semi-clairvoyant clock observing all releases, and allows clearing pending rounds via restart factor $E_C$. The lower bound is a continuous zeroth-order capacity-starvation endpoint for bandit convex optimization, not an unknown-$(T, D)$ slot-clogging impossibility for finite-arm non-clairvoyant non-preemptive bandits.

3. **Bowen Wang and Osvaldo Simeone (2026).** *Capacity-Constrained Delayed Feedback for Online Conformal Risk Control.* arXiv:2611.17059 (Nov 2026) (`https://arxiv.org/abs/2611.17059`).
   - **Closest results:** Capacity-Aware Online Conformal Risk Control (CA-OCRC) with randomized proxy-delay tracking and inverse probability weighting.
   - **Exact mismatch:** Studies online conformal risk control (long-term coverage/risk bounds) rather than adversarial bandit regret, and relies on randomized proxy delays that drop/preempt tracking upon proxy expiration rather than non-preemptive slot commitment.

4. **Other 2026 papers by the source authors (checked for cross-resolution):**
   - Ryabchenko, Attias, and Roy (2026), *A Reduction from Delayed to Immediate Feedback for Online Convex Optimization with Improved Guarantees*, arXiv:2602.02634 (NeurIPS 2026): unconstrained tracking capacity ($C = \infty$).
   - Esposito, Jacobsen, Qiu, Ryabchenko, and Zhang (Nov 2026), *Optimal Learning in Games with Arbitrary Delays: Best-of-Both-Worlds for Self-Play and Adversarial Opponents*: unconstrained capacity ($C = \infty$), game-theoretic self-play.
   - Ryabchenko and Mou (ICML 2026), *Reinforcement Learning with Action-Triggered Observations*: action-triggered partial-observability RL (ATST-MDPs), unrelated model.

### Classical Delayed Bandits and Online Scheduling Literature

- **Unconstrained delayed adversarial bandits:** Zimmert and Seldin (AISTATS 2020, PMLR 108:3285–3294, *An Optimal Algorithm for Adversarial Bandits with Arbitrary Delays*, Theorems 1–2), Thune, Cesa-Bianchi, and Seldin (NeurIPS 2019, *Nonstochastic Multiarmed Bandits with Unrestricted Delays*), and Masoudian, Zimmert, and Seldin (2022/2024, *A Best-of-Both-Worlds Algorithm for Bandits with Delayed Feedback*). All operate with unlimited tracking capacity ($C = \infty$), where every round's feedback eventually arrives without clogging.
- **Bounded-memory / composite anonymous delayed bandits:** Studies in which a round's loss is spread across bounded consecutive rounds and aggregated anonymously (e.g., $\widetilde\Theta(T^{2/3})$ policy regret). Different feedback model with no slot-admission decision or hard tracking cap $C$.
- **Classical online interval scheduling and call admission:** Lipton and Tomkins (SODA 1994, *Online Interval Scheduling*) and Canetti and Irani (STOC 1995 / SICOMP 1998, *Bounding the Power of Preemption in Randomized Scheduling*) prove randomized competitive-ratio lower bounds (e.g., $\Omega(\log \Delta)$ against aspect ratio $\Delta$) for non-preemptive and preemptive interval admission. Although conceptually adjacent in exploiting multi-scale interval lengths to defeat online commitment, those models are **clairvoyant** (interval length is revealed upon arrival) and evaluate competitive ratio of accepted job weight rather than adversarial bandit regret under non-clairvoyant non-preemptive slot clogging with unknown $(T, D)$.

### Public Automated/Formal Proof Registries
- Targeted web queries across arXiv, OpenReview, GitHub, and public AI-proof registries (Hexagon, We-Solve, MathAudit) located no prior published proof, disproof, or Lean formalization of FRL-559.

---

## 2. Search Log (2026-12-23)

All queries below were executed on 2026-12-23 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Capacity-Constrained Online Learning with Delays" Ryabchenko Attias Roy 2503.19856` | Confirmed arXiv:2503.19856 and COLT 2025 (PMLR 291:4973–5014). |
| 2 | `"2503.19856" cited OR citing OR "Ryabchenko" "capacity-constrained" 2025 2026` | Returned primary arXiv record; no citing disproof found. |
| 3 | `"Capacity-Constrained Online Convex Optimization with Delayed Feedback" 2606.11711` | Confirmed NeurIPS 2026 acceptance; semi-clairvoyant model. |
| 4 | `"Beyond Peak Backlog: Conditional Energy and Temporal Geometry" 2608.16216` | Confirmed arXiv:2608.16216; semi-clairvoyant BCO with $C \ge \ln T + 1$ and continuous lower endpoint. |
| 5 | `"Alexander Ryabchenko" "Idan Attias" delays OR capacity 2025 2026` | Confirmed COLT 2025 and 2026 OCO papers; no non-clairvoyant disproof. |
| 6 | `"2503.19856" "non-clairvoyant" OR "non-preemptive" OR "unknown" "horizon" OR "Corollary H.2" OR "Corollary 33"` | Confirmed Appendix H covers non-clairvoyant non-preemptive delay scheduling. |
| 7 | `"2608.16216" "lower bound" OR "capacity-starvation" OR "non-clairvoyant" OR "finite-arm" OR "unknown horizon"` | Verified lower bound is a continuous zeroth-order capacity-starvation endpoint, not finite-arm unknown-$(T, D)$ disproof. |
| 8 | `"2606.11711" "non-clairvoyant" OR "unknown" "delay" OR "lower bound" OR "OpenReview"` | Confirmed semi-clairvoyant online expiration observation model. |
| 9 | `"capacity-constrained" "delayed feedback" "lower bound" bandit OR "multi-armed" 2025 2026` | Returned multi-player delayed bandits and budgeted query bandits (ConFee-nsMAB); distinct models. |
| 10 | `"tracking capacity" "delayed" bandit "impossibility" OR "linear regret" OR "lower bound" 2025 2026` | Only Ryabchenko et al. COLT 2025 / NeurIPS 2026 results; no unknown-$(T, D)$ impossibility. |
| 11 | `"non-preemptive" "non-clairvoyant" "2503.19856" OR "Capacity-Constrained Online Learning with Delays"` | Confirmed taxonomy of non-clairvoyant non-preemptive setting in 2503.19856. |
| 12 | `"Ryabchenko" "Attias" "Roy" "Discussion and Future Work" OR "Section 6" "2503.19856"` | Confirmed Section 6 leaves the parameter-free / unknown-horizon direction open. |
| 13 | `"Idan Attias" 2025 OR 2026 "capacity" OR "delays" OR "bandit"` | Confirmed COLT 2025 and 2026 capacity-constrained OCO only. |
| 14 | `"Anling Xiang" "Yang Shen" OR "2608.16216" "non-preemptive" OR "evict" OR "clear" OR "restart"` | Confirmed restart factor $E_C = 1 + \log_2(1 + 16(\sigma_{\max}+1)/C)$ and semi-clairvoyant decoupling. |
| 15 | `"non-clairvoyant" "non-preemptive" "bandit" "delayed" OR "delays" "regret"` | Returned COLT 2025 paper and unrelated scheduling works. |
| 16 | `"bounded buffer" OR "finite buffer" OR "limited memory" "delayed feedback" "bandit" "lower bound" OR "regret"` | Returned composite anonymous delayed feedback bandits and streaming bandits; distinct models. |
| 17 | `"doubling trick" "delayed" "capacity" OR "buffer" OR "memory" "bandit" "unknown horizon"` | No paper proving doubling-trick impossibility under non-preemptive capacity cap $C$. |
| 18 | `"label-efficient" "delayed" OR "delays" "bandit" "unknown horizon" OR "lower bound"` | Only 2503.19856 and classical label-efficient / delayed bandit works without hard slot cap. |
| 19 | `"2503.19856" "Appendix H" OR "Theorem H.1" OR "Corollary H.2" OR "Corollary 33" OR "unknown T" OR "unknown D"` | Confirmed Appendix H (`Theorem H.1`, `Corollary H.2`, `Corollary H.3`) matches `question.json`. |
| 20 | `"2606.11711" "Appendix F" OR "Appendix G" OR "Remark 4.2" OR "openreview" "Capacity-Constrained Online Convex Optimization"` | Confirmed Remark 4.2 and Appendices F–G match `question.json` (`FRL-559-E4`). |
| 21 | `site:arxiv.org "Non-Clairvoyant Non-Preemptive Delay Scheduling" "2503.19856"` | Confirmed exact section context in 2503.19856. |
| 22 | `site:openreview.net "Capacity-Constrained Online Convex Optimization with Delayed Feedback" OR "Capacity-Constrained Online Learning with Delays"` | Confirmed NeurIPS 2026 / COLT 2025 OpenReview entries; no reviewer disproof surfaced. |
| 23 | `site:arxiv.org "2503.19856" OR "Capacity-Constrained Online Learning with Delays" 2026` | No newer 2026 revision of 2503.19856 resolving the question. |
| 24 | `"Ryabchenko" "Attias" "Roy" "Capacity-Constrained" citing OR citations 2025 2026` | Identified arXiv:2602.02634 (NeurIPS 2026, unconstrained capacity) and arXiv:2606.11711. |
| 25 | `"FRL-559" OR "DelayCapacity" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "capacity-constrained" "bandit"` | No public prior solution or formal-proof registry claim found. |
| 26 | `"A Reduction from Delayed to Immediate Feedback for Online Convex Optimization with Improved Guarantees" Ryabchenko Attias Roy` | Confirmed arXiv:2602.02634 has no capacity constraint ($C = \infty$). |
| 27 | `"Capacity-Constrained Online Learning with Delays" "cited by" OR "semanticscholar" OR "openalex" OR "dblp"` | Confirmed DBLP `conf/colt/RyabchenkoAR25`, PMLR 291:4973–5014, Semantic Scholar entry. |
| 28 | `site:arxiv.org "capacity-constrained" "delayed" ("bandit" OR "online learning") 2025 OR 2026` | Returned 2503.19856 and 2606.11711 only. |
| 29 | `"non-preemptive" "interval scheduling" OR "call admission" "non-clairvoyant" "lower bound" "bandit" OR "regret"` | Confirmed classical scheduling literature uses different clairvoyant/competitive-ratio models. |
| 30 | `"capacity-constrained" ("unknown horizon" OR "anytime" OR "without knowing T" OR "without knowing the horizon") "delayed" OR "delays"` | No matching impossibility proof found. |
| 31 | `"Alexander Ryabchenko" thesis OR publications OR "Toronto" 2025 2026` | Checked author homepage publications through Nov 2026; listed all 2025–2026 works. |
| 32 | `"Lipton" "Tomkins" "online interval scheduling" OR "Canetti" "Irani" "non-preemptive" "lower bound"` | Verified classical interval scheduling lower bounds ($\Omega(\log \Delta)$) and model differences. |
| 33 | `"Zimmert" "Seldin" OR "Masoudian" "delayed" "bandit" ("capacity" OR "buffer" OR "memory") "lower bound"` | Confirmed unconstrained capacity ($C = \infty$) in AISTATS 2020 and 2022/2024 BoBW papers. |
| 34 | `"non-clairvoyant" "non-preemptive" "lower bound" "delayed" "regret"` | No matching bandit impossibility paper located. |
| 35 | `"Optimal Learning in Games with Arbitrary Delays" Ryabchenko OR "Reinforcement Learning with Action-Triggered Observations" Ryabchenko` | Confirmed both late-2026 papers address unrelated models (unconstrained games and ATST-MDPs). |
| 36 | `"tracking capacity" "delayed" 2026 COLT OR ICML OR NeurIPS OR ALT OR AISTATS` | Surfaced Wang & Simeone (Nov 2026) OCRC preprint. |
| 37 | `"Thune" "Cesa-Bianchi" "Seldin" "delayed" "bandit" "unknown" "lower bound" OR "delay" "capacity"` | Confirmed NeurIPS 2019 unconstrained delayed bandit paper. |
| 38 | `"ryabchenko25a" OR "PMLR 291" "Capacity-Constrained Online Learning with Delays"` | Confirmed exact COLT 2025 bibliographic record (PMLR 291:4973–5014). |
| 39 | `"Capacity-Constrained Delayed Feedback for Online Conformal Risk Control"` | Confirmed Bowen Wang & Osvaldo Simeone OCRC paper using randomized proxy delays (preemptive expiration) and IPW. |
| 40 | `site:arxiv.org "Capacity-Constrained Delayed Feedback" 2026` | Confirmed no additional 2026 arXiv preprints resolving FRL-559. |
| 41 | `"Bowen Wang" "Osvaldo Simeone" "Capacity-Constrained Delayed Feedback for Online Conformal Risk Control" arxiv` | Confirmed arXiv:2611.17059 (Nov 2026); distinct problem (OCRC risk bounds with proxy-delay preemption). |

*(Note: one intermediate conference-filter query returned an empty search-tool error and was immediately rerun as query #36.)*

---

## 3. Limitations

Web indexing cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived seminar notes, or non-public OpenReview discussion threads. Direct full-PDF text inspection of `arXiv:2606.11711v2` OpenReview discussion threads and `arXiv:2611.17059` appendices was limited to indexed summaries and bibliographic records. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature verification and priority confirmation remain pending.
