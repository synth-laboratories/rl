# Literature and Novelty Audit · FRL-564

- **Audit date:** 2026-12-23
- **Question:** FRL-564 v1 (*"What is the sharp cost ratio for finding one verified answer?"*, Edition 2026.21)
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`dughmiverifysearch`)
- **Shaddin Dughmi, Mahdi Haghifam, and Yusuf Hakan Kalayci (2026).** *Adaptive Generate-Rank-Verify: Inference-Time Search with Costly Verification.* arXiv:2605.17609v3 (2026-11-07, 30 pp.; accepted as a poster at NeurIPS 2026; workshop presentations at ICML 2026 AI4Math and AdaptFM Workshops; `https://arxiv.org/abs/2605.17609`, `https://arxiv.org/pdf/2605.17609v3`). Confirmed via arXiv search that `v3` (2026-11-07) remains the latest indexed version (no `v4` exists as of 2026-12-23).
- **Closest theorems and exact gap:**
  - *Theorem 3.2 (pp. 4–5) and Appendix C, Lemma C.2 (pp. 20–21):* Characterizes the distribution-aware optimal policy for known $(D, h)$ as the memoryless threshold rule verifying immediately when $h(R) \ge \tau^\star$ (or $> \tau^\star$), attaining $J^\star = v / \tau^\star$ where $v\,\mathbb{E}[(h(R) - \tau^\star)_+] = g\tau^\star$ (reproved independently via our finite-horizon submartingale potential in Part I).
  - *Theorem 4.2 (p. 5):* Proves that the shellwise adaptive policy `ADAP` achieves expected cost at most $154 \cdot J^\star(D, h; g, v)$ for every feasible monotone $(D, h)$ and every positive price pair $(g, v)$. This establishes finiteness ($C^\star \le 154$) without identifying the sharp constant.
  - *Theorems 6.2–6.3 and Remark 6.4 (pp. 9–10):* Establishes learning-theoretic lower bounds governed by the centered star number $s_0(\mathcal{H})$ for binary concept classes containing the all-zero function, showing that without monotonicity the competitive ratio can scale with $v / g$. These results do not determine $C^\star$ or $C^\star(g, v)$ over nondecreasing probabilistic $h$.
  - *Section 7 (p. 10, final sentence):* Explicitly poses determining the sharp universal competitive ratio over nondecreasing pass-probability functions as an open question. Our proof resolves it completely: $C^\star(g, v) = 1 + v/(g + v)$ and $C^\star = 2$, tightening $154$ by a factor of $77$ and showing that memoryless Randomized Best-of-$M$ (and deterministic Best-of-$\lceil v/g \rceil$ for $C^\star = 2$) already achieves the exact minimax optimum without shellwise adaptation or pool storage.

### Secondary Context Source (`iyengarcomputeverify`)
- **Srinivasan Iyengar (2026).** *Sample, Mix, or Verify? Allocating Test-Time Compute under Imperfect Verifiers.* arXiv:2610.23255v1 (2026-10-16, 27 pp.; `https://arxiv.org/abs/2610.23255`).
- **Exact mismatch:** Studies fixed-budget test-time compute allocation across sampling, model mixing, and verification (`SPLIT` framework with pilot calibration) when the verifier itself can err (accept wrong answers or reject right ones), bounding terminal-accuracy planner regret rather than first-positive expected-cost competitive ratio under an exact verifier.

### Other 2025–2026 Works by the Primary-Source Authors
Checked author publication pages (`shaddin.com`, `yhkalayci.github.io`, `mhaghifam.github.io`) through late 2026:
1. **Yusuf Hakan Kalayci, Vinod Raman, and Shaddin Dughmi (2025/2026).** *Optimal Stopping vs Best-of-N for Inference Time Optimization.* arXiv:2510.01394 (`https://arxiv.org/abs/2510.01394`).
   - **Exact mismatch:** Formulates single-stage LLM sampling (with a single generation/scoring cost and no separate binary verification step) as an unknown-distribution Pandora's box problem, proposing a UCB-style stopping rule and Bradley–Terry normalization rather than solving the two-cost generate–rank–verify competitive ratio $C^\star(g, v)$.
2. **Shaddin Dughmi, Yusuf Hakan Kalayci, Vasilis Livanos, and Aditya Prasad (2026).** *Batched Pandora's Box.* arXiv:2609.04059 (`https://arxiv.org/abs/2609.04059`).
   - **Exact mismatch:** Studies known-distribution Pandora's box with capacity-constrained parallel batches and per-batch setup costs (NP-hardness and LP rounding), not unknown-distribution monotone generate–rank–verify search.
3. Other 2025–2026 papers by the authors—Dughmi, Kalayci, & Liu (`arXiv:2512.01240`, stochastic knapsack sparsifiers); Dughmi, Kalayci, & York (ALT 2025, transductive vs. PAC learning); Haghifam, Smith, & Ullman (FOCS 2026, membership inference sample complexity); and 2026 preprints on LLM distillation, data selection, and private data sharing—address unrelated problems.

### Related 2024–2026 Inference-Time Compute and Best-of-$N$ Verification Literature
- **Snell et al. (2024),** *Scaling LLM Test-Time Compute Optimally can be More Effective than Scaling Model Parameters*, and **Brown et al. (2024),** *Large Language Monkeys: Scaling Inference Compute with Repeated Sampling*: empirical and scaling-law analyses of test-time compute allocation and coverage under reward models and verifiers; neither derives minimax competitive ratios for unknown-distribution first-positive search.
- **Chen et al. (NeurIPS 2025, arXiv:2505.11730),** *Rethinking Optimal Verification Granularity for Compute-Efficient Test-Time Scaling*: optimizes step-level verification frequency (`VG-Search`) rather than exact competitive cost ratios against a distribution-aware oracle.
- **Zhang et al. (Jul 2026, arXiv:2607.20950),** *Best-of-Evidence: Best-of-N Selection under Partial Verification*: studies fixed-pool claim-level partial verification under a verification budget without an exact whole-response verifier.
- **Jacobson, Xie, and Frazier (Nov 2026, arXiv:2611.07453),** *Latency-Aware Adaptive Best-of-N*: studies two-stage latency-sensitive Best-of-$N$ sizing under server-load variability, not worst-case competitive cost ratio over arbitrary monotone $(D, h)$.

### Classical Optimal Search, Pandora's Box, Active Search, and Tauberian Literature
- **Pandora's box and sequential inspection:** Martin L. Weitzman (1979, *Econometrica* 47(3):641–654, *Optimal Search for the Best Alternative*) introduced the reservation-value index rule; FRL-564's informed benchmark $v\,\mathbb{E}[(h(R) - \tau^\star)_+] = g\tau^\star$ is the i.i.d. binary-payoff specialization. Follow-ups include Kleinberg, Waggoner, & Weyl (EC 2016, descending-price coordination), Doval (2018) and Beyhaghi & Kleinberg (2019) (nonobligatory inspection), Gergatsouli & Tzamos (ICML 2022, online min-sum set cover / Pandora's box; NeurIPS 2023, correlated Pandora's box), and Atsidakou et al. (AAAI 2024, contextual Pandora's box). None studies single-prompt two-cost (generation + costly exact verification) first-positive competitive search over unknown monotone $(D, h)$ or obtains $C^\star(g, v) = 1 + v/(g + v)$ and $C^\star = 2$.
- **Active search and active learning:** Garnett et al. (ICML 2012) and Jiang, Garnett, & Moseley (NeurIPS 2019, *Cost Effective Active Search*) study Bayesian pool-based active search for discovering multiple positives under a known prior. Hanneke & Yang (JMLR 2015, *Minimax Analysis of Active Learning*) introduced the star number used in Dughmi et al.'s §6 lower bounds for unstructured classes.
- **Competitive analysis and analytic lower bounds:** Expressions of the form $1 + v/(g + v)$ appear in unrelated learning-augmented online algorithms (consistency–robustness curves) and ski-rental variants, while Karamata/Tauberian theorems relate Laplace transforms to counting functions for regularly varying sequences. Our Reciprocal Abel–Laplace Lemma (`reciprocal_abel_laplace`) requires no regular-variation assumption and proves $AB \ge 1$ directly for arbitrary monotone sequences via exact convolution against the kernel $W(z) = e^{2z - e^z}$ and a square partition in log coordinates.

### Public Formal/Automated Proof Registries
- Targeted web searches across arXiv, OpenReview, GitHub, and public AI-proof registries (Hexagon, We-Solve, MathAudit), as well as local check of `FrontierRL-public/solutions/`, located no prior published resolution or Lean formalization of FRL-564.

---

## 2. Search Log (2026-12-23)

All queries below were executed on 2026-12-23 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Adaptive Generate-Rank-Verify" OR "2605.17609" Dughmi Haghifam Kalayci` | Confirmed arXiv:2605.17609, NeurIPS 2026 poster, ADAP framework. |
| 2 | `"2605.17609" cited OR citing OR "154" OR "competitive ratio" OR "ADAP"` | Confirmed arXiv, OpenReview, Semantic Scholar records; no citing tightening found. |
| 3 | `"Shaddin Dughmi" "Haghifam" OR "Kalayci" "verification" OR "generate-rank-verify" 2026` | Returned primary NeurIPS 2026 paper only. |
| 4 | `"Sample, Mix, or Verify" "Iyengar" OR "2610.23255"` | Confirmed arXiv:2610.23255 (Iyengar, MSR India); imperfect-verifier SPLIT allocator. |
| 5 | `"Generate-Rank-Verify" "competitive ratio" OR "sharp constant" OR "Best-of-M" OR "factor 2" OR "2-competitive" 2026` | Returned Dughmi et al. (2026) and unrelated winner's-bias selection papers; no factor-2 resolution. |
| 6 | `site:arxiv.org "2605.17609" OR "Adaptive Generate-Rank-Verify"` | Confirmed arXiv record for 2605.17609. |
| 7 | `site:openreview.net "Adaptive Generate-Rank-Verify" OR "Dughmi" "Haghifam" "Kalayci"` | Confirmed NeurIPS 2026 poster and ICML 2026 AI4Math / AdaptFM workshop appearances. |
| 8 | `"Mahdi Haghifam" OR "Yusuf Hakan Kalayci" OR "Shaddin Dughmi" 2026 "verify" OR "search" OR "inference-time"` | Confirmed primary paper only; no follow-up tightening 154. |
| 9 | `"generative active search" OR "cost-sensitive first-positive search" OR "shellwise adaptive" 2026` | All hits trace solely to Dughmi, Haghifam, & Kalayci (2026). |
| 10 | `"Adaptive Generate-Rank-Verify" "citing" OR "cited by" OR "semanticscholar" OR "dblp" OR "google scholar"` | No citing paper resolving the sharp constant surfaced. |
| 11 | `"FRL-564" OR "VerifySearch564" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "Generate-Rank-Verify" OR "costly verification"` | No public prior solution or formal-proof registry entry found. |
| 12 | `"costly verification" "competitive ratio" "best-of-N" OR "best-of-M" "monotone" OR "nondecreasing" 2025 2026` | Returned mechanism-design verification and partial-verification BoN works; distinct models. |
| 13 | `"unknown distribution" "Pandora's box" OR "Weitzman" "competitive ratio" "best-of" OR "constant" OR "2-competitive"` | Confirmed classical and online Pandora's box literature uses distinct reward-minus-cost models. |
| 14 | `"2605.17609v4" OR "2605.17609v3" OR "2605.17609" "Section 7" OR "154" OR "centered star number"` | Confirmed centered star number lower bounds and 154 constant for ADAP. |
| 15 | `"Dughmi" "Haghifam" "Kalayci" "154" OR "star number" OR "open question" OR "sharp constant"` | Confirmed 154 bound and centered star number; no improved constant reported. |
| 16 | `"test-time compute" "costly verification" OR "expensive verifier" "competitive ratio" OR "optimal policy" 2025 2026` | Returned ADAP/ACS (Dughmi et al.), SPLIT (Iyengar), BEST-Route; no sharp-constant theorem. |
| 17 | `"Best-of-N" "verifier" "partial verification" OR "budgeted verification" OR "adaptive verification" 2025 2026 site:arxiv.org OR site:openreview.net` | Surfaced Zhang et al. (`2607.20950`), Jacobson et al. (`2611.07453`), Chen et al. (`2505.11730`), Ma et al. (2026); all distinct settings. |
| 18 | `"two-stage" "inspection" OR "verification" "Pandora's box" OR "Weitzman" "unknown distribution" "competitive ratio"` | Surfaced Doval, Beyhaghi & Kleinberg, Scully & Doval; distinct models. |
| 19 | `"searching" OR "first positive" "costly verification" "monotone" "competitive ratio" "2" OR "1 + v"` | No matching prior theorem found. |
| 20 | `"Karamata" OR "Tauberian" OR "Laplace" "counting function" "competitive ratio" "search" OR "bidding" OR "scheduling"` | Confirmed regular-variation / Tauberian applications in prophet inequalities and queueing; distinct from Lemma 5. |
| 21 | `"Weitzman" "1979" "Optimal Search for the Best Alternative" AND ("Kleinberg" "Waggoner" "Weyl" OR "Gergatsouli" "Tzamos")` | Verified Weitzman (1979), Kleinberg–Waggoner–Weyl (2016), and Gergatsouli–Tzamos (2023) distinctions. |
| 22 | `"2605.17609v4" site:arxiv.org` | Confirmed no v4 exists on arXiv as of 2026-12-23. |
| 23 | `"2605.17609v3" site:arxiv.org` | Confirmed arXiv:2605.17609v3 is the latest indexed version. |
| 24 | `"2605.17609" "ACS" OR "ADAP" "constant" OR "154" OR "lower bound"` | Confirmed ADAP/ACS 154 bound and centered-star-number lower bounds. |
| 25 | `"Gergatsouli" "Tzamos" "Online Learning for Min Sum Set Cover and Pandora's Box" OR "Contextual Pandora's Box"` | Verified ICML 2022 and AAAI 2024 online/contextual Pandora's box models differ. |
| 26 | `"Snell" "Scaling LLM Test-Time Compute Optimally" OR "Brown" "Large Language Monkeys" "verifier"` | Confirmed 2024 empirical/scaling-law test-time compute baselines. |
| 27 | `"Randomized Best-of" OR "Best-of-M" "verification cost" OR "costly verification" "competitive"` | Returned only Dughmi et al. (2026); no prior analysis of Randomized Best-of-$M$ attaining $1 + v/(g + v)$. |
| 28 | `"Dughmi" 2026 publications OR arxiv OR USC "verification" OR "active search"` | Checked `shaddin.com`; surfaced *Optimal Stopping vs Best-of-N* and *Batched Pandora's Box*. |
| 29 | `"Mahdi Haghifam" OR "Yusuf Hakan Kalayci" 2026 arxiv OR NeurIPS OR COLT OR ICML` | Checked combined author listings. |
| 30 | `"Optimal Stopping vs Best-of-N for Inference Time Optimization" Kalayci Raman Dughmi` | Confirmed single-stage Pandora's box UCB stopping (no separate verifier cost). |
| 31 | `"Batched Pandora's Box" Dughmi Kalayci Livanos Prasad` | Confirmed known-distribution batched box-opening model. |
| 32 | `"Yusuf Hakan Kalayci" OR "Yusuf Kalayci" 2026 github.io OR arxiv OR publications` | Checked `yhkalayci.github.io` full 2025–2026 list; no follow-up tightening 154. |
| 33 | `"Mahdi Haghifam" 2026 publications OR arxiv OR github.io` | Checked `mhaghifam.github.io` full 2026 list; no follow-up tightening 154. |
| 34 | `"Optimal Stopping" "Best-of-N" "competitive ratio" OR "costly verification" 2025 2026` | No competing theorem on $C^\star = 2$ or $1 + v/(g + v)$ found. |
| 35 | `"Adaptive Generate-Rank-Verify" "OpenReview" "review" OR "rebuttal" OR "constant" OR "154"` | Confirmed NeurIPS OpenReview entry reports constant 154; no reviewer resolution to 2 surfaced. |
| 36 | `"Optimal Stopping vs Best-of-N for Inference Time Optimization" site:arxiv.org` | Confirmed identifier `arXiv:2510.01394`. |
| 37 | `"Batched Pandora's Box" "Dughmi" site:arxiv.org` | Confirmed identifier `arXiv:2609.04059`. |
| 38 | `"Adaptive Generate-Rank-Verify" "v3" OR "2605.17609" "Theorem 4.2" OR "Theorem 3.2" OR "Remark 6.4"` | Confirmed exact Theorem 3.2 balance equation and Theorem 4.2 ADAP guarantee. |
| 39 | `"1 + v/(g + v)" OR "(g + 2v)/(g + v)" "verification" OR "search" OR "competitive ratio" OR "Best-of"` | Confirmed no prior occurrence of this exact ratio in costly-verification search. |
| 40 | `"Garnett" "Active Search" OR "active search" "costly verification" "competitive ratio" "monotone"` | Verified Jiang, Garnett, & Moseley (NeurIPS 2019) studies Bayesian multi-positive pool search. |
| 41 | `"centered star number" "active search" OR "active learning" "Hanneke" "Yang" "Dughmi"` | Verified Hanneke & Yang (JMLR 2015) origin and Dughmi et al. (2026) application. |

---

## 3. Limitations

Web indexing cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived seminar notes, or non-public OpenReview discussion threads. Direct inspection of NeurIPS 2026 OpenReview comment threads for `arXiv:2605.17609` was limited to indexed summaries. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature verification and priority confirmation remain pending.
