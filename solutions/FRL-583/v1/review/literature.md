# Literature and Novelty Audit · FRL-583

**Audit Date:** 2026-12-24  
**Question:** FRL-583 — *Can a peer audit and its scoring rule be optimized together?*  
**Target Claim:** Given rational pairwise marginals $\{P_{ij}\}_{i, j \in S}$ promised to arise from a single exchangeable joint law on $(X_0, Y_0, (X_k, Y_k, Z_k)_{k \in C})$ (invariant under $X_i \leftrightarrow Y_i$ for each $i \in S$ and $Y_k \leftrightarrow Z_k$ for each $k \in C$) and rational $\varepsilon \in (0, 1)$, can a single algorithm return an exactly admissible symmetric score $s : \Omega \times \Omega \to [0, 1]$ (with exact $A(s) \succeq 0$) and audit distribution $r \in \Delta_C$ satisfying
$$\Lambda(s, r) \ge \Lambda^* - \varepsilon$$
in time polynomial in the input bit length $L$ and $1/\varepsilon$ (allowing rational or real-algebraic outputs encoded by integer polynomials and rational isolating intervals)? (Resolution: **NO**, assuming $\mathrm{P} \neq \mathrm{NP}$, and no bounded-error randomized $\mathrm{poly}(L, 1/\varepsilon)$ algorithm unless $\mathrm{NP} \subseteq \mathrm{BPP}$; proved via an explicit polynomial-gap reduction from $\mathrm{CLIQUE}$ with gap $\Delta > 1/(9600 n^3)$, exact-PSD $\{0, 1\}$-diagonal completeness, and PSD-free soundness.)  
**Novelty Verdict:** **NO MATCHING PRIOR RESOLUTION LOCATED AS OF 2026-12-24** *(provisional; independent human peer review and priority confirmation pending).*

---

## 1. Status of Cited Sources in `question.json`

1. **Fang-Yi Yu and Yuang Zhang (`yuzhangspeakeasy`)** — *Speakeasy: Auditing Cheap Signals in Peer Prediction*, `arXiv:2612.31719v1` (29 pp., posed 2026-12-18; accepted poster at NeurIPS 2026; George Mason University).
   - **What it proves:** Introduces the *Speakeasy* peer-audit framework to defend peer prediction against strategic agents copying cheap correlated signals (such as LLM outputs). Section 3.1 (Lemma 3.3 and Theorem 3.4, Eqs. (2)–(3), p. 5, and Appendix A) characterizes the exact strong-truthfulness cost threshold $\Lambda(s, r)$ and computes an optimal audit distribution $r \in \Delta_C$ in polynomial time by linear programming when the expected-score matrix $A(s)$ is fixed. Proposition 3.6 and Theorem 3.7 (p. 6) establish sample estimation of the fixed-score audit optimum and log-linear learning convergence.
   - **Open problem:** Section 6 (second paragraph, p. 11) explicitly leaves open whether the scoring rule $s$ and the audit distribution $r$ can be optimized *jointly* in polynomial time. Web verification across arXiv, OpenReview, and GMU author records confirms no subsequent paper or revision resolves Section 6 as of 2026-12-24.

2. **Yiling Chen and Fang-Yi Yu (`chenyupartialscore`)** — *Optimal Scoring Rule Design under Partial Knowledge*, WINE 2024; `arXiv:2107.07420v3` (29 pp., 2024).
   - **What it proves:** Optimizes bounded proper scoring rules against ground truth under partial knowledge of the agent's signal distribution, giving an exact linear program for finite families (Section 3.2, Theorem 3.3, p. 9) and an FPTAS for structured infinite families (Section 3.3, Theorem 3.4, p. 10).
   - **Why it does not resolve FRL-583:** Payments depend on a reported posterior and realized ground-truth state rather than peer reports and a jointly optimized randomized audit signal $Z_k$ under an exchangeable joint-law promise and PSD expected-score constraint $A(s) \succeq 0$.

3. **Yichi Zhang, Jinlong Pang, Zhaowei Zhu, and Yang Liu (`zhangpangzhucontaminated`)** — *Evaluating LLM-Contaminated Crowdsourcing Data Without Ground Truth*, NeurIPS 2025 (39 pp., 2025).
   - **What it proves:** Formulates LLM-contaminated crowdsourcing without ground truth and proves information monotonicity for conditioned correlated agreement using principal-observed cheap signals under screening assumptions (Section 4.1, Theorem 4.3 and Proposition 4.6, p. 6).
   - **Why it does not resolve FRL-583:** Does not formulate or analyze the worst-case computational complexity of jointly optimizing $(s, r)$ in Yu and Zhang's Speakeasy objective $\Lambda(s, r)$.

---

## 2. Distinction from Adjacent Literature

| Research Line | Representative Scope | Why It Does Not Resolve FRL-583 |
| --- | --- | --- |
| **Bilinear matrix inequalities (BMIs) & bilinear max-min games** | General NP-hardness of BMI feasibility and bilinear saddle-point / max-min optimization over general simplices and PSD cones | In FRL-583, the expected-score matrix $A(s)_{ij} = \langle P_{ij}, s \rangle$ is tightly constrained to arise from pairwise marginals of a single exchangeable joint law on $(X_0, Y_0, (X_k, Y_k, Z_k)_{k \in C})$, coupled with the specific self-comparison hinge $\max\{A(i, 0), A(i, i)\}$. Embedding $\mathrm{CLIQUE}$ into valid exchangeable marginals with an inverse-polynomial gap $\Delta > 1/(9600 n^3)$, exact-PSD $\{0, 1\}$-diagonal completeness, and PSD-free soundness requires our explicit disjoint binary-world latent-mixture construction. |
| **Combinatorial hardness in peer prediction & crowdsourcing** | Subset-sum / knapsack hardness for multi-task scoring rules and contracts; submodular maximization under peer-prediction graph constraints; positional scoring rule aggregation (OptPSR); collusion/clique detection in reviewer graphs | Studies distinct objectives (budgeted contract design, task/agent subset selection, or rank aggregation) rather than joint optimization of a bounded symmetric pointwise score $s : \Omega \times \Omega \to [0, 1]$ and randomized cheap-source audit $r \in \Delta_C$ maximizing $\Lambda(s, r)$. |
| **Sparse-support / quasipolynomial bilinear approximation** | Maurey's empirical method / Hoeffding sampling for $O((\log d)/\varepsilon^2)$-sparse mixed strategies in bilinear games | Explains why *constant*-$\varepsilon$ value approximation admits a quasipolynomial-time enumeration of SDPs (making constant-$\varepsilon$ NP-hardness unlikely under ETH), reinforcing that the inverse-polynomial additive gap $\Delta = \Omega(1/n^3) = 1/\mathrm{poly}(L)$ proved here is the sharp complexity threshold for ruling out $\mathrm{poly}(L, 1/\varepsilon)$ algorithms. |

Checking the public catalogue and public solutions archive on `2026-12-24` also confirmed `FRL-583` has status `"Open question"` (`edition: 2026.24`) and zero existing solution directory in the public archive.

---

## 3. Exact Search Log (13 Queries Executed on 2026-12-24)

All 13 targeted queries were executed on `2026-12-24` via `search_web` across general scholarly indexes, `arxiv.org`, and `openreview.net`.

| # | Domain Scope | Exact Query | Key Finding |
| --- | --- | --- | --- |
| 1 | General | `"Speakeasy: Auditing Cheap Signals in Peer Prediction" OR "2612.31719" "Fang-Yi Yu"` | Confirmed Yu & Zhang (`arXiv:2612.31719`, George Mason University): fixed-score polynomial-time audit LP, ICLR empirical study, EXP3/LLM learning dynamics; no resolution of joint $(s, r)$ optimization. |
| 2 | General | `"Fang-Yi Yu" "Yuang Zhang" "peer prediction" audit scoring rule` | Confirmed NeurIPS 2026 Speakeasy paper and GMU listings; no follow-up complexity proof located. |
| 3 | General | `"peer audit" "scoring rule" "NP-hard" OR "NP-hardness" OR "CLIQUE"` | Found unrelated NP-hardness results (positional scoring rule optimization OptPSR, graph-constrained peer-prediction submodular maximization, collusion clique detection); none settles FRL-583. |
| 4 | General | `"peer prediction" "scoring rule" "audit" "joint" optimization "polynomial time" OR "NP-hard"` | Found general peer-prediction, auditing, and constrained mechanism-design literature; no theorem matching Speakeasy's exchangeable-marginal PSD joint $(s, r)$ problem. |
| 5 | General | `"2612.31719" OR "Auditing Cheap Signals in Peer Prediction" "NP-hard" OR "jointly" OR "scoring rule"` | Returned only the original arXiv record `2612.31719`; zero citing or follow-up hardness results indexed. |
| 6 | General | `"Speakeasy" "peer prediction" "Fang-Yi Yu" "scoring rule" open problem OR hardness OR complexity` | Confirmed NeurIPS 2026 acceptance of Speakeasy and its fixed-score LP algorithm; no external resolution of Section 6's open problem. |
| 7 | General | `"Optimal Scoring Rule Design under Partial Knowledge" "peer prediction" "audit" "NP-hard" OR "CLIQUE"` | Confirmed Chen & Yu (WINE 2024, `arXiv:2107.07420v3`): ground-truth proper scoring rules with partial knowledge (LP + FPTAS); distinct from peer-audit joint design. |
| 8 | General | `"Evaluating LLM-Contaminated Crowdsourcing Data" "Zhang" "Pang" "Zhu" "scoring rule" "NP-hard" OR "joint"` | Confirmed Zhang, Pang, Zhu & Liu (NeurIPS 2025): conditioned correlated agreement without ground truth; no joint $(s, r)$ optimization complexity result. |
| 9 | General | `"Speakeasy" "2612.31719" OR "Yuang Zhang" "Fang-Yi Yu" 2026` | Confirmed `arXiv:2612.31719` accepted at NeurIPS 2026 with fixed-score LP algorithm and no follow-up resolving joint optimization. |
| 10 | General | `"bilinear" "max-min" "NP-hard" "CLIQUE" "simplex" "positive semidefinite" OR "peer prediction"` | General background on NP-hardness of BMIs and CLIQUE reductions; no construction satisfying the exchangeable joint-law peer-audit promise. |
| 11 | `arxiv.org` | `"Speakeasy" "Auditing Cheap Signals in Peer Prediction" OR "2612.31719"` | Verified exact arXiv record `2612.31719` (cs.GT / cs.MA / cs.IT); zero follow-up arXiv preprints resolving the open question. |
| 12 | `openreview.net` | `"Speakeasy" "Auditing Cheap Signals in Peer Prediction" OR "Fang-Yi Yu" "Yuang Zhang"` | Verified NeurIPS 2026 poster record on OpenReview; no follow-up resolution of Section 6. |
| 13 | General | `"peer prediction" "optimal scoring rule" "NP-hard" OR "computational hardness" OR "inapproximability"` | Found subset-sum/knapsack hardness for multi-task contracts/scoring rules and graph-constrained submodular information gathering; none settles FRL-583. |
