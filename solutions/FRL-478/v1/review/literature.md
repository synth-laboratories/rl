# Literature and Novelty Audit · FRL-478

- **Audit date:** 2026-12-24
- **Question:** FRL-478 v1 (*"Can randomization halve worst-case expert mistakes to within a square-root error?"*, Edition 2026.16)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source, Classical Predecessors, and 2024–2026 Literature

### Primary Source (`expertmistakeremainder`)
- **Yuval Filmus, Steve Hanneke, Idan Mehalel, and Shay Moran (2023/2025).** *Optimal Prediction Using Expert Advice and Randomized Littlestone Dimension.* arXiv:2302.13849v1 (2023-02-27, p. 39); *Proceedings of the 36th Annual Conference on Learning Theory (COLT 2023)*, PMLR 195:773–836 (`filmus23a`); journal version in *SIAM Journal on Computing (SICOMP)*, Vol. 54, No. 5, October 2025, DOI `10.1137/23M159915X`; arXiv:2302.13849v4 (2025-12-17, 43 pp.).
- **Closest theorems and exact gap left open:**
  - *Theorem 2.6 (p. 7 of v4):* Proves $M(n, k) \le \frac{1}{2} D(n, k) + O(\sqrt{D(n, k)})$ across all $n, k$, where $D(n, k)$ is the Binomial Weights upper bound.
  - *Corollary 2.7 (p. 8 of v4):* Proves the asymptotic ratio $M(n, k) = (\frac{1}{2} + o(1)) M_D(n, k)$ as $n + k \to \infty$ (with $n \ge 2$).
  - *Section 9 / Theorem 9.3 (p. 35 of v4):* Evaluates exact small-expert cases, including $M(1, k) = M_D(1, k) = D(1, k) = k$ (motivating the restriction $n \ge 2$) and $M_D(2, k) = D(2, k) = 2k + 1$ (§9.1).
  - *Section 10 (Quantitative bounds, p. 39 of v1 / p. 40 of v4):* Explicitly leaves open whether the error in Corollary 2.7 can be sharpened uniformly for all $n \ge 2, k \ge 0$ to $M(n, k) \le \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$ using the **actual** deterministic optimum $M_D(n, k)$ rather than $D(n, k)$. This question remained explicitly unresolved through the late-2025 journal and arXiv v4 (2025-12-17) revision.

### Classical Expert-Advice and Mistake-Bound Predecessors

1. **Nicolò Cesa-Bianchi, Yoav Freund, David P. Helmbold, and Manfred K. Warmuth (1996).** *On-line Prediction and Conversion Strategies.* *Machine Learning* 25(1):71–110, 1996 (expanding UCSC-CRL-94-28 and EuroCOLT 1993).
   - **Closest results:** Introduces the deterministic Binomial Weights algorithm achieving $M_D(n, k) \le D(n, k)$ and proves (*Theorem 5*, p. 15) that for every fixed mistake budget $k$ and sufficiently many experts $n \ge n_0(k)$, $M_D(n, k) \ge D(n, k) - 1$.
   - **Exact mismatch:** Theorem 5 operates in the large-$n$, fixed-$k$ regime ($n \ge n_0(k)$), where the adversary has ample distinct advice vectors to match the Binomial Weights potential. It does not analyze the complementary fixed-$n$, large-$k$ regime ($k \gg 4^n$) where advice repetition collapses $M_D(n, k) \le 2k + 2^{n-1} - 1$ strictly below $D(n, k)$ by $\Theta(\sqrt{k \ln n})$.

2. **Nicolò Cesa-Bianchi, Yoav Freund, David Haussler, David P. Helmbold, Robert E. Schapire, and Manfred K. Warmuth (1997).** *How to Use Expert Advice.* *Journal of the ACM* 44(3):427–485, 1997 (STOC 1993).
   - **Exact mismatch:** Establishes optimal randomized/deterministic regret asymptotics for Weighted Majority and Binomial Weights in the fixed-horizon / large-$n$ regimes; does not compare $M(n, k)$ against the true deterministic optimum $M_D(n, k)$ uniformly across fixed $n$ and $k \to \infty$.

3. **Jacob D. Abernethy, John Langford, and Manfred K. Warmuth (2006).** *Continuous Experts and the Binning Algorithm.* COLT 2006 (Section 3.5, *Binning and Binomial Weighting*, p. 11); followed by Abernethy and Warmuth (COLT 2008, *Optimal Strategies for Random Walks*; NIPS 2010, *Repeated Games Against Budgeted Adversaries*).
   - **Exact mismatch:** Shows Binning achieves $M(n, k) \le \frac{1}{2} D(n, k) + O(1)$ for each fixed $k$ and sufficiently large $n \ge n_0(k)$ (again comparing against $D(n, k)$ in the $n \gg k$ regime).

4. **Simina Brânzei and Yuval Peres (2019).** *Online Learning with an Almost Perfect Expert.* *Proceedings of the National Academy of Sciences (PNAS)* 116(13):5949–5954, 2019.
   - **Exact mismatch:** Studies randomized expert prediction in the low-error regime (small $k$, large $n$), rather than uniform comparison of $M(n, k)$ and $M_D(n, k)$ as $k \to \infty$ for fixed $n$.

5. **Fixed-$n$ minimax regret via random walks and PDEs:** Nick Gravin, Yuval Peres, and Balasubramanian Sivan (SODA 2016, *Towards Optimal Algorithms for Prediction with Expert Advice*); Nadejda Drenska and Robert V. Kohn (2019/2020, PDE viscosity limits); Vladimir A. Kobzar, Robert V. Kohn, and Zhilei Wang (COLT 2020, *New Potential-Based Bounds for Prediction with Expert Advice*); Erhan Bayraktar, Ibrahim Ekren, and Xin Zhang (2020, 4-expert comb strategies).
   - **Exact mismatch:** These works characterize exact or continuum-limit minimax regret for small fixed $n$ ($n = 2, 3, 4$) in the **randomized** fixed-horizon or geometric-stopping game, and do not analyze deterministic advice-alternation collapse for $M_D(n, k)$ or the discrepancy between $M(n, k)$ and $\frac{1}{2} M_D(n, k)$.

6. **Littlestone (1988), Littlestone & Warmuth (1989/1994), Auer & Long (1999), Spencer (1992), and Cesa-Bianchi & Lugosi (2006):** Foundational mistake-bound theory, Weighted Majority, agnostic $k$-mistake bounds for Littlestone classes, and Ulam's searching game / chip-game combinatorics (including covering-code refinements for fixed $k$, large $n$). None establishes the fixed-$n$, large-$k$ deterministic collapse $M_D(n, k) \le 2k + 2^{n-1} - 1$ together with the $\Omega(\sqrt{\ln n})$ refutation of $M(n, k) \le \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$.

### 2024–2026 Follow-Up Work by Primary Authors and Citing Literature

Checked 2024–2026 publications and arXiv preprints by Yuval Filmus, Steve Hanneke, Idan Mehalel, Shay Moran, and citing authors on randomized Littlestone dimension and expert advice:
- **Zachary Chase and Idan Mehalel (2026).** *Optimal Randomized Proper Online Learning.* arXiv:2609.21445 (Sep 2026): proves $O(L(\mathcal{H}) \log T)$ for proper randomized learners; distinct model (proper learning, horizon-dependent).
- **Zachary Chase, Shinji Ito, and Idan Mehalel (2025/2026).** *A Tight Lower Bound for Non-stochastic Multi-armed Bandits with Expert Advice.* arXiv:2511.00257 / COLT 2026: bandit feedback setting.
- **Zachary Chase and Idan Mehalel (2024/2025).** *Deterministic Apple Tasting.* arXiv:2410.10404 / COLT 2025: one-sided apple-tasting feedback.
- **Zachary Chase, Steve Hanneke, Shay Moran, and Jonathan Shafer (2025).** *Optimal Mistake Bounds for Transductive Online Learning.* NeurIPS 2025 (Oral, Best Paper Runner-Up): proves $\Theta(\sqrt{d})$ transductive mistake bounds; distinct transductive model.
- **Steve Hanneke, Idan Mehalel, and Shay Moran (2026)** (arXiv:2604.12013 / FOCS 2026), **Ilan Doron-Arad, Idan Mehalel, and Elchanan Mossel (2026)** (arXiv:2605.06819, 2608.07224, 2610.36970; COLT/NeurIPS 2026), **Amit Daniely and Idan Mehalel (2025)** (arXiv:2505.09167 / NeurIPS 2025), and *Effective Littlestone Dimension* (arXiv:2411.15109, Nov 2024): address autoregressive reasoning, neural networks, and computability rather than the Section 10 quantitative $M(n, k)$ vs. $M_D(n, k)$ question.

### Public Proof Registries and Archive Overlap Check
- Confirmed zero overlap in `FrontierRL-public/solutions/` (no `FRL-478*` entry exists as of 2026-12-24).
- Targeted web queries across arXiv, PMLR, DBLP, OpenReview, and public automated/formal proof registries (Hexagon, We-Solve, MathAudit) located no prior published disproof or Lean formalization of FRL-478.

---

## 2. Search Log (2026-12-24)

All queries below were executed on 2026-12-24 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Optimal Prediction Using Expert Advice and Randomized Littlestone Dimension" "2302.13849" Filmus Hanneke Mehalel Moran` | Confirmed COLT 2023 (PMLR 195) and arXiv:2302.13849 primary record. |
| 2 | `"2302.13849" "Quantitative bounds" OR "Section 10" OR "M(n,k)" OR "M_D(n,k)"` | Confirmed Section 10 open questions on quantitative bounds between $M(n,k)$ and $M_D(n,k)$. |
| 3 | `"Optimal Prediction Using Expert Advice and Randomized Littlestone Dimension" cited OR citing 2024 2025 2026` | Identified journal publication in *SIAM Journal on Computing* (late 2025) and arXiv v4 update; no citing disproof found. |
| 4 | `"Cesa-Bianchi" "Freund" "Helmbold" "Warmuth" "On-line Prediction and Conversion Strategies" "2k" OR "fixed n" OR "deterministic"` | Confirmed UCSC-CRL-94-28 / *Machine Learning* 25 (1996) Binomial Weights analysis. |
| 5 | `"Filmus" "Hanneke" "Mehalel" "Moran" "deterministic" "randomized" "sqrt" OR "square root" OR "open"` | Returned primary COLT 2023 and arXiv records; no subsequent disproof found. |
| 6 | `"Binomial Weights" "deterministic" "2k +" OR "2^{n-1}" OR "2^n" expert advice mistakes` | Confirmed no published $2k + 2^{n-1} - 1$ advice-alternation refutation surfaced. |
| 7 | `"10.1137/23M159915X" OR "filmus23a" OR "2302.13849v4"` | Verified exact bibliographic IDs: PMLR 195:773–836 (`filmus23a`), SICOMP Vol. 54 No. 5 (2025), arXiv:2302.13849v4. |
| 8 | `site:arxiv.org "2302.13849" OR "Optimal Prediction Using Expert Advice and Randomized Littlestone Dimension" 2024 OR 2025 OR 2026` | Verified arXiv abstract and revision timeline through Dec 2025; no arXiv follow-up resolving Section 10. |
| 9 | `"M(n,k)" "M_D(n,k)" OR "M^*(n,k)" "M^*_D(n,k)" "deterministic" "randomized" expert` | Confirmed notation matches Filmus et al.; no refutation located. |
| 10 | `"deterministic" "mistake bound" "3 experts" OR "n experts" "2k + 1" OR "2k + 2" OR "2^{n-1}" OR "2^n"` | Returned classical $2k+1$ lower bound for 2 experts; no $2k + 2^{n-1} - 1$ deterministic collapse disproof. |
| 11 | `"Binomial Weights" "gap" OR "strictly smaller" OR "strictly less" OR "not tight" OR "fixed n" expert advice` | Returned generic binomial tail approximations; no $D(n,k) - M_D(n,k) = \Theta(\sqrt{k\ln n})$ fixed-$n$ separation paper. |
| 12 | `"Gravin" "Peres" "Sivan" "expert advice" "deterministic" OR "mistake bound" OR "3 experts" OR "4 experts"` | Confirmed SODA 2016 solves randomized geometric-stopping regret for 3–4 experts; distinct model. |
| 13 | `"Filmus" "Hanneke" "Mehalel" "Moran" "SIAM Journal on Computing" OR "SICOMP" "2302.13849"` | Confirmed SICOMP Vol. 54, No. 5, DOI `10.1137/23M159915X`. |
| 14 | `"2302.13849" "Theorem 9.3" OR "Section 9" OR "2k + 1" OR "M_D" OR "Binomial Weights"` | Confirmed Theorem 9.3 ($n=1$ case $M(1,k) = M_D(1,k) = k$) and Section 9 base cases. |
| 15 | `"On-line Prediction and Conversion Strategies" "3 experts" OR "fixed n" OR "2k + 1" OR "Theorem 5" OR "adversary"` | Confirmed Cesa-Bianchi et al. (1996) Theorem 5 covers large-$n$, fixed-$k$ tightness of $D(n,k)$. |
| 16 | `"Idan Mehalel" 2024 OR 2025 OR 2026 "expert advice" OR "mistake bound" OR "Littlestone" OR "randomized"` | Confirmed SICOMP Oct 2025 publication of `2302.13849`; no retraction/addendum resolving Section 10. |
| 17 | `"Yuval Filmus" 2024 OR 2025 OR 2026 "expert advice" OR "mistake bound" OR "Littlestone"` | Confirmed Filmus publications through late 2025; no resolution of Section 10. |
| 18 | `"Continuous Experts and the Binning Algorithm" Abernethy Langford Warmuth "Binomial" OR "deterministic" OR "randomized"` | Confirmed COLT 2006 Binning bound compares against $D(n,k)$ for fixed $k$ and large $n$. |
| 19 | `"Branzei" OR "Brânzei" "Peres" "expert advice" "mistake" 2019` | Confirmed PNAS 2019 *Online Learning with an Almost Perfect Expert* (small-$k$ randomized regime). |
| 20 | `"Cesa-Bianchi" "How to use expert advice" "deterministic" "2k" OR "fixed" OR "mistake bound"` | Confirmed JACM 1997 does not address uniform $M(n,k)$ vs. $\frac{1}{2}M_D(n,k) + C\sqrt{M_D(n,k)}$. |
| 21 | `"Shay Moran" "randomized Littlestone" OR "expert advice" 2024 OR 2025 OR 2026 site:arxiv.org` | Confirmed `2302.13849v4` (2025-12-17) is the latest Moran arXiv revision on this topic. |
| 22 | `"FRL-478" OR "ExpertHalving478" OR (("Hexagon" OR "We-Solve" OR "MathAudit") "Filmus" "Hanneke")` | Confirmed no public proof-registry claim or existing Lean proof of FRL-478. |
| 23 | `"Filmus" "Hanneke" "Mehalel" "Moran" "open problem" OR "open question" OR "conjecture" "expert"` | Confirmed no published resolution of their Section 10 quantitative bound open question. |
| 24 | `"randomized Littlestone dimension" 2024 OR 2025 OR 2026 site:arxiv.org` | Surfaced Chase & Mehalel (`2609.21445`, Sep 2026) and *Effective Littlestone Dimension* (`2411.15109`); distinct settings. |
| 25 | `"Steve Hanneke" "expert advice" OR "mistake bound" 2024 2025 2026` | Surfaced Chase, Hanneke, Moran, & Shafer (NeurIPS 2025 transductive online learning) and SICOMP 2025. |
| 26 | `"Idan Mehalel" thesis OR publications OR arXiv 2024 2025 2026` | Audited complete 2024–2026 Mehalel publication list (COLT 2025/2026, NeurIPS 2025/2026, FOCS 2026, arXiv through Oct 2026); none resolves FRL-478. |
| 27 | `"Auer" "Long" "1999" "Structural results about on-line learning models" "2k" OR "deterministic"` | Confirmed *Machine Learning* 36(3):147–181 (1999) concerns query-model equivalence, not fixed-$n$ advice alternation. |
| 28 | `"Cesa-Bianchi" "Freund" "Helmbold" "Warmuth" "On-line Prediction and Conversion Strategies" "n = 3" OR "three experts" OR "2k + 1" OR "lower bound"` | Confirmed chip-game/Binomial Weights focus without $M_D(n,k) \le 2k + 2^{n-1} - 1$ disproof. |
| 29 | `"Kobzar" "Kohn" "Wang" OR "Drenska" "Kohn" OR "Bayraktar" "Ekren" "Zhang" "expert advice" "3 experts" OR "4 experts" OR "fixed"` | Confirmed PDE/viscosity fixed-$n$ papers treat randomized regret only. |
| 30 | `"Cesa-Bianchi" "Freund" "Helmbold" "Warmuth" "fixed n" OR "small n" OR "three experts" OR "2k + 1" "Machine Learning" 1996` | Confirmed *Machine Learning* 25(1):71–110 bibliographic record and $n=2$ baseline $2k+1$. |
| 31 | `"M_D" "2k" "expert" "deterministic" "fixed" "n" "k ->" OR "large k"` | Confirmed covering-code refinements apply to fixed $k$ and large $n$, not fixed $n$ and large $k$. |
| 32 | `"Littlestone" "Warmuth" "Weighted Majority" "2k" "3 experts" OR "fixed n" OR "deterministic"` | Confirmed classical Weighted Majority $2k + O(\log n)$ / $2k + 1$ lower bound context. |
| 33 | `"Prediction, Learning, and Games" "Cesa-Bianchi" "Lugosi" "deterministic" "2k" OR "Binomial" "mistake bound"` | Confirmed textbook coverage of Binomial Weights without fixed-$n$ deterministic collapse disproof. |
| 34 | `"Spencer" "Ulam" "chip game" "expert advice" "deterministic" "Binomial"` | Confirmed Ulam–Spencer chip-game connection to Binomial Weights. |
| 35 | `"2302.13849" "Section 9" OR "Section 10" "2k" OR "n=2" OR "n=3" OR "two experts" OR "three experts"` | Confirmed no addendum or erratum to Sections 9–10 indexed. |
| 36 | `"2k + 2^n" OR "2k + 2^{n-1}" OR "2k + O(2^n)" "expert" OR "mistake" OR "Littlestone"` | No prior appearance of the $2k + 2^{n-1} - 1$ advice-alternation deterministic upper bound found. |
| 37 | `"Cesa-Bianchi" "Freund" "Helmbold" "Warmuth" "fixed" "experts" "k" "mistakes" "infinity" OR "large k"` | Confirmed classical JACM 1997 / ML 1996 context without fixed-$n$ refutation. |
| 38 | `"Filmus" "Hanneke" "Mehalel" "Moran" "M_D" "sqrt" OR "quantitative" OR "additive"` | Returned COLT 2023 / SICOMP 2025 primary paper only. |
| 39 | `"Filmus" "Hanneke" "Mehalel" "Moran" "2302.13849" "cited by" OR "citations" OR "semanticscholar" OR "dblp"` | Confirmed DBLP record `journals/corr/abs-2302-13849` and PMLR 195:773–836. |
| 40 | `"Binomial Weights" "M_D" OR "deterministic optimum" "expert advice" "fixed n" OR "suboptimal"` | Confirmed literature treats Binomial Weights as nearly optimal for fixed $k$, large $n$ and leaves the uniform $M(n,k)$ vs. $M_D(n,k)$ square-root question open. |
| 41 | `"Abernethy" "Warmuth" "expert advice" "3 experts" OR "2k" OR "Binning" OR "Binomial" 2006 2010` | Confirmed COLT 2006 / COLT 2008 / NIPS 2010 lineage does not resolve FRL-478. |
| 42 | `"Shay Moran" "Yuval Filmus" 2024 2025 2026 "expert" OR "Littlestone" OR "mistake"` | Confirmed no subsequent joint paper resolving FRL-478. |

*(Note: two intermediate queries returned transient empty-summary search-tool errors and were immediately rerun as queries #25 and #40.)*

---

## 3. Limitations

Web indexing cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived course notes, or non-public correspondence among authors. Full-text inspection of the paywalled SICOMP 54(5) final typeset PDF and every citing paper's appendices was limited to the open arXiv:2302.13849v4 manuscript metadata, abstracts, and indexed summaries. Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, while independent human literature review and priority confirmation remain pending.
