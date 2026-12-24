# Literature and Novelty Audit · FRL-582

- **Audit date:** 2026-12-23
- **Question:** FRL-582 v1 (*"Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?"*, Edition 2026.24)
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`saigadaptiveaidelegation`)
- **Eden Saig, Tamar Garbuz, Ariel D. Procaccia, Inbal Talgam-Cohen, and Jamie Tucker-Foltz (2026).** *Adaptive Contracts for Cost-Effective AI Delegation.* arXiv:2603.17212 (v1 submitted 2026-03-17; v2 revised 2026-07-02, 33 pp.; *Proceedings of the 43rd International Conference on Machine Learning (ICML 2026)*, PMLR 306:107160–107192; companion repository `https://github.com/edensaig/adaptive-contracts`; paper URL `https://arxiv.org/abs/2603.17212`).
- **Closest theorems and exact gap left open:**
  - *Section 3 (Definition 3.4, Theorem 3.5) and Section 4 (Theorem 4.2)* analyze **deterministic** adaptive contracts: computing an optimal adaptive contract admits polynomial-time algorithms when dimensions are constant or under Symmetric-ISOP with MLRP targeting the highest-cost action (Theorem 3.5), whereas violating MLRP makes utility optimization NP-hard even under Symmetric-ISOP and uniform inspection costs (Theorem 4.2).
  - *Section 5* introduces the four-way taxonomy of randomized inspection models: Committed Mixed Inspection (**CoMI**), Committed Negative Inspection (**CoNI**, imposing the transfer cap $0 \le t_{k, j} \le s_k$), Uncommitted Mixed Inspection (**UMI**), and Uncommitted Negative/Non-randomized Inspection (**UNI**).
  - *Corollary 5.2 (Section 5.2)* shows that removing the transfer cap $t_{k, j} \le s_k$ while keeping commitment (**CoMI**) reduces computing the supremum utility to a polynomial-time linear program (although the supremum need not be attained).
  - *Theorem 5.3 (Section 5.2)* proves that imposing the negative-inspection transfer cap $t_{k, j} \le s_k$ (**CoNI**) or dropping commitment (**UMI**/**UNI**) restores attainment of the maximum.
  - *Theorem 5.4 (Section 5.2)* proves that deterministic inspection can induce the same set of actions as nondeterministic inspection.
  - *Theorem 5.5 (Section 5.3)* proves constant-factor inapproximability (NP-hardness) for the **uncommitted** variants (**UMI** and **UNI**).
  - *Section 7 (second paragraph on randomized inspections, p. 8) and Appendix D.1 (p. 13)* leave explicitly open the computational complexity of **CoNI** under weak MLRP and signal-dependent refined laws—whether the bilinear/quadratic program for committed negative inspection can be decided in polynomial time or is NP-hard. FRL-582 directly resolves this open question in the negative (strongly NP-hard with an inverse-quadratic promise gap, even for $r = 2$, strictly positive weak-MLRP tables, and uniform $\gamma_k = 1$).

### Related Papers Cited in `question.json`

1. **Tomer Ezra, Stefano Leonardi, and Matteo Russo (2025).** *Contract Design Beyond Hidden-Actions.* arXiv:2402.16553v2 (2025-11-26, 33 pp., `https://arxiv.org/abs/2402.16553`).
   - **Closest results:** Section 7, Theorem 7.3 (p. 23) gives additive approximation / tractability for randomized inspection when inspection costs are submodular over subsets of actions, alongside intractability for XOS and no-PTAS for subadditive set costs.
   - **Exact mismatch:** In Ezra et al., inspection directly tests whether the agent's hidden **action** belongs to a chosen subset $S$ at set-function cost $c(S)$ and withholds payment upon catching a deviation. In FRL-582, inspection costs are additive per coarse signal ($\gamma_k = 1$), and the principal never directly observes the action; instead, it observes a noisy coarse signal $k$ and optionally pays $\gamma_k$ to observe a noisy refined outcome $j$ drawn from signal-dependent weak-MLRP tables $(q^0, (q^k))$, subject to $0 \le t_{k, j} \le s_k$.

2. **Boris Velasevic, Eden Saig, and Eric Mazumdar (2026).** *Anytime Contracts for AI Services.* arXiv:2610.22781v1 (2026-10-16, 19 pp., `https://arxiv.org/abs/2610.22781`).
   - **Closest results:** Section 4, Theorems 1–2 (pp. 5–6) characterize budget-optimal anytime contracts between two routers via anytime-valid likelihood-ratio e-values and give a dynamic program over a given representation of signal histories.
   - **Exact mismatch:** Two-action sequential stopping-time problem without two-stage costly inspection or negative-inspection transfer caps; does not address CoNI complexity.

### Adjacent Inspection, Probing, Verification, and Contract-Complexity Literature

- **Stochastic probing and exploration contracts (Hoefer–Schewior–Schmand / Schecker):**
  - Martin Hoefer, Kevin Schewior, and Daniel Schmand, *Stochastic Probing with Increasing Precision*, IJCAI 2021 and *SIAM Journal on Discrete Mathematics* (2024): studies sequential probing with coarse-to-fine / quantile-refining tests in stochastic optimization (no hidden-action moral hazard or principal-agent transfers).
  - Martin Hoefer, Conrad Schecker, and Kevin Schewior, *Designing Exploration Contracts*, STACS 2025: studies principal-agent contracts for sequential Pandora's-Box exploration where the **agent** pays search/inspection costs rather than the principal committing to randomized negative-inspection probabilities $p_k$ and transfer caps $t_{k, j} \le s_k$ under weak MLRP.
- **Costly and probabilistic verification in mechanism design:**
  - Robert M. Townsend (1979), *Optimal Contracts and Competitive Markets with Costly State Verification*, and Ian Ball and Deniz Kattwinkel (2019/2025), *Probabilistic Verification in Mechanism Design*: analyze adverse selection / hidden-type reporting verified by statistical tests, rather than explicit-table multi-action hidden-effort moral hazard with two-stage committed negative inspection.
- **Single-stage statistical AI delegation contracts:**
  - Eden Saig, Inbal Talgam-Cohen, and Nir Rosenfeld (NeurIPS 2023), *Delegated Classification*, and Eden Saig, Ohad Einav, and Inbal Talgam-Cohen (NeurIPS 2024), *Incentivizing Quality Text Generation via Statistical Contracts*: analyze single-stage pay-for-performance statistical contracts (Neyman–Pearson / composite hypothesis testing) without adaptive follow-up inspection.
- **Classical and Bayesian algorithmic contract-design complexity:**
  - Paul Dütting, Tim Roughgarden, and Inbal Talgam-Cohen (SODA 2020 / *SIAM J. Comput.* 2021), *The Complexity of Contracts*: proves NP-hardness for hidden-action contracts with **succinctly represented** exponentially large outcome spaces (whereas explicit-table single-stage contracts are LP-solvable in polynomial time). In contrast, FRL-582 gives all tables **explicitly** in the input, so standard single-stage contracts are polynomial-time solvable; hardness arises strictly from the bilinear interaction of committed inspection probabilities $p_k$ with the transfer cap $t_{k, j} \le s_k$ even under $r = 2$ and weak MLRP.
  - Guru Guruganesh, Jon Schneider, and Joshua R. Wang (EC 2021), Tal Alon, Paul Dütting, and Inbal Talgam-Cohen (EC 2021/2023), and Matteo Castiglioni, Alberto Marchesi, and Nicola Gatti (EC 2022 / *JACM*, *Bayesian Agency* and *Designing Menus of Contracts Efficiently: The Power of Randomization*): establish hardness in **Bayesian (multi-type)** contract design (adverse selection + moral hazard, where deterministic menus are APX-hard while randomized menus are LP-tractable) or combinatorial-action settings (Dütting–Ezra–Feldman–Kesselheim). Distinct from single-type explicit-table two-stage CoNI contracts.
- **Existential theory of the reals:**
  - John Canny (STOC 1988), *Some Algebraic and Geometric Computations in PSPACE*, and Marcus Schaefer and Daniel Štefankovič (*Fixed Points, Nash Equilibria, and the Existential Theory of the Reals*): establish $\exists \mathbb{R} \subseteq \mathbf{PSPACE}$, supplying the upper bound in Proposition 1. Determining whether $\mathsf{CNI\text{-}UT}$ belongs to $\mathbf{NP}$ or is $\exists \mathbb{R}$-complete remains a natural follow-up beyond FRL-582's P-vs-NP-hard question.

### Local Solution Archive and Public Proof Registries
- Checked `FrontierRL-public/solutions/` for `FRL-582*`: zero matches (zero overlap with existing published solutions).
- Targeted searches across arXiv, OpenReview, ICML 2026 / PMLR 306, GitHub (`edensaig/adaptive-contracts`), Semantic Scholar, and public automated/formal proof registries (Hexagon, We-Solve, MathAudit) located no prior resolution, hardness proof, or Lean formalization of FRL-582.

---

## 2. Search Log (2026-12-23)

All 22 web searches below were executed on 2026-12-23:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Adaptive Contracts for Cost-Effective AI Delegation" Saig Garbuz Procaccia Talgam-Cohen Tucker-Foltz 2603.17212` | Confirmed arXiv:2603.17212 and ICML 2026 proceedings record. |
| 2 | `"2603.17212" OR "Adaptive Contracts for Cost-Effective AI Delegation" "negative inspection" OR "randomized" OR "NP-hard" OR "Theorem 5.3" OR "Theorem 5.5"` | Confirmed randomized inspection models and Theorem 5.3 / 5.5 structure. |
| 3 | `"Contract Design Beyond Hidden-Actions" Ezra Leonardi Russo 2402.16553 inspection OR complexity OR NP-hard` | Confirmed action-subset inspection model (submodular tractable; XOS/subadditive hard). |
| 4 | `"Anytime Contracts for AI Services" Velasevic Saig Mazumdar 2610.22781` | Confirmed two-router sequential stopping-time e-value model; distinct from CoNI. |
| 5 | `"committed negative inspection" OR "negative-inspection contract" OR ("committed inspection" contract "NP-hard" OR "polynomial time")` | Confirmed CoNI/UNI terminology originates in arXiv:2603.17212; no follow-up resolution found. |
| 6 | `"CoNI" "Adaptive Contracts for Cost-Effective AI Delegation" OR "2603.17212" "committed negative inspection"` | Confirmed exact CoNI definition ($t_{k, j} \le s_k$) in arXiv:2603.17212. |
| 7 | `"2603.17212" citing OR cited OR "follow-up" OR "Section 7" OR "open problem" OR "open question" 2026` | Returned arXiv/Semantic Scholar primary entries; no citing resolution found. |
| 8 | `"Hoefer" "Schewior" "Schmand" contract OR inspection OR "posterior" OR "quantile"` | Confirmed IJCAI 2021 / SIDMA 2024 probing with increasing precision and STACS 2025 exploration contracts; distinct models. |
| 9 | `"Eden Saig" OR "Jamie Tucker-Foltz" OR "Inbal Talgam-Cohen" "adaptive contracts" OR "inspection" 2026` | Checked author pages and ICML 2026 / OpenReview entries; no CoNI complexity resolution. |
| 10 | `"negative inspection" contract "NP-hard" OR "polynomial time" OR "MLRP" OR "monotone likelihood"` | Confirmed existing MLRP hardness in 2603.17212 requires violating MLRP (deterministic setting). |
| 11 | `"costly verification" OR "costly inspection" contract design "NP-hard" OR "complexity" 2024 2025 2026` | Confirmed complexity results in Ezra et al. and succinct/combinatorial contract literature; distinct models. |
| 12 | `site:arxiv.org "2603.17212" "Theorem 5.3" OR "Theorem 5.4" OR "Theorem 5.5" OR "Corollary 5.2" OR "Appendix D"` | Verified exact contents of Corollary 5.2 (CoMI LP), Theorems 5.3–5.5, and Appendix D.1 QCQP. |
| 13 | `"2603.17212" "Section 7" OR "Discussion" OR "Future Work" OR "polynomial" OR "open"` | Confirmed open directions in Section 7; no published resolution. |
| 14 | `site:arxiv.org "adaptive contracts" "AI delegation" OR "committed negative inspection" OR "CoNI" 2026` | Returned arXiv:2603.17212 only (March / July 2026). |
| 15 | `"Ball" "Kattwinkel" "Probabilistic Verification" OR "Costly Verification" contract OR "Townsend" "costly state verification" NP-hard` | Confirmed adverse-selection verification models; distinct from two-stage hidden-action CoNI. |
| 16 | `"Saig" "Talgam-Cohen" "Delegated Classification" OR "Pay-for-Performance" OR "Auditing" contract 2023 2024 2025 2026` | Checked NeurIPS 2023, NeurIPS 2024, and ICML 2026 papers by Saig and Talgam-Cohen; no follow-up resolving CoNI. |
| 17 | `"FRL-582" OR "CommittedNegativeInspection" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "negative inspection" OR "adaptive contracts"` | No public prior solution or formal-proof registry claim found. |
| 18 | `"2603.17212" "MLRP" OR "monotone likelihood" OR "deterministic" OR "Section 4" OR "Section 5"` | Confirmed Section 4 / Appendix F hardness and Section 5 / Appendix G randomized inspection taxonomy. |
| 19 | `"2603.17212" "CoMI" "CoNI" "UMI" "UNI"` | Verified exact taxonomy of all four randomized inspection variants in arXiv:2603.17212. |
| 20 | `"Castiglioni" "Marchesi" "Gatti" "randomized contracts" OR "Bayesian contract" NP-hard OR "exists R" OR "ETR"` | Confirmed Bayesian contract-menu complexity results; distinct multi-type model. |
| 21 | `"Dütting" "Roughgarden" "Talgam-Cohen" "complexity of contracts" OR "hidden-action" "NP-hard"` | Confirmed succinct outcome-space hardness (SODA 2020 / SICOMP 2021); distinct from explicit-table CoNI. |
| 22 | `"posterior" "quantile" "inspection" contract "Hoefer" OR "Schewior" OR "Schmand" OR "auditing" 2024 2025 2026` | Confirmed no overlapping posterior-quantile inspection contract hardness paper in 2024–2026. |

*(Additional targeted verification queries were also run on `PMLR 306` / `edensaig/adaptive-contracts`, `"2603.17212" "complexity" "CoNI"`, `"2603.17212" "Symmetric-ISOP"`, Alon–Dütting–Talgam-Cohen / Guruganesh–Schneider–Wang, Bernasconi–Castiglioni–Marchesi, and Canny 1988 / Schaefer–Štefankovič, all confirming the exact picture above with zero prior resolution of CoNI complexity.)*

---

## 3. Limitations

Web search cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived seminar notes, or non-public review threads. Direct text inspection of the full ICML 2026 proceedings PDF and companion repository files was limited to indexed excerpts and metadata. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature verification and priority confirmation remain pending.
