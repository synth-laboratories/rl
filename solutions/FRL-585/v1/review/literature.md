# Literature and Novelty Audit · FRL-585

- **Audit date:** 2026-12-23
- **Question:** FRL-585 v1 (*"Is RAW-UCB nearly minimax when related tasks share a depletion clock?"*, Edition `2026.24`, Conjecture)
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Sources and Related Literature

### Primary Source (`genaltigraphrotting`)
- **Gianmarco Genalti, Marco Mussi, Nicola Gatti, Marcello Restelli, Matteo Castiglioni, and Alberto Maria Metelli (2024 / 2026).** *Bridging Rested and Restless Bandits with Graph-Triggering: Rising and Rotting.* Preprint arXiv:2409.05980v1 (submitted 2024-09-09); revised May 2026 and published in *Journal of Machine Learning Research*, 27(151):1–46, June 2026 (`https://arxiv.org/abs/2409.05980`, `https://jmlr.org/papers/volume27/24-1466/24-1466.pdf`).
- **Status of the conjecture in the June 2026 archival publication:**
  - *Section 4.2.1 ("Comparison with Known Results from Literature", p. 20)* explicitly leaves both the main conjecture and the clique-size artifact open verbatim in the June 2026 JMLR archival text:
    > *"We conjecture that RAW-UCB is actually nearly-optimal also in the intermediate Rotting GTB instances with block-diagonal connectivity matrices, and this claim is supported by the fact that there is no room for improvement in either of the two contributions in the corner cases. We also conjecture that the dependence on $\sum_{C_m \in \mathcal{C}_G} |C_m|^2$ may be an artifact of the analysis, being the output of a delicate pigeonhole principle argument..."*
  - *Theorem 10 (Section 4.2.1, p. 19; Appendix C.1, pp. 40–41)* reports an upper bound for RAW-UCB on block-diagonal Rotting GTBs that retains a quadratic clique-size factor $\sum_{C_m} |C_m|^2$ (and does not recover the optimal rested or restless corner bounds by specialization) and establishes no matching minimax lower bound for intermediate block-diagonal graphs.
  - *Theorem 11 (Section 4.2.2, p. 20)* proves a complementary $\Omega(T)$ lower bound ($\ge T / 12$) whenever the trigger graph is *not* block-diagonal, and Theorem 8 (Appendix C) establishes NP-hardness of computing the offline optimal policy for general rotting graphs.

### Foundational RAW-UCB Reference (`seznecraw`)
- **Julien Seznec, Pierre Ménard, Alessandro Lazaric, and Michal Valko (2020).** *A single algorithm for both restless and rested rotting bandits.* AISTATS 2020, PMLR 108 (10 pp.; `https://proceedings.mlr.press/v108/seznec20a/seznec20a.pdf`; also cross-listed on arXiv:2604.21432).
- **Exact mismatch:** Introduces RAW-UCB (Algorithm 1) and proves near-optimality exclusively at the two extreme endpoints:
  - *Restless single-block endpoint (Section 4, Proposition 3 & Theorem 1, p. 5):* calendar-time rotting ($M = 1$ single block of size $K$) with means in $[-V_T, 0]$ and a positive variation threshold in the lower bound.
  - *Rested independent-clocks endpoint (Section 5, Proposition 6, p. 7):* $M = K$ singleton blocks ($K_{\mathrm{ns}} = 0$), requiring a bounded one-step decrement condition.
  - Neither paper treats intermediate block-diagonal partitions ($2 \le M < K$ with both nonsingleton and singleton or heterogeneous blocks) or establishes a graph-sensitive minimax lower bound matching RAW-UCB uniformly over $(\mathcal{C}, T, v)$.

### Direct 2024–2026 Follow-Up and Adjacent Literature Checked

1. **Gianmarco Genalti, Marco Mussi, Nicola Gatti, Marcello Restelli, Matteo Castiglioni, and Alberto Maria Metelli (2024).** *Graph-Triggered Rising Bandits.* ICML 2024 (PMLR).
   - **Mismatch:** Conference precursor restricted exclusively to *rising* (nondecreasing) rewards; does not treat rotting bandits or RAW-UCB.
2. **Cristiano Migali, Marco Mussi, Gianmarco Genalti, and Alberto Maria Metelli (2025).** *Tightening Regret Lower and Upper Bounds in Restless Rising Bandits.* NeurIPS 2025.
   - **Mismatch:** Studies *restless rising* (and rising concave) bandits with Rising Concave Budgeted Exploration (RC-BE), not block-diagonal rotting bandits or RAW-UCB.
3. **Ryoma Sato and Shinji Ito (2025).** *Influential Bandits: Pulling an Arm May Change the Environment.* arXiv:2504.08200 (April 2025).
   - **Mismatch:** Models inter-arm influence via an unknown symmetric positive semi-definite interaction matrix driving cumulative persistent loss shifts, proving an algorithm-independent $\Omega(T)$ lower bound and an $\Omega(T^2/\log^2 T)$ lower bound for LCB. Distinct linear-influence model; does not analyze RAW-UCB or block-diagonal rotting clocks.
4. **Jung-Hun Kim, Milan Vojnovic, and Se-Young Yun (2022, 2024).** *Rotting Infinitely Many-Armed Bandits* (ICML 2022) and *An Adaptive Approach for Infinitely Many-armed Bandits under Generalized Rotting Constraints* (NeurIPS 2024).
   - **Mismatch:** Studies infinitely many-armed *rested* rotting bandits under slow- and abrupt-rotting constraints using threshold/sliding-window UCB; does not study finite-$K$ block-diagonal shared-clock partitions or RAW-UCB minimaxity.
5. **Zirui Liu, Mengfan Xu, Juan Zhai, Shenglong Yao, and Shiqing Ma (2026).** *CAROL: Context-Aware Online Learning for Fuzzer Scheduling.* arXiv (September 2026).
   - **Mismatch:** Applied ensemble-fuzzing scheduler referencing RAW-UCB's horizon/uncertainty design; contains no theoretical minimax analysis for shared-clock rotting bandits.
6. **Classical nonstationary and rotting bandit foundations:**
   - **Omar Besbes, Yonatan Gur, and Assaf Zeevi (NIPS 2014; *Stochastic Systems* 2019),** *Stochastic Multi-Armed-Bandit Problem with Non-Stationary Rewards*: introduces the variation-budget minimax rate $\Theta((K V_T)^{1/3} T^{2/3})$ for restless nonstationary bandits (single global clock, non-monotonic rewards).
   - **Hoda Heidari, Michael Kearns, and Aaron Roth (IJCAI 2016),** *Tight Policy Regret Bounds for Improving and Decaying Bandits*: deterministic rested improving/decaying policy regret.
   - **Nir Levine, Koby Crammer, and Shie Mannor (NIPS 2017),** *Rotting Bandits*: introduces stochastic rested rotting bandits.
   - **Julien Seznec, Andrea Locatelli, Alexandra Carpentier, Alessandro Lazaric, and Michal Valko (AISTATS 2019),** *Rotting bandits are no harder than stochastic ones*: introduces FEWA for rested rotting bandits.
   - **Alberto Maria Metelli et al. (ICML 2022),** *Stochastic Rising Bandits*: studies monotonic nondecreasing rewards (rested/restless rising).

### Public Repositories and Proof Registries
- Checked the public solutions archive (`FrontierRL-public/solutions/`): zero overlap (no solution exists for `FRL-585` or related entries `FRL-220`, `FRL-369`, `FRL-408`, `FRL-503`, `FRL-504`).
- Targeted web queries across arXiv, JMLR, PMLR, OpenReview, DBLP, Semantic Scholar, and public proof registries (Hexagon, We-Solve, MathAudit) located no prior published proof or Lean formalization of FRL-585.

---

## 2. Search Log (2026-12-23)

All 21 web queries below were executed on 2026-12-23:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Bridging Rested and Restless Bandits with Graph-Triggering" Genalti Mussi Gatti Restelli Castiglioni Metelli` | Confirmed JMLR 27(151):1–46 (June 2026) and ICML 2024 rising-only precursor. |
| 2 | `"2409.05980" OR "24-1466" "RAW-UCB" "block-diagonal" OR "minimax" OR "rotting"` | Confirmed arXiv:2409.05980 / JMLR 24-1466 analyzes RAW-UCB on block-diagonal matrices. |
| 3 | `"RAW-UCB" "rotting bandits" "graph" OR "shared clock" OR "depletion" OR "block-diagonal" 2024 2025 2026` | Returned only Genalti et al. (2024/2026) and Seznec et al. (2020). |
| 4 | `"Graph-Triggering" "rotting" OR "rising" bandit 2025 2026 cited OR citing OR "Genalti"` | Confirmed JMLR 2026 journal publication; no citing resolution of the rotting conjecture. |
| 5 | `"24-1466" "Theorem 10" OR "Section 4.2.1" OR "Appendix C.1" OR "conjecture" "RAW-UCB"` | Confirmed Theorem 10 gives graph-blind RAW-UCB upper bound on block-diagonal matrices. |
| 6 | `"Gianmarco Genalti" OR "Marco Mussi" OR "Alberto Maria Metelli" "rotting" 2025 2026` | Checked author profiles/publications through 2026; only JMLR 2026 paper addresses rotting GTBs. |
| 7 | `"rotting bandits" "lower bound" "variation" OR "block" OR "clique" OR "graph" 2023 2024 2025 2026` | Returned Genalti et al. (2024/2026) $\Omega(T)$ lower bound for non-block-diagonal graphs only. |
| 8 | `"RAW-UCB" "lower bound" OR "minimax" OR "near-optimal" OR "nearly optimal" 2020 2021 2022 2023 2024 2025 2026` | Confirmed Seznec et al. (2020) proves near-optimality only at the rested and restless endpoints. |
| 9 | `site:arxiv.org "rotting bandits" 2024 OR 2025 OR 2026` | Surfaced arXiv:2504.08200 (*Influential Bandits*, April 2025); no resolution of FRL-585. |
| 10 | `site:arxiv.org "graph-triggered" OR "graph-triggering" bandit 2024 OR 2025 OR 2026` | Returned arXiv:2409.05980 only. |
| 11 | `"A single algorithm for both restless and rested rotting bandits" Seznec "block" OR "graph" OR "clique" OR "cited" 2024 2025 2026` | Confirmed AISTATS 2020 scope (rested and restless endpoints only). |
| 12 | `"FRL-585" OR "RottingRAW585" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "RAW-UCB" OR "rotting bandits"` | No public prior solution or formal-proof registry entry found. |
| 13 | `"2504.08200" "Influential Bandits" "rotting" OR "RAW-UCB" OR "block" OR "lower bound"` | Verified Sato & Ito (April 2025) studies unknown symmetric PSD interaction matrices with $\Omega(T)$ general lower bound and $\Omega(T^2/\log^2 T)$ LCB lower bound; distinct model. |
| 14 | `"24-1466" "Comparison with Known Results from Literature" OR "conjecture" OR "open" OR "lower bound" "rotting"` | Retrieved verbatim text of Section 4.2.1 in JMLR 27(151) (2026) confirming both conjectures (RAW-UCB near-optimality and $\sum |C_m|^2$ artifact) remained open at publication. |
| 15 | `"2409.05980" "cited by" OR "citations" OR "semanticscholar" OR "dblp" OR "openalex"` | Confirmed DBLP `journals/corr/abs-2409-05980` and DOI `10.48550/ARXIV.2409.05980`; no citing resolution surfaced. |
| 16 | `"Graph-Triggered Rising Bandits" Genalti "cited by" OR "citations" 2025 2026` | Identified Migali, Mussi, Genalti, Metelli (NeurIPS 2025, restless rising bandits) and JMLR 2026 archival version. |
| 17 | `"rotting bandits" "RAW-UCB" 2023 OR 2024 OR 2025 OR 2026 "regret"` | No new theoretical minimax bound for RAW-UCB on block-diagonal graphs located. |
| 18 | `"rotting" "non-stationary" bandit "cliques" OR "block-diagonal" OR "partition" OR "cluster" "lower bound"` | Returned only Genalti et al. (2024/2026) non-block-diagonal $\Omega(T)$ lower bound and classical rotting papers. |
| 19 | `site:arxiv.org "RAW-UCB" 2024 OR 2025 OR 2026` | Surfaced arXiv:2604.21432 (Seznec et al. archive listing) and *CAROL: Context-Aware Online Learning for Fuzzer Scheduling* (Sept 2026). |
| 20 | `"CAROL: Context-Aware Online Learning for Fuzzer Scheduling" "RAW-UCB" arxiv` | Confirmed Liu et al. (Sept 2026) is an applied ensemble-fuzzing paper, unrelated to block-diagonal rotting minimaxity. |
| 21 | `"24-1466" OR "Bridging Rested and Restless Bandits with Graph-Triggering" "Theorem 11" OR "Appendix C" OR "C_m^2" OR "sum_{C_m"` | Confirmed Theorem 11 proves $\ge T/12$ regret on non-block-diagonal graphs and Appendix C covers rotting proofs and Theorem 8 NP-hardness. |

*(Additional background verification queries were also run on Besbes, Gur & Zeevi 2014/2019, Heidari, Kearns & Roth 2016, Levine, Crammer & Mannor 2017, Seznec et al. 2019/2020, Kim, Vojnovic & Yun 2022/2024, and `arXiv:2604.21432` to confirm bibliographic accuracy.)*

---

## 3. Limitations

Web search cannot rule out private working manuscripts, unindexed conference submissions under blind review, unpublished doctoral theses, or non-public correspondence after June 2026. Direct text inspection of `24-1466.pdf` beyond indexed JMLR summaries and the verified verbatim Section 4.2.1 excerpt relied on grounded search excerpts and the frozen catalogue record. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature review and priority confirmation remain pending.
