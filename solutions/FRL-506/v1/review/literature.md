# Literature and Novelty Audit · FRL-506

- **Audit date:** 2026-12-24
- **Question:** FRL-506 v1 (*"Can we decide the exact worst-case value across hidden environments?"*, Edition 2026.18)
- **Public archive overlap check:** `FrontierRL-public/solutions/FRL-506*` does not exist (zero overlap).
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Sources and Closely Related 2014–2026 Literature

### Primary Source (`memdpparity`)
- **Krishnendu Chatterjee, Laurent Doyen, Jean-François Raskin, and Ocan Sankur (2025).** *The Value Problem for Multiple-Environment MDPs with Parity Objective.* 52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025), LIPIcs Vol. 334, pp. 150:1–150:17 (extended version arXiv:2504.15960, `https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.150/LIPIcs.ICALP.2025.150.pdf`).
- **Closest theorems and exact gap:**
  - *Theorem 13 (p. 13):* Deciding whether the limit-sure parity value equals $1$ ($V_{\mathrm{uni}} = 1$) is `PSPACE`-complete in general and polynomial-time solvable for a fixed number of environments $|E|$; pure strategies suffice for value $1$, whereas randomization is required for values strictly below $1$.
  - *Theorem 17 (p. 16):* The quantitative $\varepsilon$-gap problem (deciding whether $V_{\mathrm{uni}} \ge \lambda$ or $V_{\mathrm{uni}} \le \lambda - \varepsilon$) is decidable in `2EXPSPACE`.
  - *Section 5 (final paragraph after Theorem 17, p. 16):* Explicitly leaves open the decidability of the **exact** value comparison $V_{\mathrm{uni}} \ge \lambda$ without a precision promise $\varepsilon > 0$.

### Direct 2026 MEMDP Follow-Ups and Survey

1. **Benjamin Bordais and Jean-François Raskin (2026).** *Multi-Environment MDPs with Prior and Universal Semantics.* 53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026), LIPIcs Vol. 374, pp. 171:1–171:15 (arXiv:2602.10938, `https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.171/LIPIcs.ICALP.2026.171.pdf`).
   - **Closest results:** *Theorem 11 (p. 10)* proves that the universal parity value equals the infimum of prior values over all priors on $E$. *Theorem 15 (p. 11)* improves the quantitative $\varepsilon$-gap problem to `EXPSPACE` for binary transition probabilities and `PSPACE` for unary probabilities, exploiting non-increasing belief entropy under prior semantics.
   - **Exact mismatch:** Resolves only the $\varepsilon$-gap (approximation) problem, not exact comparison $V_{\mathrm{uni}} \ge \lambda$ or $V_{\mathrm{prior}}(\mu) \ge \lambda$. Notably, our Corollary 1(4) shows that even under the fixed uniform prior $\mu^*(e) = \frac{1}{16}$ (within the non-increasing belief-entropy subclass), exact threshold comparison is already undecidable.

2. **Jean-François Raskin (2026).** *An Introduction to Multi-Environment Markov Decision Processes.* 37th International Conference on Concurrency Theory (CONCUR 2026), LIPIcs Vol. 391, pp. 4:1–4:17 (`https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.4/LIPIcs.CONCUR.2026.4.pdf`).
   - **Closest results:** Invited survey covering qualitative and quantitative problems in MEMDPs. Section 2.5 (Problem 9, pp. 6–7) and Section 3.3 (p. 10) formulate value-threshold / gap problems and explicitly flag exact comparison even for the simpler **reachability** objective (using state-history-only strategies $\sigma : S^+ \to \Delta(A)$).
   - **Exact mismatch:** Does not resolve exact threshold decidability. Our Theorem 1 and Corollary 1(3) directly settle Raskin's exact-comparison problem for reachability under state-history-only strategies as well as full state-action-history strategies.

3. **Léonard Brice, Filip Cano, Krishnendu Chatterjee, Thomas A. Henzinger, and Stefanie Muroya (2026).** *Multi-Environment POMDPs with Finite-Horizon Objectives.* NeurIPS 2026, arXiv:2605.07537v2 (`https://arxiv.org/pdf/2605.07537v2`).
   - **Closest results:** *Theorem 1 (p. 7)* proves that both exact and approximate **finite-horizon** threshold problems for multi-environment POMDPs are `PSPACE`-complete, and mixtures of at most $|E|$ deterministic policies suffice.
   - **Exact mismatch:** Strictly restricted to **finite-horizon** objectives, where unbounded-horizon counter simulation cannot occur.

4. **Eline M. Bovy, Caleb Probine, Marnix Suilen, Ufuk Topcu, and Nils Jansen (2025).** *Multi-Environment POMDPs: Discrete Model Uncertainty Under Partial Observability.* NeurIPS 2025, arXiv:2510.23744 (`https://arxiv.org/abs/2510.23744`).
   - **Closest results:** Introduces adversarial-belief POMDPs (AB-POMDPs) and exact/approximate point-based algorithms (AB-HSVI) for discounted/finite-horizon ME-POMDPs.
   - **Exact mismatch:** Studies algorithmic synthesis for partially observable discounted/finite-horizon ME-POMDPs, not undecidability of exact unbounded-horizon reachability/parity thresholds in fully observable MEMDPs.

5. **Foundational and Qualitative MEMDP Literature:**
   - **Jean-François Raskin and Ocan Sankur (2014).** *Multiple-Environment Markov Decision Processes.* FSTTCS 2014, LIPIcs Vol. 29, pp. 531–543 (`https://drops.dagstuhl.de/storage/00lipics/lipics-vol029-fsttcs2014/LIPIcs.FSTTCS.2014.531/LIPIcs.FSTTCS.2014.531.pdf`). *Theorems 16–17 (p. 11)* prove decidability and `NP`-hardness of the two-environment reachability gap problem (with environment-specific thresholds), leaving exact unbounded-horizon comparison open.
   - **Marck van der Vegt, Nils Jansen, and Sebastian Junges (2023/2024)** (*Robust Almost-Sure Reachability in Multi-Environment MDPs*) and **Marnix Suilen, Marck van der Vegt, and Sebastian Junges (2024/2025)** (*A PSPACE Algorithm for Almost-Sure Rabin Objectives in Multi-Environment MDPs*): address qualitative almost-sure (`= 1`) objectives (`PSPACE`-complete), not quantitative interior thresholds $\lambda \in (0, 1)$.

### Closest Adjacent Undecidability Result: Non-Rectangular Robust MDPs (`robustpolytope`)

- **Marnix Suilen and Guillermo A. Pérez (2026).** *The Complete Computational Complexity of Discounted Robust Markov Decision Processes.* arXiv:2612.22698v1 (2026-12-14, 44 pp., `https://arxiv.org/pdf/2612.22698v1`).
- **Closest results:** Classifies discounted robust MDPs by rectangularity (`P`-complete for $(s, a)$-rectangular, `PosSLP`-complete for $s$-rectangular, and **co-r.e.-complete / undecidable** for non-rectangular rational convex polytopes with two actions and a fixed discount factor); *Corollary 46 (p. 39)* and *Lemma 36 (p. 33)* extend undecidability to exact static robust reachability and parity thresholds over general non-rectangular rational polytopes.
- **Exact mismatch (explicitly noted in `question.json`, `FRL-506-E6`):** Suilen and Pérez's hardness construction exploits a **continuum** of transition kernels defined by coupled linear constraints (a non-rectangular convex polytope). By contrast, an MEMDP specifies an explicit **finite** list $E$ of individual transition kernels. A finite-list MEMDP is a strict special case (finite set of vertices rather than a general polytope), and indeed our Theorem 1 proves $\Pi_1^0$-completeness already with a fixed constant **$|E| = 16$** explicit kernels, pure reachability, and even under a single fixed uniform prior $\mu^*$.

### Classical POMDP and Probabilistic Automata Undecidability

- **Probabilistic finite automata and general POMDPs:** Paz (1971), Condon and Lipton (1989), Madani, Hanks, and Condon (AAAI 1999 / AIJ 2003, *On the Undecidability of Probabilistic Planning and Infinite-Horizon Partially Observable Markov Decision Problems*), Gimbert and Oualhadj (ICALP 2010, *Probabilistic Automata on Finite Words: Decidable and Undecidable Problems*), and Chatterjee, Chmelik, and Tracol (JACM 2016, *What is Decidable about Partially Observable Markov Decision Processes with $\omega$-Regular Objectives*) establish undecidability of threshold and value-1 problems for general PFAs and POMDPs.
- **Why those proofs do not apply to MEMDPs:** In general POMDPs, hidden state transitions can obscure or reset state identity arbitrarily, allowing belief entropy to increase and making even qualitative value-1 reachability and quantitative $\varepsilon$-gap approximation undecidable. In MEMDPs, physical states are fully observable and the hidden environment $e \in E$ is chosen once and fixed forever—so belief entropy never increases, value-1 parity is `PSPACE`-complete (`P` for fixed $|E|$), and the $\varepsilon$-gap problem is decidable. Achieving exact-threshold undecidability inside this restricted model requires the non-decaying two-phase quadratic-drift construction and finite primal-compensation gadget of `manuscript.md`.

### Public Automated/Formal Proof Registries
- Targeted searches for `FRL-506`, `MEMDPThreshold506`, and MEMDP undecidability claims across arXiv, DBLP, LIPIcs, and public formal-proof registries returned no prior published proof, disproof, or Lean formalization.

---

## 2. Search Log (2026-12-24)

All queries below were executed on 2026-12-24 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"The Value Problem for Multiple-Environment MDPs with Parity Objective" Chatterjee Doyen Raskin Sankur ICALP 2025` | Confirmed ICALP 2025 (LIPIcs 334:150) / arXiv:2504.15960; value-1 `PSPACE`-complete (`P` for fixed $|E|$), gap problem in `2EXPSPACE`. |
| 2 | `"Multi-Environment MDPs with Prior and Universal Semantics" Bordais Raskin ICALP 2026` | Confirmed ICALP 2026 (LIPIcs 374:171) / arXiv:2602.10938; universal value $= \inf_\mu$ prior value, gap problem in `EXPSPACE` / `PSPACE` (unary). |
| 3 | `"An Introduction to Multi-Environment Markov Decision Processes" Raskin CONCUR 2026 "Problem 9" OR undecidable` | Confirmed CONCUR 2026 (LIPIcs 391:4) survey and Problem 9 value-threshold/gap framing; no undecidability resolution reported. |
| 4 | `"The Complete Computational Complexity of Discounted Robust Markov Decision Processes" Suilen Perez 2612.22698` | Confirmed arXiv:2612.22698 (Dec 2026); co-r.e.-complete for continuous non-rectangular rational polytopes, not finite-list MEMDPs. |
| 5 | `"Multiple-Environment" OR "Multi-Environment" MDP "undecidable" OR "undecidability" reachability OR parity threshold OR value` | Literature contrasts MEMDPs' decidable qualitative/gap problems against POMDP undecidability; no exact-threshold undecidability proof for MEMDPs found. |
| 6 | `"Multi-Environment POMDPs with Finite-Horizon Objectives" Brice Cano Chatterjee Henzinger Muroya 2605.07537` | Confirmed NeurIPS 2026 / arXiv:2605.07537 (`PSPACE`-complete for finite-horizon ME-POMDPs only). |
| 7 | `"exact" "threshold" ("MEMDP" OR "MEMDPs" OR "multi-environment MDP" OR "multiple-environment MDP") undecidable OR decidable` | Confirmed `NP`-hardness of quantitative reachability in 2-env MEMDPs and open status of exact quantitative value comparison. |
| 8 | `"Raskin" ("MEMDP" OR "multi-environment") 2025 OR 2026 "exact" OR "open problem" OR "Problem 9" OR "undecidable"` | Confirmed CONCUR 2026 and ICALP 2026 results only; no follow-up resolving exact comparison. |
| 9 | `"Benjamin Bordais" "Raskin" 2025 OR 2026 "MEMDP" OR "multi-environment" OR "exact threshold" OR "undecidable"` | Confirmed arXiv:2602.10938 / ICALP 2026 only; no exact-threshold undecidability paper. |
| 10 | `"Ocan Sankur" OR "Laurent Doyen" "MEMDP" OR "multiple-environment" 2025 OR 2026 undecidable OR threshold` | Confirmed ICALP 2025 / arXiv:2504.15960 only; no subsequent undecidability proof. |
| 11 | `"prior semantics" "multi-environment" OR "MEMDP" undecidable OR decidable threshold OR reachability` | Confirmed prior-MEMDP gap decidability via non-increasing belief entropy; no exact-threshold undecidability result located. |
| 12 | `"Suilen" "Perez" "2612.22698" "MEMDP" OR "multi-environment" OR "non-rectangular" OR "polytope" OR "Corollary 46"` | Returned empty match on combined string; rerun cleanly as query #18. |
| 13 | `"2504.15960" OR "ICALP.2025.150" citing OR cited OR 2026` | Returned ICALP 2025 and arXiv:2504.15960 records; no citing exact-threshold disproof surfaced. |
| 14 | `"2602.10938" OR "ICALP.2026.171" OR "CONCUR.2026.4" citing OR cited OR "exact" OR "undecidable"` | Confirmed LIPIcs 374:171 and LIPIcs 391:4 records; no citing resolution found. |
| 15 | `"Multiple-Environment Markov Decision Processes" Raskin Sankur "FSTTCS 2014" exact threshold OR undecidable` | Confirmed FSTTCS 2014 `NP`-hardness and gap decidability for 2-environment reachability. |
| 16 | `("Bayesian MDP" OR "hidden-model MDP" OR "mixture of MDPs" OR "finite family of MDPs") "undecidable" reachability OR threshold` | Confirmed general POMDP undecidability background; no exact-threshold undecidability result for finite-environment MDPs found. |
| 17 | `"belief entropy" POMDP "undecidable" OR "Minsky" OR "exact threshold" 2025 OR 2026` | Confirmed Madani–Hanks–Condon (1999) for general POMDPs and non-increasing belief-entropy decidable gap fragments; no MEMDP exact-threshold disproof. |
| 18 | `"Suilen" "Pérez" "non-rectangular" "undecidable" OR "co-r.e." OR "2612.22698"` | Confirmed arXiv:2612.22698 co-r.e.-completeness for continuous non-rectangular polytope RMDPs. |
| 19 | `"Jean-François Raskin" 2026 "MEMDP" OR "Multi-Environment" publications OR arxiv` | Checked Raskin's 2026 MEMDP publications (ICALP 2026, CONCUR 2026); no later exact-threshold undecidability paper. |
| 20 | `site:arxiv.org ("multi-environment MDP" OR "multiple-environment MDP" OR "MEMDP" OR "MEMDPs") 2025 OR 2026` | Enumerated 2025–2026 arXiv MEMDP/MEPOMDP corpus (`2504.15960`, `2510.23744`, `2602.10938`, `2605.07537`); none resolves FRL-506. |
| 21 | `"van der Vegt" OR "Sebastian Junges" OR "Alexander Bork" OR "Tobias Winkler" "MEMDP" OR "multi-environment" 2024 2025 2026` | Confirmed qualitative almost-sure reachability / Rabin `PSPACE` papers only. |
| 22 | `"Madani" "Hanks" "Condon" "POMDP" undecidable OR "Gimbert" "Oualhadj" probabilistic automata undecidable` | Verified classical POMDP / PFA undecidability results and their dependence on hidden state transitions. |
| 23 | `"Chatterjee" "Chmelik" "Tracol" POMDP undecidable OR "Fijalkow" probabilistic automata threshold undecidable` | Verified classical POMDP $\omega$-regular and PFA threshold undecidability models. |
| 24 | `"non-rectangular" "robust MDP" OR "robust Markov decision" "undecidable" "Suilen" OR "Wiesemann" OR "Mannor"` | Confirmed Wiesemann/Mannor rectangularity landscape and Suilen–Pérez (2026) continuous polytope undecidability. |
| 25 | `"FRL-506" OR "MEMDPThreshold506"` | Zero prior mathematical proof/disproof claims found. |
| 26 | `"Minsky machine" "multi-environment" OR "MEMDP" OR "non-rectangular" MDP undecidable` | No published Minsky-machine reduction to finite-list MEMDPs located. |
| 27 | `"Bovy" "Probine" "Suilen" "2510.23744" "undecidable" OR "exact" OR "MEMDP"` | Confirmed NeurIPS 2025 ME-POMDP / AB-HSVI paper does not address MEMDP exact-threshold undecidability. |
| 28 | `"van der Vegt" "Junges" "Multi-Environment" OR "MEMDP" "quantitative" OR "undecidable" OR "threshold"` | Confirmed almost-sure reachability and Rabin `PSPACE` scope. |
| 29 | `"Guillermo A. Pérez" OR "Marnix Suilen" 2026 "MEMDP" OR "Multi-Environment" OR "undecidable"` | Confirmed Suilen–Pérez non-rectangular RMDP work and qualitative MEMDP papers only. |
| 30 | `"Krishnendu Chatterjee" 2025 OR 2026 "Multi-Environment" OR "Multiple-Environment" OR "MEMDP"` | Confirmed ICALP 2025 (`2504.15960`) and NeurIPS 2026 finite-horizon ME-POMDPs (`2605.07537`) only. |
| 31 | `"Chatterjee" "Doyen" "Raskin" "Sankur" "exact" OR "open" OR "Theorem 17" "2504.15960"` | Confirmed ICALP 2025 Theorem 17 (`2EXPSPACE` gap problem) leaves exact decidability of the general value problem open. |

*(One intermediate registry query with nested parentheses returned an empty tool error and was rerun cleanly as query #25; one broad pMDP query returned no specific matching paper.)*

---

## 3. Limitations

Web indexing cannot rule out private preprints, unindexed submissions currently under double-blind conference review, thesis drafts, or unpublished seminar notes. Direct PDF full-text verification of `arXiv:2612.22698v1` and `LIPIcs.CONCUR.2026.4` relied on frozen catalogue metadata (`question.json`) together with indexed abstracts and bibliographic summaries. Accordingly, this audit records that **no matching prior resolution was located as of December 24, 2026**, while independent human literature verification and priority confirmation remain pending.
