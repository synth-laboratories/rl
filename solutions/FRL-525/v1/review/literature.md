# Literature and Novelty Audit · FRL-525

- **Audit date:** 2026-12-23
- **Question:** FRL-525 v1 (*"Can exact truthfulness coexist with low regret under noisy rewards?"*, Edition 2026.19)
- **Public solution archive check:** Zero overlap in `FrontierRL-public/solutions/` (no `FRL-525*` entries present).
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related 2024–2026 Literature

### Primary Source (`strategiccontexts`)
- **Thomas Kleine Buening, Aadirupa Saha, Christos Dimitrakakis, and Haifeng Xu (2024).** *Strategic Linear Contextual Bandits.* arXiv:2406.00551v1 (2024-06-01, p. 6), revised September 2024; published in *Advances in Neural Information Processing Systems 37 (NeurIPS 2024)*, 38 pp., DBLP `conf/nips/BueningSDX24`, OpenReview `vVw0Xq0qFr` (`https://arxiv.org/abs/2406.00551`, `https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf`).
- **Closest theorems and exact gap:**
  - *End of Section 3.3 (p. 5) and Appendix A (pp. 14–15; p. 6 of v1 preprint):* Explicitly conjectures that under noisy rewards, exact truthfulness ($\sigma^\star \in \operatorname{NE}(M_T)$) and sublinear regret cannot coexist without monetary transfers.
  - *Appendix A, Lemma A.1 (p. 14):* Establishes exact weak-dominance truthfulness and regret at most $K + 1$ at every Nash equilibrium **only in the noiseless regime** ($\xi_t \equiv 0$) with known $\theta^*$.
  - *Theorem 4.1 (p. 6, known $\theta^*$, GGTM) and Theorem 5.1 (p. 9, unknown $\theta^*$, OptGTM):* Under noisy rewards, both mechanisms achieve only **approximate** truthful Nash equilibria (with permitted unilateral gain scaling sublinearly with the horizon $T$, e.g. $\widetilde{O}(\sqrt{KT})$ or $\widetilde{O}(d\sqrt{KT})$) under optimistic/over-reporting assumptions (`Assumption 1`). The paper's negative baseline results (`Section 3.3`) show linear regret for naive non-strategic algorithms (such as LinUCB), **not** an impossibility across all measurable randomized mechanisms enforcing exact truthful Nash equilibrium.

### Direct 2025–2026 Follow-Up (`cobravtwo`)
- **Arun Verma, Indrajit Saha, Aadirupa Saha, Daniela Rus, Makoto Yokoo, and Bryan Kian Hsiang Low (2025–2026).** *COBRA: Contextual Bandit Algorithm for Ensuring Truthful Strategic Agents.* arXiv:2505.23720v2 (2026, 44 pp.; ICLR 2026 / Workshop on AI for Mechanism Design and Strategic Decision Making) (`https://arxiv.org/abs/2505.23720`).
- **Closest results and exact mismatch:** Theorem 4 (p. 10) and Definition 3 (p. 4) design a transfer-free contextual bandit algorithm achieving sublinear regret under truthful reporting and bounded manipulation gains under strategic over-reporting. However, like OptGTM, COBRA permits a **positive unilateral gain** (approximate incentive compatibility rather than exact Nash equilibrium) and restricts its deviation guarantee to over-reporting with valid optimism and no elimination of a truthful arm. It neither proves nor disproves the exact truthfulness vs. sublinear regret conjecture.

### Adjacent 2024–2026 Strategic Bandit and Mechanism Design Works

1. **Yiting Hu and Lingjie Duan (2025).** *Truthful mechanisms for linear bandit games with private contexts.* arXiv:2501.03865; presented at *AAMAS 2025* (`https://arxiv.org/abs/2501.03865`).
   - **Closest result:** Proves standard UCB/Thompson Sampling suffer linear regret under private context misreporting, and constructs an LP-based mechanism achieving exact truthfulness and $O(\ln T)$ frequentist regret.
   - **Exact mismatch:** Agents are **non-repeated myopic arrivals** (e.g., clinical trial patients arriving once) whose utility is their own single-round treatment outcome rather than a persistent arm's cumulative selection count over $T$ rounds. Because each agent cares about true treatment quality given its own private context, aligning recommendations with single-round optimal treatments is structurally compatible with exact IC—the opposite of FRL-525's persistent sellers maximizing selection frequency.

2. **Ahmed Ben Yahmed, Clément Calauzènes, and Vianney Perchet (2024).** *Strategic Multi-Armed Bandit Problems Under Debt-Free Reporting.* *NeurIPS 2024* (building on **Mark Braverman, Jieming Mao, Jon Schneider, and S. Matthew Weinberg**, *Multi-Armed Bandit Problems with Strategic Arms*, COLT 2019, PMLR 99:383–416, and **Zhe Feng, David C. Parkes, and Haifeng Xu**, *The Intrinsic Robustness of Stochastic Bandits to Strategic Manipulation*, ICML 2020, PMLR 119:3092–3101).
   - **Exact mismatch:** Studies non-contextual strategic arms that strategically withhold or modify *observed rewards* (effectively making monetary/reward transfers to the principal) rather than reporting private contexts without transfers while the true reward law remains invariant.

3. **Thomas Kleine Buening, Jiarui Gan, Debmalya Mandal, and Marta Kwiatkowska (2025).** *Strategyproof Reinforcement Learning from Human Feedback.* arXiv:2503.09561; *NeurIPS 2025* (`https://arxiv.org/abs/2503.09561`).
   - **Exact mismatch:** Proves a factor-$k$ welfare/strategyproofness trade-off for multi-labeler preference aggregation in RLHF/MDPs (and proposes an approximately strategyproof Pessimistic Median of MLEs); different game, utility model, and feedback structure.

4. **Rupert Freeman, David M. Pennock, Chara Podimata, and Jennifer Wortman Vaughan (2020).** *No-Regret and Incentive-Compatible Online Learning.* *ICML 2020*, PMLR 119.
   - **Exact mismatch:** Uses budget-balanced wagering mechanisms / proper scoring rules to aggregate probabilistic forecasts from strategic experts, primarily for myopic experts in full-information or wagering-payoff settings—not contextual bandits with selection-count utility and unknown sub-Gaussian reward noise laws.

5. **Yishay Mansour, Aleksandrs Slivkins, and Vasilis Syrgkanis (2015 / 2020).** *Bayesian Incentive-Compatible Bandit Exploration.* *ACM EC 2015*; *Operations Research* 2020.
   - **Exact mismatch:** Information design / Bayesian incentive compatibility (BIC) for myopic non-repeated agents deciding whether to follow a platform's arm recommendation under a known common prior, rather than repeated strategic arms reporting private contexts under exact Nash equilibrium over worst-case deterministic context sequences.

6. **Jinshuo Dong, Aaron Roth, Zachary Schutzman, Bo Waggoner, and Zhiwei Steven Wu (2018).** *Strategic Classification from Revealed Preferences.* *ACM EC 2018*.
   - **Exact mismatch:** Costly feature modification by arriving agents against a linear classifier (Stackelberg regret), rather than costless context reporting by persistent arms with noisy bandit feedback.

7. **Other 2025–2026 works by the source authors (checked for cross-resolution):**
   - Thomas Kleine Buening et al. (2025–2026): *Causal Imitation Learning* (arXiv:2502.07656, ICLR 2026), *Stackelberg Learning from Human Feedback* (ICLR 2026), *Aligning Language Models from User Interactions* (arXiv:2603.12273, COLM 2026), *MAVRL* (ICML 2026), *Partition, Prompt, Aggregate* (arXiv:2607.15277, NeurIPS 2026), *On Repulsive and Attractive Teachers* (arXiv:2609.21561). None revisit the FRL-525 exact truthfulness conjecture.
   - Haifeng Xu et al. (2025–2026): *Tokenized Bandit for LLM Decoding and Alignment* (ICML 2025, arXiv:2506.07276), *Data-Driven Mechanism Design: Jointly Eliciting Preferences and Information* (EC 2025). Distinct models.
   - Christos Dimitrakakis & collaborators: *Bandits Meet Mechanism Design to Combat Clickbait in Online Recommendation* (ICLR Spotlight, earlier precursor on strategic click-bandits with approximate Nash equilibria).
   - Aadirupa Saha (2025–2026): co-author on COBRA (`arXiv:2505.23720`); no exact-truthfulness impossibility paper located.

### Public Formal-Proof and Open-Problem Registries
- Targeted searches across arXiv, OpenReview, DBLP, Semantic Scholar, and public proof registries located no prior published disproof, proof, or Lean 4 formalization of the $K = 2$ Gaussian-noise exact-truthfulness linear regret lower bound for FRL-525.

---

## 2. Search Log (2026-12-23)

All queries below were executed on 2026-12-23 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Strategic Linear Contextual Bandits" "Kleine Buening" "Saha" "Dimitrakakis" "Xu" 2406.00551` | Confirmed arXiv:2406.00551 and NeurIPS 2024 publication; OptGTM achieves approximate truthfulness and sublinear regret. |
| 2 | `"2406.00551" cited OR citing OR "Strategic Linear Contextual Bandits" 2025 2026` | Returned NeurIPS 2024 record and Apple/arXiv pages; no citing disproof of the exact-truthfulness conjecture surfaced. |
| 3 | `"COBRA: Contextual Bandit Algorithm for Ensuring Truthful Strategic Agents" 2505.23720` | Confirmed arXiv:2505.23720 (Verma et al.); transfer-free approximate IC and sublinear regret under over-reporting. |
| 4 | `"Strategic Linear Contextual Bandits" "exact" "truthful" OR "Nash equilibrium" "impossibility" OR "lower bound" OR "linear regret"` | Confirmed naive LinUCB linear regret and OptGTM trade-off; no general mechanism impossibility located. |
| 5 | `"Thomas Kleine Buening" 2025 OR 2026 strategic bandits OR contextual bandits` | Checked ETH Zürich / author listings; confirmed NeurIPS 2024 paper and clickbait ICLR precursor only in strategic bandits. |
| 6 | `"Aadirupa Saha" "strategic" "contextual bandits" 2025 OR 2026` | Confirmed NeurIPS 2024 paper and COBRA; no exact-IC impossibility paper. |
| 7 | `"Haifeng Xu" "strategic" "contextual bandits" OR "strategic arms" 2025 OR 2026` | Checked UChicago / personal page; confirmed NeurIPS 2024 paper, no follow-up disproof of FRL-525. |
| 8 | `"Arun Verma" "COBRA" OR "strategic" "contextual bandit" 2025 OR 2026` | Confirmed COBRA (arXiv:2505.23720, ICLR workshop / submission); approximate IC only. |
| 9 | `"strategic arms" "truthful" "Nash equilibrium" "linear regret" OR "impossibility" OR "noisy" bandit` | Surfaced Braverman et al. (COLT 2019) and Ben Yahmed et al. (NeurIPS 2024); reward-withholding models, distinct from FRL-525. |
| 10 | `"exact truthfulness" OR "exact Nash equilibrium" "strategic" "bandits" "noisy" OR "sub-Gaussian" OR "lower bound"` | Returned general strategic-expert and matrix/dueling bandit references; no matching contextual bandit impossibility. |
| 11 | `site:arxiv.org "Strategic Linear Contextual Bandits" OR "2406.00551" 2025 OR 2026` | Confirmed no post-2024 arXiv revision of 2406.00551 resolving the conjecture. |
| 12 | `site:openreview.net "Strategic Linear Contextual Bandits" OR "COBRA: Contextual Bandit Algorithm"` | Confirmed NeurIPS 2024 poster (`vVw0Xq0qFr`) and COBRA OpenReview entries; no reviewer disproof located. |
| 13 | `"strategic" "contextual bandits" "truthful" OR "incentive compatible" 2025 OR 2026 arxiv` | Identified COBRA (`2505.23720`) and Hu & Duan (`2501.03865`, AAMAS 2025). |
| 14 | `"Kleine Buening" "Dimitrakakis" OR "Haifeng Xu" "Grim Trigger" "exact" OR "impossibility" OR "conjecture"` | Confirmed OptGTM/GGTM trigger mechanisms in NeurIPS 2024; no subsequent proof of the conjecture. |
| 15 | `"Christos Dimitrakakis" 2025 OR 2026 strategic bandits OR mechanism design` | Confirmed Strategic Linear Contextual Bandits and Strategic Click-Bandits; no 2025–2026 impossibility paper. |
| 16 | `"strategic" "arms" "context" "misreport" OR "misreporting" "lower bound" OR "impossibility" bandit 2024 2025 2026` | Surfaced NeurIPS 2024 strategic contextual bandits, debt-free reporting, and Braverman et al. (2019); no exact-IC impossibility for FRL-525. |
| 17 | `"mechanism design without money" "bandit" OR "contextual bandit" "impossibility" OR "linear regret" 2024 2025 2026` | Returned OptGTM and COBRA; no general linear-regret impossibility theorem for exact truthful NE. |
| 18 | `"Truthful mechanisms for linear bandit games with private contexts" 2501.03865` | Verified Hu & Duan (AAMAS 2025) studies non-repeated myopic agents (patients), not persistent selection-maximizing arms. |
| 19 | `"2505.23720v2" OR "2505.23720v3" COBRA contextual bandit` | Confirmed v2/latest COBRA guarantees remain approximate IC under over-reporting. |
| 20 | `"Strategic Linear Contextual Bandits" "Appendix A" OR "Section 3.3" OR "Greedy Grim Trigger" OR "noiseless"` | Verified alignment of Section 3.3, GGTM, OptGTM, and Appendix A with `question.json`. |
| 21 | `"Strategic Multi-Armed Bandit Problems Under Debt-Free Reporting" OR "Braverman" "strategic arms" 2024 2025 2026` | Confirmed Ben Yahmed, Calauzènes, Perchet (NeurIPS 2024) studies reward retention/disclosure, distinct model. |
| 22 | `"FRL-525" OR "FrontierRL" "strategic" "contextual bandits"` | No public prior solution or formal-proof registry entry found for FRL-525. |
| 23 | `"strategic" "contextual bandit" "Nash equilibrium" "regret" 2026 arxiv OR NeurIPS OR ICML OR COLT OR EC` | No 2026 conference paper or preprint resolving exact truthfulness + sublinear regret under noisy rewards. |
| 24 | `"Strategic Linear Contextual Bandits" "cited by" OR "semanticscholar" OR "dblp" OR "openalex"` | Confirmed DBLP `conf/nips/BueningSDX24`, OpenReview `vVw0Xq0qFr`, and arXiv v1/Sept 2024 revision. |
| 25 | `"No-Regret and Incentive-Compatible Online Learning" Freeman Pennock Podimata Vaughan` | Verified ICML 2020 paper uses wagering mechanisms for probability-forecasting experts; distinct model. |
| 26 | `"Strategic Linear Contextual Bandits" "impossibility" OR "conjecture" OR "cannot" "truthful" "noise" OR "noisy"` | Directly confirmed the primary paper's open conjecture that no exact truthful no-regret algorithm exists under noisy rewards. |
| 27 | `"Kleine Buening" "publications" OR "arxiv" 2025 2026` | Enumerated author's 2025–2026 papers (NeurIPS 2025 RLHF, ICLR/ICML/COLM/NeurIPS 2026); none resolve FRL-525. |
| 28 | `"Aadirupa Saha" "publications" OR "arxiv" 2025 2026 "strategic" OR "truthful" OR "mechanism"` | Enumerated author's 2025–2026 strategic papers (COBRA + NeurIPS 2024); none resolve FRL-525. |
| 29 | `"truthful" "Nash equilibrium" "sublinear regret" "impossibility" OR "linear regret" "without transfers" OR "without payments" bandit` | Confirmed literature achieves only approximate NE ($\tilde{O}(d\sqrt{KT})$) or relaxes the model; no matching impossibility. |
| 30 | `"Haifeng Xu" publications OR arxiv 2025 2026 "bandit" OR "mechanism"` | Enumerated ICML 2025 tokenized bandits and EC 2025 data-driven mechanism design; distinct settings. |
| 31 | `"Feng" "Parkes" "Xu" "Intrinsic Robustness of Stochastic Bandits" OR "Wang" "Huang" "Bandits with Strategic Arms"` | Confirmed ICML 2020 budgeted reward-manipulation and COLT 2019 strategic-arms papers; distinct settings. |
| 32 | `"Mansour" "Slivkins" "Syrgkanis" "Bayesian Incentive-Compatible Bandit Exploration" OR "Dong" "Roth" "Strategic Classification"` | Confirmed BIC exploration (EC 2015 / OR 2020) and strategic classification (EC 2018); distinct settings. |
| 33 | `"Strategyproof Reinforcement Learning from Human Feedback" 2503.09561 "Kleine Buening"` | Confirmed NeurIPS 2025 RLHF labeler strategyproofness paper; distinct model. |
| 34 | `"strategic" "contextual bandit" "Gaussian" "sub-Gaussian" "truthful" "equilibrium" "linear regret"` | No prior Gaussian/sub-Gaussian exact-IC linear-regret lower bound located. |

*(Note: one combined registry-keyword query returned an empty search-tool response and was replaced by query #22.)*

---

## 3. Limitations

Web search indexing cannot rule out private working manuscripts, blind-review submissions under evaluation, unarchived seminar notes, or non-indexed OpenReview comments. Inspection of `arXiv:2406.00551` and `arXiv:2505.23720v2` beyond the pinned problem record relied on indexed summaries and metadata. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature verification and priority confirmation remain pending.
