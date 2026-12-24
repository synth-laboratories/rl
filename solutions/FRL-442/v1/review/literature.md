# Literature and Novelty Audit · FRL-442

- **Audit date:** 2026-12-23
- **Question:** FRL-442 v1 (*"Can sampled Retrace converge without commuting transition operators?"*, Edition 2026.15)
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Directly Related Off-Policy Control Literature

### Primary Source (`munosretraces`)
- **Rémi Munos, Thomas Stepleton, Anna Harutyunyan, and Marc G. Bellemare (2016).** *Safe and Efficient Off-Policy Reinforcement Learning.* Advances in Neural Information Processing Systems 29 (NeurIPS 2016), pp. 1054–1062 (`https://papers.nips.cc/paper_files/paper/2016/file/c3992e9a68c5ae12bd18488bc579b30d-Paper.pdf`; original preprint arXiv:1606.02647v1, 2016-06-08).
- **Closest theorems and exact open-question status:**
  - *Theorem 2 (p. 5):* Proves convergence of the **exact expected-operator** Retrace control iteration $Q_{k+1} = \mathcal{R}_k Q_k$ to $Q^*$ without commutation, under pessimistic initialization ($T^{\pi_0} Q_0 \ge Q_0$) and increasingly greedy target policies.
  - *Theorem 3 (p. 6) and Appendix E:* Proves almost-sure convergence of the **sampled every-visit episodic** Retrace($\lambda$) update (and Watkins' $Q(\lambda)$ as a corollary) to $Q^*$ without GLIE, **explicitly requiring asymptotic commutation** $\lim_{k \to \infty} \|P^{\pi_k} P^{\pi_k \wedge \mu_k} - P^{\pi_k \wedge \mu_k} P^{\pi_k}\| = 0$ (verified in Lemma 5 / Appendix E when the behavior policy assigns state-independent mass to greedy actions, e.g., $\varepsilon$-greedy mixtures).
  - *Section 4.2, open questions (1) (p. 8 of arXiv:1606.02647v1):* Explicitly poses removing the asymptotic commutation assumption in Theorem 3 as an open question. No official erratum or subsequent paper by the authors settles this question for sampled episodic Retrace.

### Primary Follow-Up (`daleytrajectory`)
- **Brett Daley, Martha White, Christopher Amato, and Marlos C. Machado (2023).** *Trajectory-Aware Eligibility Traces for Off-Policy Reinforcement Learning.* Proceedings of the 40th International Conference on Machine Learning (ICML 2023), PMLR 202:6818–6835 (`https://proceedings.mlr.press/v202/daley23a/daley23a.pdf`; arXiv:2301.11321, updated through December 2025).
- **Closest theorem and exact mismatch:**
  - *Theorem 5.3 (p. 5):* Removes pessimistic initialization and the increasingly greedy restriction for a unified multistep operator $\mathcal{M}$ covering Retrace($\lambda$) and trajectory-aware methods under greedy-in-the-limit target policies, without commutation.
  - *Discussion / Future Work (p. 7):* Explicitly states that their analysis addresses **convergence in expectation only** (*"This work focused on convergence in expectation; a natural next step is to extend this result to the stochastic algorithms used in practice"*). It does not prove convergence of—nor construct a counterexample to—the sampled stochastic episodic iteration specified in FRL-442.

### Related Multi-Step Off-Policy RL Convergence Literature (2016–2026)

1. **Anna Harutyunyan, Marc G. Bellemare, Thomas Stepleton, and Rémi Munos (2016).** *Q($\lambda$) with Off-Policy Corrections.* Algorithmic Learning Theory (ALT 2016), arXiv:1602.04951.
   - Precedes Retrace($\lambda$); requires $\lambda$ sufficiently small relative to off-policy policy discrepancy rather than clipped importance sampling, and does not resolve Theorem 3's commutation assumption.
2. **Ahmed Touati, Pierre-Luc Bacon, Doina Precup, and Pascal Vincent (2018).** *Convergent Tree Backup and Retrace with Function Approximation.* ICML 2018, PMLR 80:4955–4964, arXiv:1705.09322.
   - Demonstrates divergence of Retrace and Tree Backup under **linear function approximation** (Deadly Triad) and proposes gradient-based saddle-point alternatives. Does not exhibit non-convergence in the tabular setting of FRL-442.
3. **Mark Rowland, Will Dabney, and Rémi Munos (2020).** *Adaptive Trade-Offs in Off-Policy Learning.* AISTATS 2020, PMLR 108:34–44, arXiv:1910.07478.
   - Studies variance-bias-contraction trade-offs ($\alpha$-Retrace, C-trace) via modified trace corrections; does not settle sampled Retrace without commutation.
4. **Tadashi Kozuno, Yunhao Tang, Mark Rowland, Rémi Munos, Steven Kapturowski, Will Dabney, Michal Valko, and David Abel (2021).** *Revisiting Peng's Q($\lambda$) for Modern Reinforcement Learning.* ICML 2021, arXiv:2103.00107.
   - Analyzes non-conservative Peng's $Q(\lambda)$ under behavior policies slowly tracking the greedy policy; distinct algorithm and assumptions.
5. **Zaiwei Chen, Sheng Zhang, Thinh T. Doan, Siva Theja Maguluri, and John C. Liu (2021).** *Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators.* NeurIPS 2021, arXiv:2106.12729.
   - Proves weighted $\ell_p$-norm contraction and finite-sample guarantees for off-policy **policy evaluation** (fixed target policy $\pi$) including Retrace($\lambda$) and Tree Backup($\lambda$). Does not cover off-policy control with switching greedy policies $\pi_k$.
6. **Modified and Distributional Retrace variants (2022–2024):** Works such as *Modified Retrace for Off-Policy Temporal Difference Learning* (UAI 2023), *On Convergence Rate of MRetrace* (2024), and multi-step distributional Retrace analyses either address linear function approximation stability or policy evaluation / projected distributional operators rather than tabular sampled Retrace control without commutation.

### Asynchronous Stochastic Approximation, Chattering, and Differential Inclusions

- **Foundational tabular RL stochastic approximation:** Tsitsiklis (1994), Jaakkola, Jordan, and Singh (1994), and Bertsekas and Tsitsiklis (1996, *Neuro-Dynamic Programming*, Proposition 4.4) establish almost-sure convergence of asynchronous tabular algorithms with per-state-action Robbins–Monro stepsizes when the underlying update operator is a single fixed $\ell_\infty$-contraction (such as $1$-step $Q$-learning with $T^*$). In multistep Retrace, the expected update operator $(I - \gamma \lambda P^{\pi_k \wedge \mu_k})^{-1}(T^{\pi_k} Q_k - Q_k)$ depends discontinuously on the greedy policy $\pi_k$ and behavior policy $\mu_k$, breaking single-contraction monotonicity under per-pair scaling.
- **Chattering and Filippov differential inclusions in RL:** Geoffrey Gordon (*Chattering in SARSA($\lambda$)*, 1996; *Reinforcement Learning with Function Approximation Converges to a Region*, NeurIPS 2001) identified policy-switching chattering for SARSA under **linear function approximation**, whereas tabular SARSA/Q-learning remained convergent. Benaïm, Hofbauer, and Sorin (2005) and Steven Perkins and David S. Leslie (*Asynchronous Stochastic Approximation with Differential Inclusions*, *Stochastic Systems* 2(2):409–446, 2013, arXiv:1112.2288) developed differential-inclusion ODE methods for asynchronous stochastic approximation. Neither these works nor recent 2024–2026 tabular almost-sure convergence papers (e.g., average-reward or differential TD learning) construct a tabular sampled Retrace counterexample or a spurious attracting Filippov sliding equilibrium under Munos et al.'s Theorem 3 hypotheses without commutation.

### Public Proof Registries and Archive Overlap Check
- Checked `FrontierRL-public/solutions/` for `FRL-442*`: **zero existing solutions** (no overlap).
- Targeted searches across arXiv, OpenReview, PMLR, and public formal-proof registries (Hexagon, We-Solve, MathAudit) located no prior published disproof, counterexample, or Lean formalization of FRL-442.

---

## 2. Search Log (2026-12-23)

All 33 targeted web queries were executed on 2026-12-23; the table below logs the 16 primary query threads (including grouped follow-up refinements):

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Safe and Efficient Off-Policy Reinforcement Learning" Munos "Theorem 3" "commute" OR "commutation" OR "commutativity"` | Confirmed exact Theorem 3 commutation hypothesis $\lim_k \|P^{\pi_k} P^{\pi_k \wedge \mu_k} - P^{\pi_k \wedge \mu_k} P^{\pi_k}\| = 0$ and Lemma 5 sufficient conditions. |
| 2 | `"Retrace" "Theorem 3" "counterexample" OR "diverges" OR "fails to converge" OR "spurious" OR "sliding"` | No RL counterexample to Retrace Theorem 3 surfaced (returned unrelated algebraic geometry results). |
| 3 | `"Retrace" "asymptotic commutation" OR "commuting transition" OR "without commutation" OR "remove commutation"` | No paper removing or refuting Retrace's asymptotic commutation assumption located. |
| 4 | `"Trajectory-Aware Eligibility Traces for Off-Policy Reinforcement Learning" Daley "Retrace" "Theorem 5.3" OR "commut"` | Confirmed ICML 2023 (PMLR 202) Theorem 5.3 covers expected-operator convergence only. |
| 5 | `"Retrace" "Filippov" OR "sliding mode" OR "sliding equilibrium" OR "chattering" off-policy control` | No prior work constructing a Filippov sliding equilibrium for sampled Retrace. |
| 6 | `"1606.02647" "commute" OR "commutation" OR "commutativity" OR "open questions" OR "Section 4.2"` | Confirmed Section 4.2 open questions (1) in arXiv:1606.02647 poses removing asymptotic commutation. |
| 7 | `"Retrace(lambda)" OR "Retrace(\lambda)" "convergence" "control" "off-policy" "episodic" OR "sampled" 2017..2026` | Returned Munos et al. (2016) and tutorial summaries; no subsequent counterexample. |
| 8 | `"Munos" "Stepleton" "Harutyunyan" "Bellemare" "Theorem 3" OR "commutation" OR "open question"` | Confirmed NeurIPS 2016 Theorem 3 and Watkins' $Q(\lambda)$ corollary; no later resolution of open question (1). |
| 9 | `"Watkins" "Q(lambda)" "convergence" "off-policy" "Retrace" "Munos" 2018..2026` | Confirmed standard literature cites Munos et al. (2016) as the convergence proof for Watkins' $Q(\lambda)$. |
| 10 | `"Retrace" "stochastic approximation" "control" "convergence" "Q*" OR "optimal" reinforcement learning` | No stochastic-approximation counterexample or commutation-free sampled-control proof located. |
| 11 | `"Brett Daley" "Retrace" OR "eligibility traces" "off-policy" "control" 2023..2026` | Checked Daley et al. ICML 2023 (arXiv:2301.11321) and 2024–2026 follow-ups; none cover stochastic sampled Retrace control. |
| 12 | `"Q(lambda) with Off-Policy Corrections" Harutyunyan Munos OR "Revisiting Peng's Q" Kozuno Munos "Retrace"` | Confirmed ALT 2016 and ICML 2021 papers address distinct algorithms/assumptions. |
| 13 | `"finite-sample" OR "finite-time" "Retrace" "control" OR "Q*" reinforcement learning 2020..2026` | Confirmed Chen et al. (NeurIPS 2021, arXiv:2106.12729) covers policy evaluation and MRetrace (2024) covers linear FA. |
| 14 | `"Perkins" "Leslie" "Asynchronous Stochastic Approximation with Differential Inclusions" OR "chattering" "SARSA" OR "Q-learning"` | Confirmed Perkins & Leslie (2013) differential-inclusion framework and Gordon (1996, 2001) linear-FA SARSA chattering; no tabular Retrace counterexample. |
| 15 | `"Munos" "Retrace" "Theorem 3" "erratum" OR "bug" OR "flaw" OR "gap" OR "counterexample" OR "correction"` | Confirmed no published erratum or counterexample to Munos et al. (2016) Theorem 3. |
| 16 | `"FRL-442" OR "RetraceCommutation442" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "Retrace" "commutation"` (+ targeted arXiv/OpenReview/PMLR follow-ups on `2301.11321`, `Bertsekas Tsitsiklis Proposition 4.4`, and `Watkins' Q(lambda)`) | No public proof-registry claim, prior formalization, or published disproof of FRL-442 located. |

---

## 3. Limitations

Web search cannot rule out private working drafts, unindexed conference submissions under blind review, unpublished doctoral theses, or non-public discussion threads. Full-text inspection of all 2017–2026 papers citing Munos et al. (2016) (~1,000+ citations) was necessarily focused on theoretical RL, stochastic approximation, and off-policy convergence venues via targeted queries. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature review and priority confirmation remain pending.
