# Literature and Novelty Audit · FRL-440

- **Audit date:** 2026-12-23
- **Question:** FRL-440 v1 (*"Can naive Q-learning converge with long traces and persistent exploration?"*, Edition 2026.15)
- **Disposition:** **No matching prior resolution located as of December 23, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related 2016–2026 Literature

### Primary Source (`harutyunyantrace`)
- **Anna Harutyunyan, Marc G. Bellemare, Tom Stepleton, and Rémi Munos (2016).** *Q($\lambda$) with Off-Policy Corrections.* arXiv:1602.04951v1 (2016-02-16, p. 5) and arXiv:1602.04951v2 (2016-08-11, 15 pp.); published in *Algorithmic Learning Theory (ALT 2016)*, LNAI 9925 (`https://arxiv.org/pdf/1602.04951v2`).
- **Closest theorems and exact gap left open:**
  - *Theorem 1 (Policy evaluation):* For fixed target policy $\pi$ and behavior policy $\mu$ with $\epsilon = \max_s \|\mu(\cdot \mid s) - \pi(\cdot \mid s)\|_1$, the off-policy $Q^\pi(\lambda)$ evaluation operator contracts to $Q^\pi$ whenever $\lambda \epsilon < (1 - \gamma)/\gamma$.
  - *Theorem 2 (Control, p. 6):* For exact naive-$Q(\lambda)$ control ($Q^*(\lambda)$), proves $\ell_\infty$ contraction to $Q^*$ only under the **mismatch-independent** condition $\lambda < \frac{1 - \gamma}{2\gamma}$. This bound fails to reach $\lambda = 1$ for every $\gamma \ge \tfrac{1}{3}$ and collapses to $\lambda \to 0$ as $\gamma \to 1$, regardless of how small the policy mismatch $d_k$ is kept.
  - *Theorem 2 discussion and Section 8 (Conclusion, p. 13):* Explicitly notes that obtaining a **distance-dependent** convergence bound for control remains open, hypothesizing that such a bound exists (conjecturing it may mirror the policy-evaluation form $(1 - \gamma)/(\gamma \epsilon)$).

### Direct Follow-Ups Cited in `question.json`

1. **Rémi Munos, Thomas Stepleton, Anna Harutyunyan, and Marc G. Bellemare (2016).** *Safe and Efficient Off-Policy Reinforcement Learning.* NeurIPS 2016, arXiv:1606.02647 (`munosretraces`).
   - **Closest results:** Theorem 2 and Section 3.2 prove convergence of Retrace($\lambda$) for optimal control under arbitrary behavior policies $(\mu_k)$ and an increasingly greedy sequence of target policies $(\pi_k)$, also resolving Watkins's $Q(\lambda)$.
   - **Exact mismatch:** Retrace($\lambda$) modifies the algorithm by curtailing traces via importance-weighted coefficients $c_s = \lambda \min(1, \pi(a_s \mid s_s)/\mu(a_s \mid s_s))$ and requires the theorem's target-policy conditions; it does not analyze uncut naive-$Q(\lambda)$ ($c_s \equiv \lambda$).

2. **Tadashi Kozuno, Yunhao Tang, Mark Rowland, Rémi Munos, Steven Kapturowski, Will Dabney, Michal Valko, and David Abel (2021).** *Revisiting Peng's Q($\lambda$) for Modern Reinforcement Learning.* ICML 2021, PMLR 139:5795–5805, arXiv:2103.00107 (`kozunopeng`).
   - **Closest results:** Categorizes Harutyunyan's $Q(\lambda)$ (HQL / naive-$Q(\lambda)$) and Peng's $Q(\lambda)$ (PQL) as *non-conservative* operators. Proposition 5 constructs an MDP where exact HQL at $\lambda = 1$ with a **fixed deterministic** behavior policy $\mu_k \equiv \mu$ oscillates between two $Q$-functions; contrasts this with exact on-policy $\lambda$-policy iteration ($\mu_k = \pi_k$), which converges, and proves convergence of Peng's $Q(\lambda)$ when $\mu_k$ slowly tracks a greedy policy.
   - **Exact mismatch:** Proposition 5 does not maintain small mismatch $d_k$; the positive control theorem applies to Peng's $Q(\lambda)$ (a different operator whose residual is biased toward $\mu_k$) with slowly tracking behavior policies, not uncut naive-$Q(\lambda)$ under persistent bounded mismatch.

3. **Tolga Ok, Arman Sharifi Kolarijani, Peyman Mohajerin Esfahani, and Mohamad Amin Sharifi Kolarijani (2026).** *Limiting-Kernel Q($\lambda$): Bridging Short and Long Horizons.* arXiv:2609.27741v2 (2026-10-12) (`limitingkernel`).
   - **Closest results:** Lemma 2.1 and Remark 2.2 analyze the $n$-step truncated Harutyunyan operator for policy evaluation and control, obtaining an expanded safe trace-length range for the truncated operator and introducing a limiting-kernel tail completion (LKQL).
   - **Exact mismatch:** Changes the operator via $n$-step truncation and limiting-kernel tail completion; crucially, for the **original infinite-return Harutyunyan control operator**, this October 2026 paper still cites only the 2016 mismatch-independent condition $\lambda < \frac{1 - \gamma}{2\gamma}$, confirming that no distance-dependent control proof for uncut naive-$Q(\lambda)$ had entered the literature.

### Other Related Literature (1996–2026)

- **Classical $\lambda$-policy iteration ($\lambda$-PI):** Dimitri P. Bertsekas and Sergey Ioffe (1996), Dimitri P. Bertsekas (*Lambda-Policy Iteration: A Review and a New Implementation*, 2012/2015), and Bruno Scherrer (*Performance Bounds for $\lambda$ Policy Iteration and Application to the Game of Tetris*, JMLR 14:1181–1227, 2013). Exact $\lambda$-PI coincides with the **on-policy** boundary case $\mu_k = \pi_k$ ($d_k = 0$) of naive-$Q(\lambda)$. Scherrer (2013) studies approximate $\lambda$-PI with exogenous approximation errors and concentrability coefficients rather than endogenous persistent behavior mismatch in the uncut off-policy operator $(I - \lambda \gamma P^{\mu_k})^{-1}(T Q_k - Q_k)$.
- **Alternative importance-free and adaptive multi-step off-policy operators:** Mahmood, Yu, and Sutton (2017, *Multi-step Off-policy Learning Without Importance Sampling Ratios*, ABQ($\zeta$)); De Asis et al. (AAAI 2018, $Q(\sigma)$) and Yang et al. (IJCAI 2018, $Q(\sigma, \lambda)$); Rowland, Dabney, and Munos (AISTATS 2020, *Adaptive Trade-Offs in Off-Policy Learning*, C-trace); Daley, White, Amato, and Machado (ICML 2023, PMLR 202, *Trajectory-Aware Eligibility Traces for Off-Policy Reinforcement Learning*, RBIS); Tang, Kozuno, Rowland, Harutyunyan, Munos, Ávila Pires, and Valko (ICML 2023, *Doubly Multi-Step Off-Policy Reinforcement Learning*, DoMo-AC); and *Conservative Peng's $Q(\lambda)$* (CPQL, 2026). Every one of these works modifies the trace weights, bootstrapping rule, or Bellman residual rather than establishing convergence of uncut naive-$Q(\lambda)$ control under persistent small mismatch.
- **Generalized Bellman operators & Lyapunov finite-sample TD analyses:** Zaiwei Chen, Siva Theja Maguluri, Sanjay Shakkottai, and Karthikeyan Shanmugam (*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators*, NeurIPS 2021; *A Lyapunov Theory for Finite-Sample Guarantees of Asynchronous Q-Learning and TD-Learning Variants*). Establishes weighted-$\ell_p$ contraction and finite-sample guarantees for off-policy **policy evaluation** ($Q^\pi(\lambda)$, Tree-Backup, Retrace, Q-trace) and contractive stochastic approximation, not off-policy uncut naive-$Q(\lambda)$ control above $\lambda = \frac{1 - \gamma}{2\gamma}$.
- **Distributional off-policy $Q(\lambda)$ without importance sampling:** Yunhao Tang, Mark Rowland, Rémi Munos, Bernardo Ávila Pires, and Will Dabney (*Off-policy Distributional $Q(\lambda)$: Distributional RL without Importance Sampling*, arXiv:2402.05766, AISTATS 2024). Analyzes signed-measure contraction for off-policy distributional **policy evaluation** when target and behavior policies are sufficiently close; control (Distributional $Q(\lambda)$-C51) is evaluated empirically without a distance-dependent convergence proof for uncut naive-$Q(\lambda)$ control.
- **Monte Carlo policy iteration with lookahead:** Anna Winnicki and R. Srikant (AISTATS 2023/2024). Proves convergence of single-trajectory Monte Carlo policy iteration using multi-step lookahead greedy improvement—a distinct on-policy / lookahead problem.
- **Public solution repositories and automated proof registries:** Confirmed zero existing solution in `FrontierRL-public/solutions/` (`FRL-440*` absent) and located no prior public proof or Lean 4 formalization of FRL-440.

---

## 2. Search Log (2026-12-23)

All 26 successful targeted queries below were executed on 2026-12-23 via web search:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Q(λ) with Off-Policy Corrections" OR "Q(lambda) with Off-Policy Corrections" Harutyunyan Bellemare Stepleton Munos 1602.04951` | Confirmed primary paper arXiv:1602.04951 and its relation to naive $Q(\lambda)$ and Retrace. |
| 2 | `"Harutyunyan" "Theorem 2" "Q(λ)" OR "Q(lambda)" control convergence "distance-dependent" OR "off-policy" 2017..2026` | Returned Harutyunyan (2016) and IJCAI $Q(\sigma, \lambda)$ generalizations; no distance-dependent naive-$Q(\lambda)$ control proof. |
| 3 | `"Revisiting Peng's Q" Kozuno "Proposition 5" OR "naive Q" OR "Harutyunyan" 2021..2026` | Confirmed Kozuno et al. (ICML 2021) Proposition 5 oscillating fixed-behavior HQL example at $\lambda = 1$ and PQL theorem. |
| 4 | `"Limiting-Kernel" "2609.27741" OR "Tolga Ok" "Kolarijani" "Esfahani" "Q(λ)" OR "Q(lambda)"` | Confirmed arXiv:2609.27741 (LKQL) by Ok, Kolarijani, Esfahani, Kolarijani (2026). |
| 5 | `"naive Q(λ)" OR "naive Q(lambda)" convergence control "off-policy" "behavior" OR "mismatch" OR "traces"` | Only Harutyunyan et al. (2016) and Retrace follow-up surfaced; no later resolution of FRL-440. |
| 6 | `"Harutyunyan" "1 - γ" "2γ" OR "(1-γ)/(2γ)" OR "(1-\gamma)/(2\gamma)" "Q(λ)" OR "Q(lambda)" control` | Confirmed $\lambda < (1 - \gamma)/(2\gamma)$ remains the cited mismatch-independent control bound. |
| 7 | `"1602.04951" "control" "convergence" "epsilon" OR "mismatch" OR "distance" OR "lambda" site:arxiv.org` | Checked arXiv citations of 1602.04951; no arXiv paper resolving the control conjecture located. |
| 8 | `"Harutyunyan" "Q(λ)" OR "Q(lambda)" "control" "convergence" "Q*" site:jmlr.org OR site:proceedings.mlr.press OR site:ijcai.org` | Checked JMLR, PMLR, and IJCAI; only Harutyunyan (2016) and Retrace (2016) surfaced. |
| 9 | `"lambda-policy iteration" OR "λ-policy iteration" "off-policy" OR "perturbed" OR "behavior policy" convergence Scherrer OR Bertsekas OR Efroni` | Confirmed Bertsekas, Scherrer, and Efroni study on-policy/approximate $\lambda$-PI or multi-step lookahead, not uncut off-policy naive-$Q(\lambda)$. |
| 10 | `"Harutyunyan" "Theorem 2" OR "Proposition 5" "naive" OR "uncut" OR "without cutting" "Q(λ)" OR "Q(lambda)" 2020..2026` | No 2020–2026 paper proving convergence of uncut naive-$Q(\lambda)$ control under small mismatch. |
| 11 | `"Q(σ, λ)" OR "Q(sigma, lambda)" "Harutyunyan" control convergence "1-γ" OR "epsilon" ijcai OR neurips OR icml` | Confirmed $Q(\sigma, \lambda)$ modifies the operator via $\sigma$-mixing rather than resolving uncut naive-$Q(\lambda)$. |
| 12 | `"Anna Harutyunyan" thesis OR "off-policy corrections" "control" "distance" "open" OR "conjecture" OR "theorem"` | Confirmed Harutyunyan et al. (2016) open problem on distance-dependent control bounds; no later thesis/paper resolution found. |
| 13 | `"Harutyunyan's Q" OR "HQL" "convergence" "off-policy" "control" OR "Kozuno"` | Confirmed Kozuno et al. (2021) HQL terminology and absence of a small-mismatch HQL convergence theorem. |
| 14 | `"off-policy Q(λ)" OR "off-policy Q(lambda)" "control" "convergence" "without" ("importance sampling" OR "cutting" OR "Retrace") 2018..2026` | Surfaced Mahmood-Yu-Sutton (2017, ABQ) and Tang et al. (2024, Distributional $Q(\lambda)$); distinct settings. |
| 15 | `"Zaiwei Chen" OR "Siva Theja Maguluri" OR "Huizhen Yu" "Q(λ)" OR "Q(lambda)" "off-policy" control convergence` | Confirmed Chen/Maguluri Lyapunov analyses target contractive TD evaluation and asynchronous Q-learning, not naive-$Q(\lambda)$ control. |
| 16 | `"Brett Daley" OR "Mark Rowland" OR "Tadashi Kozuno" OR "Yunhao Tang" "Harutyunyan" "Q(λ)" OR "Q(lambda)" control` | Confirmed Kozuno et al. (2021) PQL and related DeepMind works do not resolve uncut naive-$Q(\lambda)$ control. |
| 17 | `"Off-policy Distributional Q" "without Importance Sampling" Tang OR Rowland OR Munos control OR evaluation` | Confirmed Tang et al. (arXiv:2402.05766, AISTATS 2024) focuses on signed-measure policy evaluation + empirical C51 control. |
| 18 | `"Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators" Chen Maguluri "Harutyunyan" OR "Q(lambda)" OR "control"` | Confirmed NeurIPS 2021 paper covers policy evaluation ($Q^\pi(\lambda)$, TB, Retrace, Q-trace) via weighted $\ell_p$ contractions. |
| 19 | `"Adaptive Trade-Offs in Off-Policy Learning" Rowland Dabney Munos "Harutyunyan" OR "Q(λ)" OR "control"` | Confirmed AISTATS 2020 paper introduces C-trace and analyzes bias/variance/contraction trade-offs, not uncut naive-$Q(\lambda)$ control. |
| 20 | `"Limiting-Kernel" "2609.27741" "Harutyunyan" OR "Lemma 2.1" OR "Remark 2.2" OR "control" OR "truncated"` | Confirmed Lemma 2.1 analyzes $n$-step truncated Harutyunyan operator and LKQL tail completion, leaving original infinite-return control at 2016 bound. |
| 21 | `"Generalized Off-Policy" OR "Multi-step Off-policy" "Q(λ)" OR "Q(lambda)" "control" "convergence" "1 - γ" OR "Lyapunov" site:arxiv.org` | Returned Harutyunyan (2016), Chen-Maguluri Lyapunov TD, and LKQL (2026); no asymmetric Lyapunov proof for naive-$Q(\lambda)$ control. |
| 22 | `"FRL-440" OR "NaiveQLambda440" OR "FrontierRL" "naive Q" OR "Harutyunyan"` | Confirmed no public prior solution or formalization of FRL-440. |
| 23 | `"Off-policy Distributional Q" "Tang" "Rowland" "control" OR "policy evaluation" OR "1 - γ" OR "epsilon"` | Verified exact scope of Tang et al. (2024): distributional policy evaluation theory and empirical control. |
| 24 | `"Winnicki" "Srikant" "Q(λ)" OR "Q(lambda)" OR "lambda-policy iteration" OR "off-policy" convergence 2022..2026` | Verified Winnicki & Srikant study single-trajectory Monte Carlo policy iteration with lookahead, unrelated to naive-$Q(\lambda)$. |
| 25 | `"Q*(λ)" OR "Q^*(λ)" OR "Q*(lambda)" "convergence" "off-policy" "Harutyunyan" 2017..2026` | Returned only Harutyunyan (2016) and Retrace (2016) for $Q^*(\lambda)$ convergence. |
| 26 | `"Q(λ) with Off-Policy Corrections" "Section 8" OR "hypothesize" OR "open" OR "Theorem 2" "1-γ"` | Verified Harutyunyan et al. (2016) Section 8 explicitly leaves open a distance-dependent control bound and hypothesizes its existence. |

*(Additional confirming queries also verified `"Conservative Peng's Q" / "DoMo-AC"`, Scherrer JMLR 2013, Bertsekas $\lambda$-PI review, Daley et al. ICML 2023 RBIS, Munos et al. NeurIPS 2016 Theorem 2, ALT 2016 LNCS 9925, and 2024–2026 OpenReview/arXiv Lyapunov control papers; two intermediate queries that returned empty search-tool errors were covered by the rerun and overlapping queries above.)*

---

## 3. Limitations

Web indexing cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived seminar notes, or non-public OpenReview discussion threads. Direct full-PDF text inspection of `arXiv:2609.27741v2` and `arXiv:2402.05766` appendices was limited to indexed summaries and bibliographic metadata alongside the frozen provenance in `question.json`. Accordingly, this audit certifies that **no matching prior resolution was located as of December 23, 2026**, while independent human literature verification and priority confirmation remain pending.
