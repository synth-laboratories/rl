# Literature and Novelty Audit · FRL-578

- **Audit date:** 2026-12-24
- **Question:** FRL-578 v1 (*"What is the regret exponent of policy gradient with two draws per update?"*, Edition 2026.23)
- **Public solution overlap check:** Verified zero matching entries in `FrontierRL-public/solutions/` (no `FRL-578*` directory or file exists).
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related 2020–2026 Literature

### Primary Source (`agrawalstarvation`)
- **Siddharth Agrawal (2026).** *The Starvation Law for Softmax Stochastic Gradient Bandits.* Preprint v2.8, Zenodo 25217284 (84 pp.; posed 2026-12-14; earlier explicit exponent conjecture in Preprint v2.7, Zenodo 25216467, Appendix K.1, p. 76).
  - *URLs:* `https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf`, `https://zenodo.org/records/25216467/files/bandit_sgb_v27_preprint.pdf#page=76`.
- **Closest theorems and exact open gap:**
  - *Appendix K.1, Conjecture 5 (second assertion, p. 72) and Equation (15) (p. 71)* explicitly conjecture $\lim_{T \to \infty}\frac{\log R_T}{\log T} = 1 - \frac{\Lambda}{K\eta}$ for both two-draw leave-one-out REINFORCE ($d = 1$) and group-mean centering ($d = 1/2$) on every fixed instance ($K \ge 3$) with finite $\Lambda$ and fixed finite $\eta > \Lambda / K$.
  - *Theorem 13, Proposition K.1, Theorem 14 (Appendix K.1), and Theorem 1(2)–(3) (pp. 3–4)* establish the conjectured lower exponent $1 - \frac{\Lambda}{K\eta}$ and an upper exponent replacing $\Lambda$ with $\min_{j \ge 2}\lambda(1, j)$. The two bounds match only when arm $2$ attains $\min_{j \ge 2}\lambda(1, j)$. For $K = 3$, the preprint establishes the transition threshold $\Lambda / 3$, while leaving the exact exponent for $\eta > \Lambda / K$ unresolved for general $K \ge 3$.

### Single-Draw Softmax Policy Gradient / Stochastic Gradient Bandits (2020–2026)

1. **Jincheng Mei, Chenjun Xiao, Csaba Szepesvári, and Dale Schuurmans (2020).** *On the Global Convergence Rates of Softmax Policy Gradient Methods.* ICML 2020 / arXiv:2005.06392.
   - Analyzes exact (population) softmax policy gradient ascent, proving an $O(1/t)$ global convergence rate and linear convergence under entropy regularization. Does not treat stochastic two-draw updates or polynomial regret exponents.
2. **Jincheng Mei, Bo Dai, Chenjun Xiao, Csaba Szepesvári, and Dale Schuurmans (2021).** *Understanding the Effect of Stochasticity in Policy Optimization.* NeurIPS 2021.
   - Introduces committal-rate theory for stochastic policy gradient in bandits, showing a trade-off between convergence rate and risk of premature convergence to suboptimal arms, without deriving instance-dependent Cramér regret exponents for two-draw updates.
3. **Alekh Agarwal, Sham M. Kakade, Jason D. Lee, and Gaurav Mahajan (2021).** *On the Theory of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift.* JMLR 22(98):1–76.
   - Studies population and function-approximation tabular policy gradient convergence; unrelated to finite-sample two-draw regret power laws.
4. **Jincheng Mei, Zixin Zhong, Bo Dai, Alekh Agarwal, Csaba Szepesvári, and Dale Schuurmans (2024).** *Stochastic Gradient Succeeds for Bandits.* ICML / arXiv:2402.17235.
   - Proves almost-sure global convergence of single-draw stochastic gradient bandits (SGB) at any constant step size via a strong growth condition and weak exploration. Does not establish polynomial regret exponents above a learning-rate phase transition.
5. **Samuel McLaughlin Robertson, Thang D. Chu, Bo Dai, Dale Schuurmans, Csaba Szepesvári, and Jincheng Mei (2025).** *REINFORCE Converges to Optimal Policies with Any Learning Rate.* NeurIPS 2025.
   - Extends almost-sure global convergence at any constant step size to tabular finite-horizon MDPs; does not analyze two-draw regret exponents.
6. **Dorian Baudry, Emmeran Johnson, Simon Vary, Ciara Pike-Burke, and Patrick Rebeschini (2025).** *Does Stochastic Gradient really succeed for Bandits?* NeurIPS 2025 (Oral).
   - Establishes a sharp logarithmic-versus-polynomial regret phase transition for single-draw SGB in two-armed bandits and proves that $K$-armed logarithmic regret requires $\eta$ scaling inversely with $K$. Studies single-draw zero-baseline SGB rather than two-draw RLOO / group-mean centering, and does not characterize the exact $K \ge 3$ exponent $1 - \Lambda / (K\eta)$.
7. **Dorian Baudry (2026).** *Improved regret for Stochastic Gradient Bandits.* Research note v1 (Nov 2026).
   - Refines Lyapunov-based logarithmic regret upper bounds for single-draw SGB in the small-step regime; does not address the above-threshold polynomial regime or two-draw updates.
8. **Tor Lattimore (2026).** *A Diffusion Analysis of Policy Gradient for Stochastic Bandits* (arXiv:2603.10219, Mar 2026) and *A Lyapunov Analysis of Softmax Policy Gradient for Stochastic Bandits* (arXiv:2603.26547, Mar 2026).
   - Analyzes single-draw softmax policy gradient via continuous-time diffusion approximations and discrete-time Lyapunov functions, proving $O(k\log(k)\log(n)/\eta)$ regret when $\eta \le O(\Delta_{\min}^2 / (\Delta_{\max}\log n))$ and showing sharpness of the small-step scaling. Distinct single-draw model and regime.
9. **Yanwei Jia and Du Ouyang (2026).** *Convergence and Regret of the Policy Gradient for Multi-Armed Bandits in Diffusion Environment.* arXiv:2607.29593 (Jul 2026).
   - Proves almost-sure convergence and non-asymptotic $O(\log T)$ regret for single-draw logit-parameterized policy gradient below a time-invariant learning-rate threshold via Itô calculus and Lyapunov functions. Distinct model and regime.
10. **Anonymous (2026).** *Scalar Limits and Geometric Recovery in Softmax Gradient Bandits.* ICLR 2027 submission (OpenReview submission 33283).
    - Proves a worst-case minimax regret barrier of order $T^{1 - 1/K}$ for single-reward scalar-tuned softmax gradient bandits ($K \ge 3$) and recovers $\widetilde O(\sqrt{T})$ minimax regret using diagonal coordinate reweighting. Does not analyze two-draw RLOO / group-mean centering or instance-exact Cramér exponents $1 - \Lambda / (K\eta)$.

### Multi-Sample Policy Gradients: RLOO, GRPO, and Group-Mean Centering (2019–2026)

- **Wouter Kool, Herke van Hoof, and Max Welling (2019).** *Buy 4 REINFORCE Samples, Get a Baseline for Free!* ICLR 2019 Workshop. Introduces the leave-one-out multi-sample REINFORCE baseline (RLOO).
- **Arash Ahmadian et al. (2024).** *Back to Basics: Revisiting REINFORCE-Style Optimization for Learning from Human Feedback in LLMs.* arXiv:2402.14740. Popularizes RLOO in LLM post-training as a critic-free alternative to PPO.
- **Zhihong Shao et al. (2024).** *DeepSeekMath* (introduces GRPO with group-mean centering and standard-deviation normalization) and **Zichen Liu et al. (2025)**, *Understanding R1-Zero-Like Training: A Critical Perspective*, arXiv:2503.20783 (introduces Dr.GRPO, which removes standard-deviation normalization and corresponds to pure group-mean centering).
- **Wenhua Nie et al. (2026).** *Gradient Starvation in Binary-Reward GRPO: Why Group-Mean Centering Fails and Why the Simplest Fix Works.* arXiv:2605.07689 (May 2026). Studies zero-advantage batch degeneracy when all $G$ binary rewards in a group agree; this phenomenon ("gradient starvation" of zero-variance batches) is distinct from the softmax logit starvation law and exact asymptotic regret exponent of FRL-578.

### Public Automated/Formal Proof Registries
- Targeted searches across arXiv, OpenReview, Zenodo, and public automated/formal proof registries (Hexagon, We-Solve, MathAudit) located no prior published proof or Lean formalization resolving Conjecture 5 / FRL-578.

---

## 2. Search Log (2026-12-24)

Thirty-one successful targeted web searches were executed on 2026-12-24 (one additional OpenReview query encountered an empty-summary search tool error and its target paper was covered by Queries 3, 5, and 13):

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"The Starvation Law for Softmax Stochastic Gradient Bandits" Agrawal` | Confirmed no indexed follow-up or resolution of Agrawal's Dec 2026 Zenodo preprint. |
| 2 | `"Siddharth Agrawal" "Starvation Law" OR "bandit_sgb" OR "25217284" OR "25216467"` | No indexed follow-up citations or resolutions found on public web indices yet (preprint posed 2026-12-14). |
| 3 | `"policy gradient" "two draws" OR "leave-one-out REINFORCE" OR "group-mean centering" "regret exponent" bandit` | Surfaced *Scalar Limits and Geometric Recovery in Softmax Gradient Bandits* (OpenReview), RLOO, and GRPO gradient-starvation works; no two-draw exact exponent theorem. |
| 4 | `"softmax" "policy gradient" bandit "regret" "exponent" OR "sublinear" OR "power law" 2024 2025 2026` | Returned generalized gradient bandits (Melo & Müller 2025), Mei et al., and Vaswani et al.; no two-draw Cramér exponent result. |
| 5 | `"Scalar Limits and Geometric Recovery in Softmax Gradient Bandits"` | Confirmed single-reward scalar minimax $T^{1-1/K}$ barrier and diagonal coordinate-reweighting $\widetilde O(\sqrt{T})$ recovery; distinct from two-draw instance-exact exponent. |
| 6 | `site:zenodo.org "Starvation Law" OR "25217284" OR "25216467" OR "bandit_sgb"` | Confirmed Zenodo preprint (Dec 14, 2026) not yet mirrored or cited in indexed follow-ups. |
| 7 | `"softmax policy gradient" "stochastic" bandit "committal" OR "starvation" OR "suboptimal" "positive probability" Mei OR Chung OR Vaswani` | Confirmed Mei et al. committal-rate and SGB almost-sure convergence literature; no two-draw exact regret exponent. |
| 8 | `"leave-one-out" "REINFORCE" OR "GRPO" "multi-armed bandit" OR "softmax" "regret" 2025 2026` | No paper proving exact asymptotic two-draw regret exponent $1 - \Lambda/(K\eta)$. |
| 9 | `"stochastic gradient bandits" "regret" "step size" OR "learning rate" "phase transition" OR "exponent" 2024 2025 2026` | Confirmed Mei et al. (2024/2025) and Baudry et al. (NeurIPS 2025) single-draw SGB threshold results. |
| 10 | `"FRL-578" OR "TwoDrawPG" OR ("Hexagon" OR "We-Solve" OR "MathAudit") "two draws" "policy gradient"` | No public prior solution or formal-proof registry entry located. |
| 11 | `"Does Stochastic Gradient really succeed for Bandits" Baudry Johnson Vary Pike-Burke Rebeschini` | Confirmed NeurIPS 2025 Oral; single-draw SGB two-arm sharp threshold and $1/K$ scaling. |
| 12 | `"Stochastic Gradient Succeeds for Bandits" Mei OR Chung OR Schuurmans OR Szepesvari` | Confirmed Mei, Zhong, Dai, Agarwal, Szepesvári, Schuurmans (ICML / arXiv:2402.17235). |
| 13 | `"Scalar Limits and Geometric Recovery in Softmax Gradient Bandits" authors OR year OR venue OR openreview` | Confirmed double-blind ICLR 2027 submission (OpenReview 33283, 2026). |
| 14 | `"Cramer" OR "Lundberg" "softmax" ("gradient bandit" OR "policy gradient") regret exponent` | No prior paper combining Cramér–Lundberg roots $\lambda(i, j)$ to prove $1 - \Lambda/(K\eta)$ for $K \ge 3$ two-draw PG. |
| 15 | `"Siddharth Agrawal" ("gradient bandit" OR "policy gradient" OR "REINFORCE" OR "GRPO" OR "softmax") 2025 2026` | No additional indexed papers by Siddharth Agrawal resolving Conjecture 5. |
| 16 | `"Back to Basics: Revisiting REINFORCE Style Optimization" Ahmadian OR "Buy 4 REINFORCE Samples" Kool OR "DeepSeekMath" GRPO` | Verified RLOO (Kool et al. 2019; Ahmadian et al. 2024, arXiv:2402.14740) and GRPO (Shao et al. 2024) citations. |
| 17 | `"REINFORCE Converges to Optimal Policies with Any Learning Rate" Robertson Mei 2025` | Confirmed NeurIPS 2025 paper by Robertson, Chu, Dai, Schuurmans, Szepesvári, Mei; asymptotic convergence only. |
| 18 | `"Improved regret for Stochastic Gradient Bandits" Baudry 2026` | Checked Baudry's single-draw SGB regret bounds; no two-draw above-threshold exponent theorem. |
| 19 | `"Convergence and Regret of the Policy Gradient for Multi-Armed Bandits in Diffusion Environment" Jia Ouyang 2607.29593` | Confirmed arXiv:2607.29593 (Jul 2026); single-draw diffusion / Lyapunov $O(\log T)$ regret below threshold; surfaced Lattimore (2026). |
| 20 | `site:arxiv.org "gradient bandit" "regret" 2025 OR 2026` | Returned Jia & Ouyang (arXiv:2607.29593) and Liu et al. (arXiv:2502.14146, corrupted bandits); no two-draw exponent resolution. |
| 21 | `site:arxiv.org ("RLOO" OR "leave-one-out" OR "GRPO") ("softmax" OR "bandit") ("regret" OR "starvation") 2025 OR 2026` | Returned Nie et al. (May 2026) binary-reward GRPO gradient starvation and SoftmaxGRPO; distinct phenomena. |
| 22 | `"bandit_sgb" OR "Starvation Law" "policy gradient" OR "REINFORCE" OR "softmax" 2026` | No indexed resolution of Agrawal's preprint located. |
| 23 | `"Lattimore" 2026 ("softmax" OR "policy gradient" OR "gradient bandit") regret` | Confirmed Lattimore (Mar 2026, arXiv:2603.10219 and arXiv:2603.26547); single-draw diffusion/Lyapunov analysis. |
| 24 | `"Gradient Starvation in Binary-Reward GRPO" Nie 2026 arxiv` | Confirmed Nie et al. (arXiv:2605.07689, May 2026); zero-advantage batch degeneracy in binary-reward GRPO. |
| 25 | `"Stochastic Gradient Succeeds for Bandits" "Mei" arxiv OR icml OR jmlr OR neurips` | Confirmed arXiv:2402.17235 and ICML presentation. |
| 26 | `"leave-one-out" "REINFORCE" "regret" "two" OR "pair" OR "K>=3" OR "exponent" arxiv 2025 2026` | No matching theorem for two-draw softmax policy gradient regret exponent. |
| 27 | `"group-mean" OR "group-centered" "policy gradient" "bandit" "regret" 2025 2026` | Returned GRPO / binary-reward starvation and Baudry/Lattimore/Jia–Ouyang single-draw papers only. |
| 28 | `"A Diffusion Analysis of Policy Gradient for Stochastic Bandits" "2603.10219" OR "A Lyapunov Analysis of Softmax Policy Gradient for Stochastic Bandits" "2603.26547"` | Confirmed both March 2026 Lattimore preprints address single-draw policy gradient. |
| 29 | `"Understanding R1-Zero-Like Training" "Dr. GRPO" OR "Dr.GRPO" Liu 2025 arxiv` | Confirmed Liu et al. (arXiv:2503.20783, Mar 2025) Dr.GRPO unnormalized group-mean centering. |
| 30 | `"two draws" OR "two samples" "softmax" "policy gradient" "bandit" "regret" 2024 2025 2026` | No matching resolution of FRL-578 located. |
| 31 | `"On the Global Convergence Rates of Softmax Policy Gradient Methods" Mei ICML 2020 OR "Understanding the Effect of Stochasticity in Policy Optimization" Mei NeurIPS 2021` | Confirmed exact bibliographic records for Mei et al. (ICML 2020, NeurIPS 2021). |

---

## 3. Limitations

Because the source preprint (`agrawalstarvation`, Zenodo 25217284) was posted on December 14, 2026—only ten days before this audit—search engine indexing of very recent Zenodo versions (e.g., potential v2.9+ updates), private working drafts, unindexed seminar notes, or manuscripts under blind review is inherently incomplete. Accordingly, this audit certifies that **no matching prior resolution was located in public indices as of December 24, 2026**, while independent human verification and priority confirmation remain pending.
