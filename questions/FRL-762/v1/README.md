# Does local-access planning under linear v*-realizability with a constant number of actions A = O(1) admit a polynomial-time algorithm?

FRL-762 · Revision 1 · Open question · Adapted from the formulation of 3 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-762.html)

Planning › Computational tractability of linear v*-realizable planning · Local-access fixed-horizon MDPs with linear v*-realizability and A = O(1) · Polynomial runtime versus conditional computational hardness at A = 2

Under linear Bellman completeness with constant actions A = O(1), online RL is solvable in polynomial time, whereas under the weaker assumption of linear v*-realizability TensorPlan achieves polynomial simulator queries at exponential runtime in d. Whether local-access planning under linear v*-realizability at A = O(1) is polynomial-time tractable or computationally hard remains open.

## Formulation

Consider fixed-horizon-H MDPs with local simulator access, constant finite action set [A] (in particular A = 2), state features φ : S → ℝ^d with ‖φ(s)‖_2 ≤ 1, and linear optimal state-value realizability v*_M(s) = φ(s)^T θ* for some unknown θ* in ℝ^d with ‖θ*‖_2 ≤ B. TensorPlan attains poly((d H / δ)^A, B) simulator queries by optimizing φ(s_0)^T θ over a non-convex degree-A algebraic variety of multilinear Bellman-consistency constraints.

$$
\prod_{a\in [A]}\bigl(\varphi(s)^{\top}\theta-\widehat{r}(s,a)-\widehat{P}_{s,a}\Phi\theta\bigr)\approx 0,\qquad \mathrm{Queries},\,\mathrm{Time}\le\mathrm{poly}(d,H,B,\delta^{-1})\ \text{for }A=2.
$$

For constant action count A = O(1) (specifically A = 2), does there exist a δ-sound local-access planner for linearly v*-realizable MDPs whose query complexity and computational runtime are both bounded by poly(d, H, B, δ^(−1))—or does a computational hardness barrier (NP, SQ, or cryptographic) separate linear v*-realizability from linear Bellman completeness even at A = 2?

## What the evidence establishes

- **Weisz et al. · 3 Feb 2021** · [Abstract, p. 1, Theorems 4.2 and 4.5, and Section 6, p. 13, p. 13](<https://arxiv.org/pdf/2102.02049v1#page=13>) — Introduces TensorPlan achieving poly((d H / δ)^A, B) simulator queries under linear v*-realizability with exponential-in-d runtime, explicitly posing computational tractability as the first open problem.
- **Weisz et al. · Mar 2022** · [Theorems 1.1–1.2, p. 3, and Section 2, pp. 5–6, p. 5](<https://proceedings.mlr.press/v167/weisz22a/weisz22a.pdf#page=5>) — Tightens the few-actions lower bound to A = Ω(d^(1/4) ∧ H^(1/2)) and extends TensorPlan's query guarantees without resolving computational efficiency at constant A.
- **Golowich & Moitra · 18 Jun 2024** · [Theorem 1.1, p. 4, p. 4](<https://arxiv.org/pdf/2406.11640v2#page=4>) — Proves (H d A ε^(−1))^{O(A)} sample and runtime efficiency for online RL under linear Bellman completeness with constant actions, sharpening the computational contrast with v*-realizability alone.

Query-efficient planners with exponential-in-d runtime (TensorPlan), polynomial-time planners requiring stronger linear Bellman completeness or deterministic transitions and rewards, or hardness proofs for growing action count A or partial q^π-realizability do not settle constant-action v*-realizability runtime.

## Source

Gellért Weisz, Philip Amortila, Barnabás Janzer, Yasin Abbasi-Yadkori, Nan Jiang, Csaba Szepesvári · [On Query-efficient Planning in MDPs under Linear Realizability of the Optimal State-value Function](<https://arxiv.org/pdf/2102.02049v1#page=13>) · arXiv 2102.02049v1 · Abstract, p. 1, and Section 6, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-762) · [All questions](../../../README.md)
