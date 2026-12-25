# Must every non-adaptive stochastic approximation algorithm query suboptimal iterates infinitely often?

FRL-834 · Revision 1 · Open question · Adapted from the formulation of Jun 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-834.html)

Optimization › Anytime query-point optimality in stochastic approximation · Non-adaptive linear-span first-order algorithms for convex SCO and least squares · Limsup ratio of queried-iterate excess risk to minimax rate R*(t)

Polyak–Ruppert averaging attains anytime minimax risk in stochastic convex optimization without ever querying the averaged iterate, whereas vanilla anytime SGD must query iterates worse than minimax by Ω(log t) in non-smooth SCO and Ω(κ) in strongly convex least squares infinitely often. Whether every non-adaptive linear-span stochastic first-order algorithm suffers this query-point suboptimality barrier remains open.

## Formulation

Consider minimizing F(w) = E_{ξ ~ D}[f(w; ξ)] via an unbiased stochastic first-order oracle under uniform variance E‖∇f(w; ξ) − ∇F(w)‖^2 ≤ σ^2 or multiplicative least-squares noise E[∇f(w*; ξ) ∇f(w*; ξ)^T] ≼ σ^2 ∇^2 F(w*). A non-adaptive algorithm queries iterates w_t = ∑_{j ≤ t − 1} α_j^(t) ∇f(w_j; ξ_j) with deterministic pre-specified weights α_j^(t) in ℝ. Let R*(t) be the minimax excess risk at time t (such as G/√t for non-smooth convex SCO, G^2/(μ t) for non-smooth μ-strongly convex SCO, or d σ^2/t for κ-conditioned strongly convex streaming least squares).

$$
w_t=\sum_{j<t}\alpha_j^{(t)}\nabla f(w_j;\xi_j)\ \Longrightarrow\ \limsup_{t\to\infty}\frac{\mathbb{E}[F(w_t)]-F(w^*)}{\mathcal{R}^*(t)}=\omega(1)\quad(\Omega(\log t)\text{ or }\widetilde{\Omega}(\kappa)).
$$

Does every non-adaptive first-order stochastic approximation algorithm inevitably query iterates whose expected excess risk exceeds the minimax rate R*(t) by a diverging factor infinitely often—specifically Ω(log t) in non-smooth SCO or Ω(κ) in κ-conditioned streaming least squares, and analogously for gradient norm—or can general linear-span query rules (such as querying averaged or momentum-coupled iterates) achieve anytime minimax optimality at every queried point?

## What the evidence establishes

- **Ge et al. · Jun 2019** · [Section 2.1, pp. 2–3, p. 2](<https://proceedings.mlr.press/v99/ge19b/ge19b.pdf#page=2>) — Synthesizes fixed-horizon last-iterate breakthroughs for non-smooth SCO and step-decay streaming least squares alongside lower bounds showing every polynomially decaying SGD stepsize fails by Ω(κ) in strongly convex least squares and Ω(√T) in smooth least squares.
- **Ge et al. · Jun 2019** · [Section 2.2, p. 3, p. 3](<https://proceedings.mlr.press/v99/ge19b/ge19b.pdf#page=3>) — Defines general non-adaptive linear-span algorithms w_t = ∑_{j ≤ t − 1} α_j^(t) ∇f(w_j; ξ_j) and explicitly poses whether anytime query-point suboptimality (the log t non-smooth gap, the κ least-squares gap, and gradient-norm analogs) is unavoidable beyond vanilla SGD.
- **Lee & Orabona · 29 Jun 2026** · [Theorem 7, p. 10, and Section 5, pp. 12–14, p. 10](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/lee26d/lee26d.pdf#page=10>) — Establishes simultaneous robust and fast anytime rates for unprojected linear TD(0) via Polyak–Ruppert averaging with a single stepsize schedule, reinforcing the contrast between averaged outputs and individual queried iterates.
- **Kim & Alacaoglu · 14 Sept 2026** · [Section 1, pp. 3–4, p. 3](<https://arxiv.org/pdf/2609.15257v1#page=3>) — Improves anytime last-iterate rates for constrained single-call stochastic monotone variational inequalities to O(t^(−1/4)), while leaving the general non-adaptive SCO log t and least-squares κ query-point barriers unresolved.

Iterate-averaged outputs that are never queried, known-horizon last-iterate schedules that degrade before T, lower bounds restricted to vanilla SGD stepsize sequences, or monotone variational inequality rates do not settle anytime query-point optimality for general non-adaptive linear-span algorithms.

## Source

Rong Ge, Prateek Jain, Sham M. Kakade, Rahul Kidambi, Dheeraj M. Nagaraj, Praneeth Netrapalli · [Open Problem: Do Good Algorithms Necessarily Query Bad Points?](<https://proceedings.mlr.press/v99/ge19b/ge19b.pdf#page=3>) · COLT 2019 · PMLR 99 · Section 2.2, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-834) · [All questions](../../../README.md)
