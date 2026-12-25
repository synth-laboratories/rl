# Can a sub-quadratic, sample-based factorized stochastic approximation algorithm achieve Bellman–Newton's environment-independent convergence rate while actively learning the top-d successor subspace?

FRL-736 · Revision 1 · Open question · Adapted from the formulation of 18 Jan 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-736.html)

Successor representations › Factorized Bellman–Newton successor learning · Streaming low-rank stochastic approximation for (I − γ P)^(−1) · Horizon-independent convergence rate at O(r^2) cost

Full-matrix Bellman–Newton updates learn the successor matrix (I − γ P)^(−1) at a local exponential rate independent of γ and the spectrum of P, beating first-order TD's (1 − γ) slowdown. Yet every known low-rank factorized second-order update either freezes its initial feature subspace (BN-FB) or loses Newton acceleration under stochastic sub-sampling.

## Formulation

For a finite Markov process with transition matrix P in ℝ^{n × n}, discount γ in (0, 1), Δ = I − γ P, and full-support sampling distribution ρ in Δ(S), the full-matrix Bellman–Newton ODE dM_t/dt = M_t − M_t Δ M_t contracts E_t = I − M_t Δ at rate e^(−t) independent of γ and Spec(P), at O(n^2) cost per step. Consider a streaming sample-based rank-r factorized update (F_{t+1}, B_{t+1}) = U_t(F_t, B_t; (s_t, s'_t)) with O(r^2) per-step cost (r ≪ n) targeting the optimal r-dimensional L^2(ρ) singular subspace Π_r*(Δ^(−1)).

$$
\limsup_{t\to\infty}\frac{1}{t}\log\bigl\|F_t^{\top}B_t\operatorname{diag}(\rho)-\Pi_r^*(\Delta^{-1})\bigr\|\le -c<0\quad\text{in }O(r^2)\text{ time/step, independent of }\gamma,\operatorname{Spec}(P).
$$

Does there exist an O(r^2)-per-step sample-based factorized stochastic approximation update that both actively adapts span(F_t, B_t) to the leading r-dimensional singular subspace of (I − γ P)^(−1) and attains a local convergence rate independent of (1 − γ)^(−1) and Spec(P)—or does active low-rank feature learning from single transitions impose an unavoidable Ω(1 − γ) conditioning barrier?

## What the evidence establishes

- **Blier et al. · 18 Jan 2021** · [Section 7.4, p. 45, Section 9.3, pp. 53–54, Appendix E, pp. 88–89, and Appendix F.2, p. 96, p. 45](<https://arxiv.org/pdf/2101.07123v1#page=45>) — Proves environment-independent convergence for full-matrix Bellman–Newton, characterizes first-order factorized TD fixed points, proves rank-r BN-FB preserves ker(B) and im(F^T) without feature learning, and leaves sub-quadratic second-order feature learning open.
- **Touati & Ollivier · 11 Oct 2021** · [Section 3, pp. 4–5, p. 4](<https://arxiv.org/pdf/2103.07945v3#page=4>) — Scales rank-d Forward–Backward successor representations to control using first-order semi-gradient TD updates whose conditioning remains governed by (1 − γ)^(−1).
- **Zheng et al. · 8 Jul 2026** · [Section 4, pp. 6–7, and Appendix C.6, p. 28, p. 6](<https://arxiv.org/pdf/2602.11399v2#page=6>) — Revisits one-step FB as low-rank SVD of behavioral successor measures while continuing to rely on first-order TD updates with horizon-dependent conditioning.

Full-matrix O(n^2) updates (such as online Sherman–Morrison or full LSTD inversion), second-order updates with frozen feature subspaces (like BN-FB), or first-order TD updates whose convergence rate degrades with (1 − γ)^(−1) do not resolve the problem.

## Source

Léonard Blier, Corentin Tallec, Yann Ollivier · [Learning Successor States and Goal-Dependent Values: A Mathematical Viewpoint](<https://arxiv.org/pdf/2101.07123v1#page=45>) · arXiv 2101.07123v1 · Section 7.4, p. 45, Section 9.3, pp. 53–54, and Appendix F.2, p. 96.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-736) · [All questions](../../../README.md)
