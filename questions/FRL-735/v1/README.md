# What is the sharp minimax zero-shot suboptimality and exact finite-rank reachable stochastic policy polytope for rank-d Forward–Backward and Soft Forward–Backward representations?

FRL-735 · Revision 1 · Open question · Adapted from the formulation of 14 Mar 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-735.html)

Successor representations › Finite-rank Forward–Backward zero-shot RL · Reward-free discounted MDPs under rank-d FB and Soft FB · Minimax zero-shot suboptimality in dimension d

Forward–Backward (FB) and Soft FB representations achieve universal zero-shot optimality for linear rewards and general occupancy utilities only in the full-rank or infinite-dimensional limit. The sharp minimax zero-shot suboptimality at finite dimension d—and the exact reachable stochastic policy set of finite-rank Soft FB—remain open.

## Formulation

In a discounted reward-free MDP M = (S, A, P, γ) with full-support sampling measure ρ, a rank-d Forward–Backward representation (F, B) with F : S × A × ℝ^d → ℝ^d and B : S × A → ℝ^d approximates successor measure densities m^{π_z}(s, a, s', a') ≈ F(s, a, z)^T B(s', a'), inducing deterministic policies π_z(s) in argmax_a F(s, a, z)^T z (standard FB) or maximum-entropy stochastic policies π_z for ‖z‖ strictly below 1 (Soft FB). For bounded rewards r in R or differentiable general utilities f in F over the occupancy polytope K(M) = {M^π}, let E_FB(d; M, R) and E_SoftFB(d; M, F) denote minimax worst-case zero-shot suboptimality over rank-d pairs (F, B).

$$
\mathcal{E}_{\mathrm{FB}}(d):=\inf_{\mathrm{rank}\,d}\sup_{r\in\mathcal{R}}\|V_r^*-V_r^{\pi_{z_r}}\|_{\infty},\qquad \mathcal{E}_{\mathrm{SoftFB}}(d):=\inf_{\mathrm{rank}\,d}\sup_{f\in\mathcal{F}}\bigl[\max_{\pi}f(M^{\pi})-\sup_{\|z\|<1}f(M^{\pi_z})\bigr].
$$

What are the sharp minimax upper and lower bounds on E_FB(d; M, R) (and its offline finite-sample rate) in terms of representation dimension d and spectral or Kolmogorov-width invariants of M? Furthermore, for finite dimension d strictly below |S||A|, what is the exact reachable stochastic policy family Π̃_z^{(d)} = {π_z : ‖z‖ strictly below 1} and tight suboptimality E_SoftFB(d; M, F) of Soft FB?

## What the evidence establishes

- **Touati & Ollivier · 11 Oct 2021** · [Section 3, p. 4, Appendix B.2, Proposition 6, p. 17, and Appendix B.3.1, Theorem 8, pp. 18–19, p. 17](<https://arxiv.org/pdf/2103.07945v3#page=17>) — Proves exact FB zero-shot optimality for all bounded rewards when d ≥ |S||A| and bounds suboptimality in sup-norm successor error, without tight finite-d minimax approximation rates.
- **Touati et al. · 1 Mar 2023** · [Section 1, pp. 1–2, and Section 5, pp. 12–15, p. 1](<https://arxiv.org/pdf/2209.14935v2#page=1>) — Systematically benchmarks FB and successor-feature zero-shot RL across unsupervised offline buffers, observing non-monotonic dimension scaling without finite-d approximation lower bounds.
- **Bagatella et al. · 6 Feb 2026** · [Section 4.2, Theorem 4.2, p. 4, Section 7, p. 8, and Appendix A.1, pp. 12–13, p. 8](<https://arxiv.org/pdf/2602.06769v1#page=8>) — Proves Soft FB solves arbitrary differentiable general-utility RL in the infinite-dimensional limit, explicitly leaving the finite-dimensional reachable policy set Π̃_z^{(d)} and suboptimality open.
- **Zheng et al. · 8 Jul 2026** · [Corollary 1 and Appendix discussion, p. 42, p. 42](<https://arxiv.org/pdf/2602.11399v2#page=42>) — Reinterprets finite-rank FB as low-rank successor-measure ratio regression and notes non-monotonic finite-d approximation effects across tasks without sharp finite-d minimax bounds.

Full-rank (d ≥ |S||A|) or infinite-dimensional exactness theorems, single-policy successor-measure approximation bounds, or iterative refitting fixed-point analyses do not establish the finite-rank minimax law in d.

## Source

Ahmed Touati, Yann Ollivier · [Learning One Representation to Optimize All Rewards](<https://arxiv.org/pdf/2103.07945v3#page=17>) · arXiv 2103.07945v3 · Section 3, p. 4, Appendix B.2, Proposition 6, p. 17, and Appendix B.3.1, Theorem 8, pp. 18–19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-735) · [All questions](../../../README.md)
