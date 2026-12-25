# What governs the stability–expressivity–capacity frontier and silent rank collapse of deep Test-Time-Training memory layers with momentum and nonconvex inner losses?

FRL-802 · Revision 1 · Open question · Adapted from the formulation of 7 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-802.html)

Representation learning › Stability–expressivity–capacity frontier in deep TTT layers · Fast-weight Test-Time-Training recurrent memory layers with momentum and deep inner losses · Formal-language expressivity class, bounded non-collapse write rules and recall capacity

Strictly stable convex zero-momentum TTT layers are confined to aperiodic star-free automata whereas sitting at the exact stability edge β_eff = 2 solves NC^1-hard S_5 via Householder reflections; meanwhile, deep nonlinear TTT memories suffer state-dependent curvature divergence when unbounded and outer-loop silent rank collapse under orthogonalized write rules. The full expressivity–stability–capacity frontier remains open.

## Formulation

A TTT memory layer maintains fast weights W_t updated at each token x_t by M_t = μ M_{t−1} − η(x_t) ∇ℓ_{x_t}(W_{t−1}) and W_t = α(x_t) W_{t−1} + M_t with effective step size β_eff(x) = (η(x) L_x + 1 − α(x)) / (1 − μ). For deep nonlinear memories M_W(k) = W_2 σ(W_1 k), Gauss–Newton curvature scales with ‖W_t‖^2, causing single-pass divergence unless writes U_t(S_t) are bounded (e.g., unit vs. coupled usq Newton–Schulz orthogonalization), which can trigger outer-loop training to drive momentum gates toward zero and collapse effective rank r_eff(W_t) = (∑_i σ_i(W_t))^2 / ∑_i σ_i(W_t)^2.

$$
\beta_{\mathrm{eff}}\le 2-\delta,\ \mu=0\implies\text{star-free}\quad\text{vs.}\quad \sup_{t\ge 1}\|W_t\|<\infty\ \wedge\ r_{\mathrm{eff}}(W_t)=\Omega(d).
$$

First, characterize the formal-language and state-tracking expressivity of TTT stacks with momentum μ strictly above 0, nonconvex deep inner losses, finite-precision write errors, and growing KV-cache hybrids. Second, prove necessary and sufficient write rules U_t(S_t) and outer-loop optimization conditions that simultaneously prevent forward-pass divergence and learned silent rank collapse—explaining why coupled bounded orthogonalization preserves rank while unit orthogonalization collapses—and bound their exact associative-memory capacity.

## What the evidence establishes

- **Sun et al. · 31 Aug 2025** · [Sections 2–3, pp. 3–7, p. 4](<https://arxiv.org/pdf/2407.04620v4#page=4>) — Introduces TTT-Linear and TTT-MLP layers treating fast weights as expressive linear-complexity hidden states without formal stability-vs-expressivity or silent-collapse proofs.
- **Liu et al. · 12 May 2026** · [Sections 3–4, pp. 3–7, p. 4](<https://arxiv.org/pdf/2602.21204v4#page=4>) — Shows linear KV-binding TTT layers reduce to learned linear attention, sharpening the distinction between linear and deep nonlinear fast-weight memories.
- **Li et al. · 7 Dec 2026** · [Theorems 2, 7, 8, and 10, pp. 5–8, and Appendix F, p. 36, p. 7](<https://arxiv.org/pdf/2612.10530v1#page=7>) — Proves strictly stable convex zero-momentum TTT stacks are aperiodic while β_eff = 2 solves S_5, explicitly leaving momentum, nonconvex deep inner losses, finite precision, and growing-cache hybrids open.
- **Léger et al. · 17 Dec 2026** · [Proposition 1, p. 4, Section 3.2, p. 4, and Sections 6–7, pp. 10–11, p. 10](<https://arxiv.org/pdf/2612.29065v1#page=10>) — Identifies state-dependent curvature divergence and learned silent rank collapse in deep TTT memories, explicitly leaving open why coupled bounded orthogonalization prevents collapse and general non-collapse capacity bounds.

Convex zero-momentum strict-stability analyses, linear quadratic stability conditions without nonlinear outer-loop training dynamics, or empirical comparisons of write stabilizers without capacity and non-collapse proofs do not settle this frontier.

## Source

Yunhe Li, Tao Jiang, Haoyu Zhang, Linqi Song · [Strict Stability Limits Reliable Counting with Test-Time Gradient Updates](<https://arxiv.org/pdf/2612.10530v1#page=36>) · arXiv 2612.10530v1 · Appendix F, p. 36, and Theorems 2, 7, 8, and 10, pp. 5–8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-802) · [All questions](../../../README.md)
