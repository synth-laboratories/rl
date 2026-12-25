# What are the sharp horizon, localized-cost, and minimax lower bounds for the Kernelized Nonlinear Regulator, and can PE-free adaptive nonlinear control produce admissible disturbances?

FRL-840 · Revision 1 · Conjecture · Adapted from the formulation of 22 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-840.html)

Optimization › Sharp KNR minimax rates and PE-free nonlinear adaptive control · Kernelized Nonlinear Regulators and matched-uncertainty discrete adaptive control · H^2 vs H^3 horizon scaling, √J* localized cost and PE-free disturbance admissibility

In the episodic Kernelized Nonlinear Regulator, LC3 achieves Õ(√(d_φ (d_φ + d_X) H^3 T)) regret and linear-in-J* localized rates, leaving conjectured O(√(H^2 T)) horizon scaling, √J* localized scaling, and sharp KNR lower bounds open—distinct from polynomial-time bilinear or switched-LDS tractability. In parallel, single-trajectory adaptive nonlinear control still lacks an online law guaranteeing disturbance admissibility without persistence of excitation.

## Formulation

In the episodic Kernelized Nonlinear Regulator (KNR), continuous states evolve over horizon H for T episodes as x_{h+1} = W* φ(x_h, u_h) + ε_h with ε_h i.i.d. N(0, σ^2 I_{d_X}), known feature map φ into dimension d_φ (or an RKHS), unknown W*, and optimal episode cost J*. In single-trajectory matched-uncertainty discrete-time adaptive nonlinear control, x_{t+1} = f(x_t, u_t) + B_t Y(x_t, t) α* with unknown α* and parameter-mismatch disturbances d_t = B_t Y_t α̃_t; closed-loop stability without parameter convergence requires the admissibility condition sup_{0 ≤ k ≤ t ≤ T} (∑_{s=k}^{t−1} ‖d_s‖ − (t − k) ψ) ≤ B.

$$
\Omega\bigl(\sqrt{d_\phi(d_\phi+d_X)H^2 T}\bigr)\leftrightarrow\mathrm{Reg}_T^{\mathrm{KNR}}\le\widetilde{O}\bigl(\sqrt{d_\phi(d_\phi+d_X)H^3 T}\bigr),\quad J^*\to\sqrt{J^*},\quad \mathrm{PE}\text{-free}\ (\mathrm{G.9}).
$$

First, settle the KNR conjectures of Kakade et al.: establish sharp minimax lower bounds in (d_φ, d_X, H, T), close the √H gap between H^2 and H^3 horizon scaling, and resolve whether bounded index of dispersion yields √J* localized regret instead of J*. Second, resolve Boffi, Tu, and Slotine's Appendix G open problem: does any online adaptive nonlinear control law produce admissible disturbance sequences satisfying Eqs. (G.2) and (G.9) without persistence of excitation or parameter convergence, overcoming the √((t − k) log T) strongly adaptive regret barrier?

## What the evidence establishes

- **Kakade et al. · 22 Jun 2020** · [Corollary 3.3 and Remark 3.5, p. 8, p. 8](<https://arxiv.org/pdf/2006.12466v1#page=8>) — Proves LC3 achieves Õ(√(d_φ (d_φ + d_X) H^3 T)) bounded-cost regret and linear-in-J* localized regret under bounded coefficient of variation for the Kernelized Nonlinear Regulator.
- **Kakade et al. · 22 Jun 2020** · [Section 1, p. 4, and Section 5, p. 14, p. 14](<https://arxiv.org/pdf/2006.12466v1#page=14>) — Explicitly conjectures optimal O(√(H^2 T)) horizon scaling and √J* localized cost scaling under bounded index of dispersion, while identifying sharp minimax KNR lower bounds in (d_φ, d_X, H, T) as open.
- **Boffi et al. · 26 Nov 2020** · [Section 7, p. 11, and Appendix G, Eqs. (G.2) and (G.9), pp. 48 and 57, p. 57](<https://arxiv.org/pdf/2011.13101v1#page=57>) — Establishes the first finite-time discrete-time regret bounds for adaptive nonlinear control under persistence of excitation and explicitly leaves open whether any online algorithm produces admissible disturbance sequences (G.2)/(G.9) without parameter convergence.
- **Wang et al. · 11 Apr 2025** · [Theorem 3 and Corollary 4, p. 8, and Appendix A, Theorem 5, p. 16, p. 8](<https://arxiv.org/pdf/2501.10261v2#page=8>) — Proves polylogarithmic regret for nonlinearly parameterized control when the Fisher information matrix at the optimal policy is positive definite, underscoring that PE-free admissible adaptive control and sharp KNR statistical rates remain open.

Computational tractability results for bilinear or adversarially switched linear systems, fast nonlinear control bounds assuming positive-definite Fisher information or persistence of excitation, continuous-time q-learning diffusions, and discrete Matérn-kernel MDP bounds do not settle KNR's (H^2, √J*, minimax) statistical rates or PE-free discrete-time admissibility.

## Source

Sham Kakade, Akshay Krishnamurthy, Kendall Lowrey, Motoya Ohnishi, Wen Sun · [Information Theoretic Regret Bounds for Online Nonlinear Control](<https://arxiv.org/pdf/2006.12466v1#page=14>) · arXiv 2006.12466v1 · Section 1, p. 4, Remark 3.5, p. 8, and Section 5, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-840) · [All questions](../../../README.md)
