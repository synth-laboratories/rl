# Can computationally efficient oracle-free nonlinear reward-free exploration match the Ω(H^3 d^2 / ε^2) rate, and what is the optimal sample complexity of active per-direction feature coverage?

FRL-782 · Revision 1 · Open question · Adapted from the formulation of 24 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-782.html)

Exploration › Oracle-free nonlinear reward-free exploration and active feature coverage · Time-inhomogeneous nonlinear and linear episodic reward-free exploration · Efficient oracle-free Õ(H^3 d^2 / ε^2) RFE rate and per-direction covariate allocation Λ_target

In time-inhomogeneous episodic MDPs with per-step rewards in [0, 1], variance-weighted general-function-approximation reward-free exploration (GFA-RFE) achieves Õ(H^4 d_{K,δ}^2 / ε^2) episodes—still one H factor above the Ω(H^3 d^2 / ε^2) linear lower bound and dependent on a computational bonus oracle and second-moment Bellman completeness. Closing this oracle-free H^3 gap and achieving optimal per-direction active feature coverage without a d^4 H^3 / ε burn-in remain open.

## Formulation

Consider time-inhomogeneous episodic reward-free exploration of horizon H with r_h in [0, 1] under nonlinear value class F = {F_h}_{h=1}^H of complexity d_{K,δ} := max{log N_F(ε), dim_{α,K}(F)}. GFA-RFE attains Õ(H^4 d_{K,δ}^2 / ε^2) episodes assuming second-moment Bellman completeness and access to a bonus oracle D̂_{F_h}^2. In parallel, linear-MDP covariate-collection algorithm CoverTraj guarantees λ_min(Σ_{k=1}^K φ(s_h^k, a_h^k) φ(s_h^k, a_h^k)^T) ≥ ε / γ^2 in Õ(ε^(−1) max{d / γ^2, d^4 H^3}) episodes, leaving arbitrary target per-direction covariance allocation Λ_target ≻ 0 and burn-in tightening open.

$$
\Omega\Bigl(\frac{H^3d^2}{\varepsilon^2}\Bigr)\le K_{\mathrm{RFE}}^{\mathrm{eff}}(\mathcal{F},\varepsilon)\le\widetilde{O}\Bigl(\frac{H^4d_{K,\delta}^2}{\varepsilon^2}\Bigr),\qquad \sum_{k=1}^K\phi_h^k(\phi_h^k)^{\top}\succeq\Lambda_{\mathrm{target}}.
$$

First, can a computationally efficient, bonus-oracle-free nonlinear reward-free exploration algorithm close the remaining H factor to Õ(H^3 d_{K,δ}^2 / ε^2) and remove second-moment Bellman completeness? Second, can active reward-free exploration achieve arbitrary target per-direction covariate coverage Σ_k φ_h^k (φ_h^k)^T ⪰ Λ_target in linear or nonlinear MDPs with optimal O(d/ε) burn-in rather than O(d^4 H^3 / ε)?

## What the evidence establishes

- **Zhang et al. · Jul 2024** · [Table 1, p. 3, Definition 3.6, p. 5, and Corollary 5.4, p. 7, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/zhang24ci/zhang24ci.pdf#page=7>) — Establishes Õ(H^4 d_{K,δ}^2 / ε^2) time-inhomogeneous nonlinear reward-free sample complexity using variance-weighted regression, a computational bonus oracle, and second-moment Bellman completeness, leaving the H^3 gap and oracle removal open.
- **Wagenmaker et al. · Jul 2022** · [Theorem 1, pp. 4–5, and Section 6, p. 9, p. 9](<https://proceedings.mlr.press/v162/wagenmaker22b/wagenmaker22b.pdf#page=9>) — Proves reward-free linear-MDP exploration matches reward-aware d^2 / ε^2 scaling via CoverTraj with O(d^4 H^3 / ε) burn-in and explicitly poses active per-direction feature coverage as open.
- **He et al. · Jul 2023** · [Theorem 5.1, p. 6, p. 6](<https://proceedings.mlr.press/v202/he23d/he23d.pdf#page=6>) — Resolves computationally efficient reward-aware Õ(d√(H^3 K)) regret in linear MDPs, isolating oracle-free nonlinear RFE and per-direction active coverage as the remaining unresolved barriers.
- **Chen et al. · Dec 2022** · [Theorem 1, p. 6, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2022/file/8433bb4f7477bf8202614ce1ae8b1169-Paper-Conference.pdf#page=6>) — Characterizes statistical efficiency of nonlinear reward-free exploration without closing the computationally efficient oracle-free H^3 rate.

Reward-aware efficient linear-MDP minimax bounds, bounded-total-reward (Σ_h r_h ≤ 1) H^2 scaling in linear-mixture MDPs, tabular reward-free burn-in analyses, and oracle-dependent or computationally intractable nonlinear RFE algorithms do not resolve these questions.

## Source

Junkai Zhang, Weitong Zhang, Dongruo Zhou, Quanquan Gu · [Uncertainty-Aware Reward-Free Exploration with General Function Approximation](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/zhang24ci/zhang24ci.pdf#page=7>) · ICML 2024 · Table 1, p. 3, Assumption 3.3 and Definition 3.6, p. 5, and Corollary 5.4, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-782) · [All questions](../../../README.md)
