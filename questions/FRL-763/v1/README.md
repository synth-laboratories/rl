# Is offline trajectory-based RL statistically tractable under Q*-realizability alone and all-policy concentrability?

FRL-763 · Revision 1 · Open question · Adapted from the formulation of 21 Nov 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-763.html)

Learning theory › Offline trajectory RL under Q*-realizability alone · Full-trajectory offline episodic RL with all-policy concentrability · Minimax sample complexity under Q*-realizability without q^π or completeness

Single-step transition datasets require Ω(|S|^(1/3)) samples even under all-policy concentrability and linear q^π-realizability, whereas full-trajectory offline data breaks this barrier under all-policy linear q^π-realizability. Whether full-trajectory offline RL is also statistically tractable under Q*-realizability alone and all-policy concentrability remains open.

## Formulation

Consider finite-horizon-H episodic MDPs (S, A, H, P, R, d_0) with large or infinite state space S and an offline dataset D_n of n i.i.d. full trajectories rolled out by behavior policy π_b satisfying all-policy concentrability sup_{π in Π} max_{h in [H]} ‖d_h^π / d_h^{π_b}‖_∞ ≤ C_conc = O(1). Assume optimal action-value realizability only—either Q* in F for finite class F or linear Q*_h(s, a) = ⟨φ_h(s, a), θ*_h⟩ in ℝ^d—without Bellman completeness, all-policy q^π-realizability, pushforward concentrability, or density-ratio realizability.

$$
n_{\mathrm{traj}}^*(\mathcal{F}_{Q^*},C_{\mathrm{conc}},H,\varepsilon)=\mathrm{poly}\bigl(\log|\mathcal{F}|\text{ (or }d),H,C_{\mathrm{conc}},\varepsilon^{-1}\bigr)\ \text{vs.}\ \Omega(\mathrm{poly}(|S|))\ \text{or}\ 2^{\Omega(d\wedge H)}.
$$

With full-trajectory offline data under all-policy concentrability C_conc = O(1) and Q*-realizability alone (in either finite-class log |F| or linear d-dimensional form), is the minimax sample complexity polynomial in (log |F| or d, H, C_conc, ε^(−1)), or does an information-theoretic lower bound (polynomial in |S| or exponential in min(d, H)) separate Q*-realizability from all-policy q^π-realizability and Bellman completeness?

## What the evidence establishes

- **Xie & Jiang · 17 Jun 2021** · [Section 7.3, p. 8, p. 8](<https://arxiv.org/pdf/2008.04990v3#page=8>) — Proves BVFT achieves polynomial offline sample complexity under Q*-realizability alone with stronger pushforward concentrability, leaving whether standard all-policy concentrability suffices open.
- **Foster et al. · 30 Aug 2022** · [Theorem 1.1, p. 4, and Section 4, p. 15, p. 15](<https://arxiv.org/pdf/2111.10919v2#page=15>) — Proves an Ω(|S|^(1/3) / ε) lower bound for single-step transition offline RL even under all-policy concentrability and linear q^π-realizability, explicitly asking whether full-trajectory data circumvents the barrier.
- **Tkachuk et al. · Dec 2024** · [Theorem 1, p. 4, and Section 6, p. 10, p. 10](<https://proceedings.neurips.cc/paper_files/paper/2024/file/97aa3f6600add4b521e1f2ae297653ad-Paper-Conference.pdf#page=10>) — Proves full-trajectory offline data achieves poly(d, H, C_conc) / ε^2 sample complexity under all-policy linear q^π-realizability and concentrability, relying crucially on realizing q^π for every policy.
- **Tkachuk et al. · Jun 2026** · [Section 1, Theorem 1.1, pp. 2–4, p. 3](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/tkachuk26a/tkachuk26a.pdf#page=3>) — Extends trajectory-data sufficiency to fixed-horizon offline policy evaluation under all-policy linear q^π-realizability, leaving Q*-realizability alone open.

Positive trajectory-data results requiring all-policy q^π-realizability, transition-data algorithms requiring stronger pushforward concentrability (BVFT) or density-ratio realizability, or computational-runtime questions under all-policy q^π-realizability do not settle statistical sample complexity under Q*-realizability alone.

## Source

Dylan J. Foster, Akshay Krishnamurthy, David Simchi-Levi, Yunzong Xu · [Offline Reinforcement Learning: Fundamental Barriers for Value Function Approximation](<https://arxiv.org/pdf/2111.10919v2#page=15>) · arXiv 2111.10919v2 · Section 4, p. 15, and Theorems 1.1–1.2, pp. 4–14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-763) · [All questions](../../../README.md)
