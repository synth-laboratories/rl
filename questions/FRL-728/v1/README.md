# Does feature-covariance coverability suffice for sample-efficient online exploration with linear value function approximation?

FRL-728 · Revision 1 · Open question · Adapted from the formulation of 9 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-728.html)

Exploration › Linear feature-covariance coverability · Online episodic RL with linear value approximation and unknown exploratory covariance · Online regret in (d, C, H, T)

Distribution-level coverability suffices for online RL under Bellman completeness while generalized function-class coverability fails exponentially. Whether the natural linear-function intermediate—feature-covariance coverability, which already suffices for offline RL—enables poly(d, C, H) √T online regret remains open.

## Formulation

Consider an episodic finite-horizon MDP with horizon H and linear value-function class F = F_1 × ... × F_H where F_h = {(x, a) ↦ ⟨φ(x, a), θ⟩ : θ in Θ ⊂ ℝ^d} satisfies Bellman completeness (T_h F_{h+1} ⊆ F_h) and optimal value realizability (Q_h* in F_h). Suppose there exists an unknown exploratory distribution sequence μ = {μ_h}_{h=1}^H satisfying feature-covariance coverability with parameter C ≥ 1: for every policy π in Π and step h in [H], E_{d_h^π}[φ(x_h, a_h) φ(x_h, a_h)^T] ⪯ C · E_{μ_h}[φ(x_h, a_h) φ(x_h, a_h)^T]. The learner has online trajectory access only.

$$
\forall\pi\in\Pi,\ h\in[H]:\ \mathbb{E}_{d_h^{\pi}}[\varphi\varphi^{\top}]\preceq C\,\mathbb{E}_{\mu_h}[\varphi\varphi^{\top}]\ \Longrightarrow\ \inf_{\mathrm{Alg}}\sup_{M}\mathbb{E}_M[\mathrm{Reg}(T)]\le \mathrm{poly}(d,C,H)\sqrt{T}.
$$

Does the existence of an unknown distribution μ satisfying feature-covariance coverability (together with linear Bellman completeness, or with restricted linear value classes) imply polynomial-sample online exploration with regret poly(d, C, H) √T, even when state–action density-ratio coverability C_cov is infinite?

## What the evidence establishes

- **Zanette et al. · 19 Aug 2021** · [Section 4, Theorems 1–2, pp. 10–11, p. 10](<https://arxiv.org/pdf/2108.08812v1#page=10>) — Proves that feature-covariance coverage (relative condition number) suffices for sample-efficient offline RL under linear Bellman completeness via pessimistic actor-critic.
- **Xie et al. · 9 Oct 2022** · [Theorems 1–4, pp. 6–12, and Section 6.2, p. 16, p. 16](<https://arxiv.org/pdf/2210.04157v1#page=16>) — Proves GOLF attains Õ(√(C_cov H^2 T log |F|)) under plain coverability, proves generalized coverability fails exponentially online, and explicitly poses feature-covariance coverability as open.
- **Golowich & Moitra · 18 Jun 2024** · [Section 1, Theorem 1.1, p. 3, p. 3](<https://arxiv.org/pdf/2406.11640v2#page=3>) — Establishes computationally efficient online RL under unconstrained linear Bellman completeness, without isolating feature-covariance coverability as a standalone weaker structural condition.
- **Amortila et al. · Jul 2024** · [Section 5, Discussion, p. 8, p. 8](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/amortila24a/amortila24a.pdf#page=8>) — Extends coverability to L1 and pushforward notions for online exploration while noting that function-class-aware and feature-aware coverage notions remain open.

Offline RL guarantees that receive samples directly from μ, online guarantees assuming finite state–action density-ratio coverability C_cov, or algorithms exploiting unrestricted unconstrained linear completeness without separating feature-covariance coverability do not resolve the problem.

## Source

Tengyang Xie, Dylan J. Foster, Yu Bai, Nan Jiang, Sham M. Kakade · [The Role of Coverage in Online Reinforcement Learning](<https://arxiv.org/pdf/2210.04157v1#page=16>) · arXiv 2210.04157v1 · Section 6.2, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-728) · [All questions](../../../README.md)
