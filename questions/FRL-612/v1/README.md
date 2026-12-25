# What is the exact minimax regret of linear contextual bandits under joint differential privacy?

FRL-612 · Revision 1 · Open question · Adapted from the formulation of Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-612.html)

Exploration › Private contextual bandits · Joint differential privacy · Minimax regret

Under (ε,δ)-joint differential privacy, stochastic linear contextual bandits with K arms in ℝᵈ have lower bound Ω(√(dT log K) + d/(ε+δ)) while the best known upper bound pays an additional O(d^(3/4) √(T log(1/δ))/√ε) privacy-regret term. Is the √T/√ε coupling necessary?

## Formulation

Consider a T-round d-dimensional stochastic linear contextual bandit where at round t a user supplies context vectors {x_{t,a}}_{a=1}^K in B₂ᵈ, the learner chooses arm Aₜ and observes bounded reward ⟨θ⋆, x_{t,Aₜ}⟩ + ηₜ (‖θ⋆‖₂ ≤ 1, 1-sub-Gaussian noise). A policy is (ε,δ)-Jointly Differentially Private (JDP) if changing any single user's context and reward shifts the distribution of all other users' actions A_{-t} by at most (e^ε, δ).

$$
\Omega\!\left(\sqrt{dT\log K}+\frac{d}{\varepsilon+\delta}\right)\le R^\star_{\mathrm{JDP}}(d,K,T,\varepsilon,\delta)\le \widetilde{O}\!\left(d\sqrt{T}+\frac{d^{3/4}\sqrt{T\log(1/\delta)}}{\sqrt{\varepsilon}}\right).
$$

Determine the tight minimax regret R⋆_JDP(d,K,T,ε,δ) of (ε,δ)-JDP linear contextual bandits, in particular whether the privacy cost must scale multiplicatively with √T (as √(T/ε)) or can be reduced to an additive poly(d, log T)/ε penalty.

## What the evidence establishes

- **Shariff & Sheffet · 28 Sept 2018** · [Theorem 11 and Section 4, pp. 4–7, p. 4](<https://arxiv.org/pdf/1810.00068v1#page=4>) — Proves the Õ(d√T + d^(3/4) √(T log(1/δ))/√ε) upper bound for (ε,δ)-JDP linear contextual bandits via the tree-based mechanism on Gram matrices.
- **Azize & Basu · Jun 2024** · [Section 3, pp. 4–5, p. 4](<https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=4>) — Highlights the gap between the √(T/ε) upper bound and the additive d/(ε+δ) lower bound, posing the exact minimax complexity of JDP linear contextual bandits as a COLT open problem.

Privacy is exact (ε,δ)-JDP (not the stronger local DP model, where Ω(√T/ε) is known to be unavoidable). Contexts may be chosen adversarially (obliviously) before play.

## Source

Achraf Azize, Debabrota Basu · [Open Problem: What is the Complexity of Joint Differential Privacy in Linear Contextual Bandits?](<https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=4>) · COLT 2024 · PMLR 247 · Section 3, The gap between upper and lower bounds, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-612) · [All questions](../../../README.md)
