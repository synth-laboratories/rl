# Does the threshold-aware distributional Bellman operator converge globally?

FRL-438 · Revision 1 · Open question · Posed Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-438.html)

Learning theory › Distributional control · Finite discounted MDP · Wasserstein convergence

Learning the distribution of discounted returns can help a policy avoid especially bad outcomes. A proposed Bellman backup for this purpose has an optimal fixed point, but arbitrary starting distributions might follow a different limiting behavior.

## Formulation

Take a finite discounted MDP with bounded countable rewards, joint law p(r,y|x,a), discount γ∈(0,1), start x₀ and static lower-tail CVaR Cα(Z)=maxₛ(s−α⁻¹E[(s−Z)₊]) for α∈(0,1]. An augmented policy π̃* on states (x,s) is optimal for negative expected shortfall from every augmented state and maximizes static CVaR from x₀ with initial threshold the optimal α-quantile. Assume the original MDP has a unique α-CVaR-optimal policy π* (in the sense of Propositions 2–4), which is stationary and deterministic, and that its choices agree with those of the augmented optimizer on the active pairs. Define S*(x) to contain every threshold s reached at x with positive probability under this augmented policy from the initial pair, using s′=(s−r)/γ. Fix ψ(x)∈S*(x) at every x. Assume also π̃*(y,(ψ(x)−r)/γ)=π*(y) whenever p(r,y|x,a) is positive, for every first action a. For a law table U with finite moments of all orders, TψU(x,a) is the law of R+γY. Draw (R,X′) from p, choose a′ to maximize −E[( (ψ(x)−R)/γ−Z)₊] for Z∼U(X′,a′), then draw Y from U(X′,a′).

$$
\lim_{k\to\infty}\max_{x,a}W_1((\widetilde T^\psi)^k U(x,a),Z^{\pi^*}(x,a))=0
$$

Does the equality hold for every initial U under the conditions of Propositions 3–4? Z^π* is the law table for a prescribed first action followed by π*. W₁ is the 1-Wasserstein distance. As in the source, the static CVaR optimum in the original MDP is assumed unique and stationary. Use the lower α-quantile and a deterministic action order for backup ties as explicit conventions.

## What the evidence establishes

- **Lim & Malik · Nov 2022** · [Proposition 1, p. 5](<https://papers.nips.cc/paper_files/paper/2022/file/c88a2bd0e793550d0e885aa6e31ca277-Paper-Conference.pdf#page=5>) — Greedy action selection based on the local CVaR of return distributions can miss both the static and the dynamic CVaR optimum.
- **Lim & Malik · Nov 2022** · [Propositions 3 and 4, p. 7](<https://papers.nips.cc/paper_files/paper/2022/file/c88a2bd0e793550d0e885aa6e31ca277-Paper-Conference.pdf#page=7>) — Propositions 3 and 4 establish the stated fixed-point property on optimal actions and, with the additional agreement premise, on all actions. The authors then explicitly ask whether the iterates converge from arbitrary distributions.
- **Zhou et al. · 1 Nov 2025** · [Appendix A.3 and Section 4, p. 10](<https://arxiv.org/pdf/2307.00547v2#page=10>) — This later work identifies the missing convergence result and uses a different, history-based return representation to derive policy improvement.
- **Muni et al. · 30 Jun 2026** · [Theorem 4.2, p. 5](<https://arxiv.org/pdf/2602.03778v2#page=5>) — A redesigned scalar Bellman operator on augmented states is a discount contraction after reward redistribution. It solves a static CVaR dynamic program using a different value representation and update.

Replacing the fixed state-indexed ψ with the observed full reward history, using the dynamic CVaR criterion, or adding quantile projection changes the operator being studied.

## Source

Shiau Hong Lim, Ilyas Malik · [Distributional Reinforcement Learning for Risk-Sensitive Policies](<https://papers.nips.cc/paper_files/paper/2022/file/c88a2bd0e793550d0e885aa6e31ca277-Paper-Conference.pdf#page=7>) · NeurIPS 2022 · Section 2.3, question following Proposition 4, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-438) · [All questions](../../../README.md)
