# Does vanilla single-sample Posterior Sampling for Reinforcement Learning (PSRL) without posterior inflation achieve minimax-optimal or polynomial frequentist regret?

FRL-732 · Revision 1 · Open question · Adapted from the formulation of 28 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-732.html)

Exploration › Frequentist regret of vanilla PSRL · Episodic tabular MDPs with uninflated single-sample Dirichlet PSRL · High-probability worst-case regret

Vanilla single-sample PSRL attains near-optimal Bayesian regret, yet every known frequentist high-probability regret bound for Dirichlet posterior sampling inflates posterior variance and maximizes over multiple samples. Whether unmodified single-sample PSRL attains minimax-optimal Õ(√(H^3 S A T)) or even polynomial-in-(S, A, H) √T frequentist regret remains open.

## Formulation

Consider an episodic finite-horizon inhomogeneous tabular MDP M = (S, A, H, {p_h}_{h=1}^H, {r_h}_{h=1}^H) with |S| = S, |A| = A, known rewards in [0, 1], and T episodes. In vanilla PSRL, the learner places an uninflated independent Dirichlet prior Dir(α_0) (with α_0 = O(1), inflation factor κ = 1) on each transition vector p_h(· | s, a), updates to the exact Bayesian posterior Dir(α_0 + n_h^{t-1}(· | s, a)), draws a single transition sample (J = 1) per (h, s, a), and executes the optimal policy π^t of the sampled MDP M̃^t.

$$
\sup_{M\in\mathcal{M}_{S,A,H}}\sum_{t=1}^{T}\bigl(V_1^{*,M}(s_1)-V_1^{\pi^t,M}(s_1)\bigr)\le \widetilde{O}\bigl(\sqrt{H^3SAT}\bigr)\quad\text{for vanilla PSRL }(J=1,\ \kappa=1).
$$

With probability at least 1 − δ uniformly over every fixed deterministic MDP M in M_{S,A,H}, does unmodified single-sample uninflated Dirichlet PSRL (J = 1, κ = 1) achieve minimax-optimal Õ(√(H^3 S A T)) frequentist regret—or even poly(S, A, H) √T regret—or can worst-case MDPs trigger catastrophic randomization bias and exponential frequentist regret?

## What the evidence establishes

- **Osband et al. · 4 Jun 2013** · [Section 3, Theorem 1, p. 3, p. 3](<https://arxiv.org/pdf/1306.0940v1#page=3>) — Proves near-optimal Bayesian expected regret for vanilla single-sample PSRL using posterior symmetry, which does not yield worst-case frequentist guarantees.
- **Agrawal & Jia · 19 May 2017** · [Section 2, Theorem 1, p. 5, p. 5](<https://arxiv.org/pdf/1705.07041v1#page=5>) — Establishes the first frequentist high-probability regret bound for posterior sampling in communicating MDPs, requiring O(S) posterior samples and Dirichlet inflation with suboptimal scaling.
- **Tiapkin et al. · Dec 2022** · [Section 3, Theorem 3.1, p. 5, and Section 5, p. 10, p. 10](<https://proceedings.neurips.cc/paper_files/paper/2022/file/45e15bae91a6f213d45e203b8a29be48-Paper-Conference.pdf#page=10>) — Proves minimax-optimal Õ(√(H^3 S A T)) frequentist regret for OPSRL using J = O(log(SAHT/δ)) samples and Dirichlet inflation, leaving uninflated single-sample PSRL open.

Bayesian regret bounds averaged over a prior, frequentist bounds requiring posterior variance inflation (κ strictly above 1), optimistic pseudo-states, or multi-sample Bellman maxima (J strictly above 1) do not resolve vanilla single-sample PSRL.

## Source

Daniil Tiapkin, Denis Belomestny, Daniele Calandriello, Éric Moulines, Rémi Munos, Alexey Naumov, Mark Rowland, Michal Valko, Pierre Ménard · [Optimistic Posterior Sampling for Reinforcement Learning with Few Samples and Tight Guarantees](<https://proceedings.neurips.cc/paper_files/paper/2022/file/45e15bae91a6f213d45e203b8a29be48-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 3, Theorem 3.1, p. 5, and Section 5, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-732) · [All questions](../../../README.md)
