# Do extra bad arms force smaller steps for logarithmic policy-gradient regret?

FRL-271 · Revision 2 · Preprint claim · Posed Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-271.html)

Optimization › Policy gradient regret · Bandit with inferior copies · Expected cumulative regret

Adding worse arms leaves the best arm and its nearest competitor unchanged. Does the step size needed for logarithmic expected regret shrink with the number of inferior arms?

## Formulation

Fix K≥3 and numbers Δ, μ∈(0,1). Arm 1 gives +1 with probability (1+Δ)/2 and −1 otherwise. Arm 2 always gives zero, and arms 3 through K always give −μ. The reward at each pull is a fresh draw from the chosen arm. Start all K logits at zero. In round t, let πₜ be their softmax, draw Aₜ from πₜ, and update θₜ₊₁=θₜ+ηXₜ(e_{Aₜ}−πₜ) using the observed reward Xₜ and a fixed positive η, where e_{Aₜ} is the chosen arm's coordinate vector. Let r(a) be the mean of arm a. Measure expected cumulative regret R_T=E[∑_{t=1}^T(Δ−r(Aₜ))] over T rounds, holding K, Δ, μ, and η fixed as T grows.

$$
R_T=O(\log T)\quad\Longrightarrow\quad\eta<\frac{2\Delta}{(K-1)(1-\Delta)}
$$

Does this necessary condition hold on every member of the specified family? The statement includes equality at the proposed threshold on the side where the authors predict failure of logarithmic regret. Constants in the bound can depend on the fixed instance and step size.

## What the evidence establishes

- **Baudry et al. · Dec 2025** · [Theorem 2, p. 6](<https://papers.neurips.cc/paper_files/paper/2025/file/a4e683f0ce6b91e7fbdae9d32642d88f-Paper-Conference.pdf#page=6>) — If every inferior arm pays zero, the same update incurs polynomial expected regret for steps above (K−1)/K times log((1+Δ)/(1−Δ)). For small gaps this threshold is of order Δ uniformly in K≥2.
- **Baudry et al. · Dec 2025** · [Theorem 3, p. 7](<https://papers.neurips.cc/paper_files/paper/2025/file/a4e683f0ce6b91e7fbdae9d32642d88f-Paper-Conference.pdf#page=7>) — A separate lower bound shows that at fixed minimum gap, some instances incur polynomial expected regret for steps larger than a constant times 1/(K−1). The conjecture specifies one family and a threshold depending jointly on the gap and arm count.
- **Baudry · 16 Nov 2026** · [Theorem 2.1, p. 4](<https://dbaudry.github.io/files/research/sgb-regret.pdf#page=4>) — For arbitrary unequal suboptimal gaps, a Lyapunov bound gives logarithmic expected regret under a sufficient step restriction that involves reward moments, the smallest gap, and the arm count.
- **Robertson et al. · Dec 2025** · [Theorem 4.2 and Appendix Theorem E.1 on p. 32, p. 6](<https://papers.neurips.cc/paper_files/paper/2025/file/17a84369cf6e2803101294b5d74dd92c-Paper-Conference.pdf#page=6>) — The same update converges in value almost surely at every positive fixed step, including with tied means. The rate result bounds average suboptimality after a sufficiently late iterate along the trajectory.
- **Agrawal · 14 Dec 2026** · [Theorem 3, part 2 and Proposition F.3 on p. 36, p. 5](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=5>) — Yes. Agrawal reports polynomial regret for any fixed step above log((1+Δ)/(1−Δ))/K on this family. This includes equality at the larger threshold in the question. The accompanying Lean files cover auxiliary results.

Changing the signs of the deterministic inferior rewards, adding a reward baseline, or resetting or decreasing the step changes the bandit family or update.

## Source

Dorian Baudry, Emmeran Johnson, Simon Vary, Ciara Pike-Burke, Patrick Rebeschini · [Does Stochastic Gradient really succeed for Bandits?](<https://papers.neurips.cc/paper_files/paper/2025/file/a4e683f0ce6b91e7fbdae9d32642d88f-Paper-Conference.pdf#page=46>) · NeurIPS 2025 · Appendix D.3, Conjecture 2. See Algorithm 1 on p. 22., p. 46.

[Earlier formulation · EWRL 2025 manuscript, p. 39](<https://openreview.net/pdf?id=rSruZDo2E7#page=39>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-271) · [All questions](../../../README.md)
