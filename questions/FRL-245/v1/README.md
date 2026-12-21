# Can square-root regret survive forbidden transitions under noisy sensing?

FRL-245 · Revision 1 · Open question · Posed Dec 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-245.html)

Partial observability › Average-reward POMDPs · Continuing noisy interaction · High-probability regret

Noisy observations can suffice to estimate a hidden-state model even when some transitions have probability zero. Russo, Metelli and Restelli ask whether regret guarantees can extend to such models.

## Formulation

A learner controls a continuing finite POMDP from an arbitrary initial belief without resets. The invertible action transition matrices and the action-independent observation matrix O are unknown. The smallest column singular value of O is at least a positive α, and rewards r(o)∈[0,1] are known. For each deterministic stationary belief policy, the state-action law converges to a limit independent of the initial belief. In that limit, every action with positive probability has positive joint probability with every state. Allow the source’s optimal belief-policy planning oracle. Let ρ* be the optimal stationary belief-policy average reward.

$$
T\rho^\star-\sum_{t=0}^{T-1}r(o_t)\le\widetilde O(\sqrt T)
$$

Can one learner attain this rate on every such model, for each failure probability δ∈(0,1) and every sufficiently large fixed T, with probability at least one minus δ? Allow constants that depend on the model and logarithmic factors in T and 1/δ. Section 8 asks to relax one-step reachability. Keeping the square-root rate and substituting the source’s per-action ergodicity condition specify the version posed here.

## What the evidence establishes

- **Russo et al. · Dec 2025** · [Theorem 6.2, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/4b5f30bbb4e7568f0326fba2da7516cc-Paper-Conference.pdf#page=9>) — Mixed Spectral UCRL gives a high-probability square-root-in-time bound up to logarithms and a coverage factor when every entry of every action transition matrix is strictly positive.
- **Russo et al. · Dec 2025** · [Theorem 5.4, p. 8](<https://papers.neurips.cc/paper_files/paper/2025/file/4b5f30bbb4e7568f0326fba2da7516cc-Paper-Conference.pdf#page=8>) — Mixed spectral estimation recovers the parameters under per-action ergodicity from data gathered under multiple belief policies, with sufficient samples for each action.
- **Azizzadenesheli et al. · Jun 2016** · [Theorem 4, p. 18](<https://proceedings.mlr.press/v49/azizzadenesheli16a.pdf#page=18>) — SM-UCRL allows zero transition entries under different identification and ergodicity assumptions. Its square-root regret guarantee competes with exploratory stochastic memoryless policies.
- **Xiong et al. · 16 Jul 2022** · [Theorem 1, with Assumption 1 on p. 11, p. 25](<https://arxiv.org/pdf/2107.03635v4#page=25>) — SEEU gives a two-thirds-power regret rate in an unknown average-reward POMDP. Like the square-root guarantee, its assumptions require strictly positive transition probabilities.
- **Zhang et al. · 9 Nov 2026** · [Theorem 3.14, p. 6](<https://arxiv.org/pdf/2611.12575v1#page=6>) — Likelihood proximity gives parameter recovery up to relabeling under behavior-policy coverage and mixing. It bounds estimation error from the specified behavior data.

The comparator is an optimal policy on beliefs in the same continuing process. The learner may use an optimal planning oracle on its candidate models.

## Source

Alessio Russo, Alberto Maria Metelli, Marcello Restelli · [Spectral Learning for Infinite-Horizon Average-Reward POMDPs](<https://papers.neurips.cc/paper_files/paper/2025/file/4b5f30bbb4e7568f0326fba2da7516cc-Paper-Conference.pdf#page=10>) · NeurIPS 2025 · Section 8, final paragraph, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-245) · [All questions](../../../README.md)
