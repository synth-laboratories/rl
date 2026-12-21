# Can a fast learner keep square-root regret when opposing moves are hidden?

FRL-099 · Revision 1 · Open question · Posed 1 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-099.html)

Learning theory › Online Markov games · Hidden opponent actions · Empirical Nash-value regret

A learner can now guarantee square-root regret against an adaptive opponent without seeing that opponent’s moves. The current method searches over exponentially many candidate value functions. Can a polynomial-time learner give the same guarantee?

## Formulation

Consider a tabular two-player zero-sum game with K episodes of H ≥ 2 steps, S stage-labeled nonterminal states and A distinct learner actions in the union of its stage action sets. Losses lie in [0,1], and the loss and transition functions are fixed and unknown. The learner knows H, K, the state spaces and its own action spaces. It observes its own action, loss and next state. Each player commits to a Markov policy for the episode. The opponent may adapt to earlier play and see the learner’s current policy before committing, with future draws hidden. Initial states can be adversarial. The benchmark is the Bellman minimax value with the opponent restricted at each state and step to the distributions prescribed there by its K actual episode policies.

$$
\Pr\{\mathrm{ENR}_K\le\widetilde O(H^{3/2}S\sqrt{AK})\}\ge 1-\delta
$$

Does there exist an algorithm with total computation polynomial in H, S, A, K and log(1/δ) that, for every game and every admissible opponent, achieves this guarantee for every δ in (0,1)? Empirical Nash-value regret ENRₖ sums the expected loss under each episode’s actual policy pair minus the empirical benchmark at that episode’s initial state.

## What the evidence establishes

- **Liu et al. · 1 Nov 2026** · [Theorem 2.1, p. 13](<https://arxiv.org/pdf/2611.01649v1#page=13>) — The authors obtain the displayed high-probability regret bound, independently of the opponent’s action-space size. The implementation stores and optimizes over a grid of candidate values whose size grows exponentially with the number of states.
- **Liu et al. · 29 Jun 2026** · [Appendix D, Theorem 27, p. 35](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/liu26b/liu26b.pdf#page=35>) — Adaptive epoch V-learning improves the bound when the opponent varies little, including a square-root episode rate against a fixed opponent. Its worst-case bound grows as K²⁄³ up to logarithms and game factors.
- **Tian et al. · 1 Jul 2021** · [Theorem 2, p. 6](<https://proceedings.mlr.press/v139/tian21b/tian21b.pdf#page=6>) — Earlier V-learning attains a K²⁄³ episode rate against the ordinary Nash-value benchmark with hidden opponent actions. That benchmark allows all opponent action distributions in the Bellman recursion and is therefore weaker.

Observing the opponent’s chosen actions, controlling it in self-play or switching to the ordinary Nash-value benchmark changes the problem.

## Source

Junyan Liu, Haipeng Luo, Lillian J. Ratliff, Zihan Zhang · [Near-Optimal √K-Regret for Online Learning in Uninformed Markov Games](<https://arxiv.org/pdf/2611.01649v1#page=14>) · arXiv 2611.01649v1 · Section 3, Computational efficiency, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-099) · [All questions](../../../README.md)
