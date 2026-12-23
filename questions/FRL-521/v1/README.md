# Can tabular RL keep local gap guarantees under unknown corruption?

FRL-521 · Revision 1 · Open question · Adapted from the formulation of 7 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-521.html)

Learning theory › Reinforcement learning theory · Tabular MDPs with joint episode corruption · Clean cumulative regret

Local action-value gaps can make clean tabular reinforcement learning much easier than its worst case. Does the same local advantage persist when an adversary changes both rewards and transitions by an unknown total amount?

## Formulation

Consider a layered tabular MDP with S states counted across all layers, A actions, H steps and a fixed initial state. Assume a unique nominal optimal deterministic Markov policy from that state among policies on valid state-stage pairs. Clean and perturbed rewards lie in [0,1/H]. Before each episode’s policy is chosen, the adversary can use past outcomes to select a reward mean and transition kernel for the episode, preserving the layer structure. The learner sees only the resulting trajectory. Let ℬ and ℬₜ send v to mean reward plus expected next-state v in the clean and episode-t models. The unreported Cᵃ is H times the sum over episodes of the largest absolute difference between ℬv and ℬₜv over state-action pairs and v taking values in [0,1].

$$
R_T\le\widetilde O\!\left(\operatorname{poly}(H)\left[\min\{G,\sqrt{SAT}\}+S^2A+SA C^{\rm a}\right]\right)
$$

Can a learner given T and a confidence level δ attain this bound with probability at least 1−δ? For each episode subtract the chosen policy’s value from the optimal value, both in the clean MDP from its fixed start. R_T sums these differences. Each local gap is the clean optimal state value minus the clean value of choosing that action and then acting optimally. Let Zₒ be the state-action pairs optimal at any valid stage and let Zₛ be the rest. Put G equal to the sum of H divided by the smallest valid-stage gap for each pair in Zₛ, plus H² times the size of Zₒ divided by the smallest positive stage gap anywhere. If every action is optimal the regret is zero. The display spells out the author question using the state-action factors of the supplied-budget comparison in Equation (30).

## What the evidence establishes

- **Simchowitz & Jamieson · Dec 2019** · [Theorem 2.4 and Corollary 2.1 (pp. 5–6), p. 6](<https://proceedings.neurips.cc/paper_files/paper/2019/file/10a5ab2db37feedfdeaab192ead4ac0e-Paper.pdf#page=6>) — StrongEuler interpolates between local-gap and worst-case regret bounds in clean tabular MDPs.
- **Lykouris et al. · 1 Nov 2023** · [Equation (B.1), with the gap functional in Equation (2.3) on p. 9, p. 41](<https://arxiv.org/pdf/1911.08689v4#page=41>) — With a cap on the number of corrupt episodes, the algorithm has a local-gap guarantee and an additive corruption term. Wei et al. give the comparison with a cap on Bellman changes in Equation (30).
- **Wei et al. · Mar 2022** · [Theorem 26 and Equation (30), p. 38](<https://proceedings.mlr.press/v167/wei22a/wei22a.pdf#page=38>) — COBE gives the worst-case square-root term with additive corruption and no budget input. G-COBE adds a branch proportional to S²A divided by the gap between the best and second-best policy values from the reset state.
- **Jin et al. · Dec 2021** · [Theorem 4.1.2 and Section 2 (p. 2), p. 8](<https://proceedings.neurips.cc/paper_files/paper/2021/file/abb9d15b3293a96a3ea116867b2b16d5-Paper.pdf#page=8>) — The best-of-both-worlds guarantee uses varying losses and fixed unknown transitions, with gap and corruption expressed through a self-bounding condition on loss regret.

The budget covers errors in nominal reward means and dynamics together. The gap functional and comparator are defined by the clean MDP.

## Source

Chen-Yu Wei, Christoph Dann, Julian Zimmert · [A Model Selection Approach for Corruption Robust Reinforcement Learning](<https://proceedings.mlr.press/v167/wei22a/wei22a.pdf#page=2>) · ALT 2022 proceedings · Section 1, paragraph on tabular gap guarantees, and Section 7 (p. 16), p. 2.

[Original formulation · October 2021 preprint, p. 2](<https://arxiv.org/pdf/2110.03580v1#page=2>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-521) · [All questions](../../../README.md)
