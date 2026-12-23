# Can low Bellman–Eluder dimension give regret linear in total corruption?

FRL-516 · Revision 1 · Open question · Adapted from the formulation of 7 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-516.html)

Learning theory › Reinforcement learning theory · Episodic value-function approximation · Clean cumulative regret

A small Bellman-eluder dimension can make online reinforcement learning tractable even when its value class has large ordinary eluder dimension. Can that structural advantage survive a few episodes with large corruptions?

## Formulation

Start each of T episodes in the same state of a layered, horizon-H MDP. From the past, an adversary chooses the current mean reward and transition kernel before the learner selects its episode policy. Clean and observed rewards lie in [0,1/H]. The learner receives the resulting trajectory and a finite stagewise Q-function class F with outputs in [0,1]. It contains the clean optimal Q-function and is closed under clean Bellman optimality backups from the next stage. Let ℬ and ℬₜ map a bounded next-state value v to mean reward plus expected v under the clean and episode-t models. The charge cₜ is H times the supremum of the absolute difference between ℬv and ℬₜv over state-action pairs and v taking values in [0,1]. Write Cᵃ for the sum of these charges. The learner receives no corruption bound.

$$
R_T\le\widetilde O\!\left(\operatorname{poly}(H,1+d_{\rm BE})(\sqrt T+C^{\rm a})\right)
$$

Can a learner given T and a confidence level δ achieve this bound with probability at least 1−δ? For each episode subtract the chosen policy’s value from the optimal value, both in the clean MDP from its fixed start. R_T sums these differences. Here d_BE is the Q-type Bellman-eluder dimension of the clean Bellman residual class at scale T⁻¹ᐟ². As in the clean GOLF theorem, take the smaller dimension for point masses and for clean state-action visitation laws of greedy policies induced by F, using a fixed known tie rule. The displayed comparison specifies the finite-class, fixed-start version with polynomial overhead in the horizon and dimension and logarithmic overhead in the class size and confidence.

## What the evidence establishes

- **Jin et al. · Dec 2021** · [Theorem 15 and Definition 8 (p. 6), p. 9](<https://proceedings.neurips.cc/paper_files/paper/2021/file/6f5e4e86a87220e5d361ad82f1ebc335-Paper.pdf#page=9>) — Clean GOLF attains square-root regret at scale T⁻¹ᐟ² under realizability and generalized completeness.
- **Wei et al. · Mar 2022** · [Theorem 45, Appendix G.5, p. 54](<https://proceedings.mlr.press/v167/wei22a/wei22a.pdf#page=54>) — COBE with Robust GOLF handles unknown corruption with a penalty tied to √(T times the sum of squared episode charges), which can exceed their simple sum.
- **Ye et al. · Jul 2023** · [Theorem 4.2, Section 4.3 and Appendix A (pp. 7–8, 11), p. 7](<https://proceedings.mlr.press/v202/ye23d/ye23d.pdf#page=7>) — Theorem 4.2 gives additive corruption using ordinary eluder dimension and the paper’s Bellman completeness assumptions. Section 4.3 applies COBE to remove the budget input for a weak adversary. Appendix A explains why low Bellman-eluder dimension alone does not imply the needed complexity bound.
- **Ye et al. · Jul 2024** · [Theorem 4.1 and Section 2 (p. 2), p. 6](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/ye24a/ye24a.pdf#page=6>) — A model-based guarantee with a supplied budget cap gives additive dependence on transition corruption. It assumes known rewards and low model-eluder dimension for a supplied transition class.

The guarantee should be uniform over the timing of corruption. Both rewards and transitions can change, and the episode charge measures their joint effect on all bounded next-state values.

## Source

Chen-Yu Wei, Christoph Dann, Julian Zimmert · [A Model Selection Approach for Corruption Robust Reinforcement Learning](<https://proceedings.mlr.press/v167/wei22a/wei22a.pdf#page=4>) · ALT 2022 proceedings · Section 1, final open question before Section 2, p. 4.

[Original formulation · October 2021 preprint, p. 3](<https://arxiv.org/pdf/2110.03580v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-516) · [All questions](../../../README.md)
