# Can exploration before seeing any rewards avoid a burn-in cost?

FRL-160 · Revision 1 · Open question · Posed 14 Apr 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-160.html)

Exploration › Reward-agnostic exploration · Episodic tabular MDP · Exploration episodes

One set of exploratory episodes can help solve several tasks in the same environment. Can the episode count match the known single-task rate up to logarithms when the task rewards are revealed only after exploration?

## Formulation

Consider an episodic tabular MDP with S states, A actions, H steps and unknown stage-dependent dynamics. Each episode starts from an independent draw from a fixed unknown distribution. The learner chooses its actions and observes the resulting states. A list ℛ of M deterministic stage-dependent reward functions with values in [0,1] is fixed independently of exploration, with M at most polynomial in S, A and H. The learner receives this list only after collecting N episodes. It then returns a policy for each reward using those episodes alone. For each reward r, Vᵣ is the expected total reward from the initial distribution.

$$
N\le\widetilde O(SAH^3/\varepsilon^2),\qquad\max_{r\in\mathcal R}(V_r^*-V_r^{\widehat\pi_r})\le\varepsilon
$$

Can a learner achieve the displayed rate for every such MDP and each fixed list, with probability at least 1−δ that all returned policies satisfy the value bound? The error ε and failure probability δ range over (0,1). The episode count includes all preliminary sampling. The bound suppresses only logarithmic factors in the displayed parameters, M and 1/δ. Computation is unrestricted.

## What the evidence establishes

- **Li et al. · 23 May 2024** · [Theorem 1 and Eq. (46), p. 13](<https://arxiv.org/pdf/2304.07278v2#page=13>) — Theorem 1 reaches the leading sample rate for a fixed finite list when ε is small enough that its preliminary exploration cost is dominated by the main term.
- **Ridel & Cohen · 29 Sept 2026** · [Proposition 3.1 and Algorithm 1, with Theorem 5.1 on pp. 7–8, p. 4](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/ridel26a/ridel26a.pdf#page=4>) — The full episode bound adds a term of order S²AH⁴/ε to the displayed target, up to logarithms. Theorem 5.1 counts the final dataset after the exploration policy has been constructed.
- **Chen & Zhang · 29 Sept 2026** · [Theorem 1 and Discussion on p. 10, p. 6](<https://arxiv.org/pdf/2609.36486v1#page=6>) — The same leading sample rate holds across accuracy levels when the learner can use the reward list during exploration. The authors ask if the delayed-list case can attain that rate too.

Allowing the reward to be any function selected after inspecting the exploration data turns this into the uniform reward-free problem.

## Source

Gen Li, Yuling Yan, Yuxin Chen, Jianqing Fan · [Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning](<https://arxiv.org/pdf/2304.07278v2#page=30>) · arXiv 2304.07278v2 · Section 8, Discussion, with the reward-agnostic model on p. 6 and Theorem 1 on p. 13, p. 30.

[Original formulation · 2023 preprint v1, Discussion, p. 29](<https://arxiv.org/pdf/2304.07278v1#page=29>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-160) · [All questions](../../../README.md)
