# Can a nonlinear learner explore in a number of deployments linear in the horizon?

FRL-107 · Revision 1 · Open question · Posed Nov 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-107.html)

Exploration › Reward-free exploration · General value functions · Policy deployments

In reward-free exploration, an agent collects experience before seeing the task. Can it do so in a number of policy deployments proportional to the episode length when its value-function class can be nonlinear?

## Formulation

Use an H-step episodic MDP with unknown transitions and a fixed start. A given class F contains the conditional expectation of every next-state value in [0,H] at each stage. The downstream reward at each stage belongs to a given class R of functions in [0,1]. Let d bound the eluder dimension of F and C bound log covering numbers of F, R and state–action pairs in the metric induced by F, at the statistical accuracies in Kong et al. Each deployment runs one policy or a fixed mixture for L full episodes, with L set in advance and shared across deployments. On one event of probability at least 1−δ, the learner must be able to return an ε-optimal policy from the initial state for every allowed reward revealed after collection, using the collected data alone.

$$
K=O(H),\qquad L=\operatorname{poly}(d,C,H,1/\varepsilon,\log(1/\delta))
$$

Can K be bounded by a constant times H independently of d and C while keeping L polynomial? The value-function closure and covering assumptions specify the extension in the reward-free model of Kong et al. The episode budget must hold uniformly without a lower bound on the reachability of states or features.

## What the evidence establishes

- **Zhang et al. · Nov 2025** · [Theorem 4, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/240cc9ac4789351653d13cfcba4ee85c-Paper-Conference.pdf#page=9>) — For linear MDPs, H deployments and a polynomial episode budget suffice uniformly over all allowed linear rewards, with no reachability coefficient in the budget.
- **Kong et al. · 18 Apr 2023** · [Theorem 4 and its formal statement on p. 24, p. 11](<https://arxiv.org/pdf/2106.07203v2#page=11>) — Under transition closure the learner uses polynomially many episodes, with a class-dependent bound on policy changes. It can use fresh observations to decide after each episode whether to switch.
- **Chen et al. · Dec 2022** · [Theorem 1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2022/file/8433bb4f7477bf8202614ce1ae8b1169-Paper-Conference.pdf#page=6>) — Fully adaptive exploration is sample-efficient under reward-uniform realizability, Bellman completeness and a bound on Bellman–eluder dimension. Its data collection has no linear-in-H deployment bound.
- **Zhang et al. · Jul 2024** · [Corollaries 5.2 and 5.4, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/zhang24ci/zhang24ci.pdf#page=7>) — Variance-weighted exploration strengthens episode bounds under general function approximation. The exploration policy is recomputed using the latest data, with no bound of order H on fixed-size deployments.

Each deployment uses a fixed batch size chosen in advance, so adapting the stopping time to trajectories within a deployment gives a different guarantee.

## Source

Zihan Zhang, Yuxin Chen, Jason D. Lee, Simon S. Du, Lin F. Yang, Ruosong Wang · [Deployment Efficient Reward-Free Exploration with Linear Function Approximation](<https://papers.neurips.cc/paper_files/paper/2025/file/240cc9ac4789351653d13cfcba4ee85c-Paper-Conference.pdf#page=10>) · NeurIPS 2025 · Section 7, Conclusion, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-107) · [All questions](../../../README.md)
