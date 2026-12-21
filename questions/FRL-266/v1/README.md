# Can agents pool experience at the task-dissimilarity threshold?

FRL-266 · Revision 1 · Conjecture · Posed 19 Jul 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-266.html)

Exploration › Multi-task exploration · Parallel episodic MDPs · Collective regret

Agents can share visits to state-action pairs when a large optimality gap makes the pooled information useful. Zhang and Wang conjecture that the required gap can be smaller by a factor of the episode horizon.

## Formulation

There are M unknown H-step MDPs sharing S layered states, A actions and an initial-state law. From each state-action pair, tasks have reward means within a known ε and transition probabilities within ε/H in ℓ₁. Rewards lie in [0,1]. In each of K rounds the agents act independently in their own environments given the past, then can share observations. Let Iη contain each pair for which V*−Q* is at least 96Hη in at least one task. Collective pseudo-regret Reg(K) sums each episode policy’s expected return shortfall from the optimum for its own task.

$$
\mathrm{Reg}(K)\le\widetilde O\big(MH\sqrt{|I_{c\epsilon/H}^{c}|K}+H\sqrt{M|I_{c\epsilon/H}|K}+MH^4S^2A\big)
$$

For one universal constant c greater than zero, can an algorithm guarantee this bound with probability at least one minus δ for every allowed instance? This is the gap-independent part of the authors’ conjecture. It would reduce the pooling threshold from a gap of order Hε to a gap of order ε. The gap test uses the largest gap across tasks.

## What the evidence establishes

- **Zhang & Wang · Dec 2021** · [Theorem 5, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2021/file/a440a3d316c5614c7a9310e902f4a43e-Paper.pdf#page=8>) — MULTI-TASK-EULER proves the stated regret expression with Iε. Pairs in that set benefit from observations gathered across agents.
- **Zhang & Wang · Dec 2021** · [Theorem 7, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2021/file/a440a3d316c5614c7a9310e902f4a43e-Paper.pdf#page=9>) — For suitable ε and constructed instances, the expected-regret lower bound uses the smaller threshold ε/(192H) and the same leading dependence on agents and episodes. Its small-threshold set has at least the prescribed size.
- **Woo et al. · 7 Nov 2026** · [Theorem 1 and Section 3 on p. 4, p. 5](<https://arxiv.org/pdf/2611.12964v1#page=5>) — PF-UCBVI obtains a pooled square-root dependence on the number of agents in total regret against personalized policies when all transition kernels agree and each agent knows its own reward function.
- **Labbi et al. · May 2025** · [Theorem 4.1, p. 6](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/labbi25a/labbi25a.pdf#page=6>) — Fed-UCBVI learns across heterogeneous dynamics with a network speedup and a term linear in time for heterogeneity. It benchmarks against the best shared policy.

The regret benchmark uses each agent's own optimal policy and the environments may have different transition kernels.

## Source

Chicheng Zhang, Zhi Wang · [Provably Efficient Multi-Task Reinforcement Learning with Model Transfer](<https://proceedings.neurips.cc/paper_files/paper/2021/file/a440a3d316c5614c7a9310e902f4a43e-Paper.pdf#page=9>) · NeurIPS 2021 · Section 4.2, paragraph after Theorem 8, p. 9.

[Original formulation · 2021 preprint, p. 9](<https://arxiv.org/pdf/2107.08622v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-266) · [All questions](../../../README.md)
