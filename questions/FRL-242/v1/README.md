# Can smooth fictitious play approach exact equilibrium as exploration fades?

FRL-242 · Revision 1 · Open question · Posed 7 Jul 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-242.html)

Learning theory › Learning in games · Identical-interest stochastic games · Stationary Nash convergence

Smooth fictitious play uses randomization to keep learning the consequences of joint actions. Can a team gradually remove the smoothing while still reaching the exact equilibrium set?

## Formulation

Use a finite identical-interest game with discount δ in (0,1) and unknown rewards and transitions. For some fixed length, any joint-action sequence of that length takes any state to any target state with positive probability. Players see each state and joint action and a shared bounded reward with the correct conditional mean. Use MFP’s statewise empirical action marginals xₙ and empirical model. Players independently draw entropy-regularized best responses in the realized state. In every state use step β/(n+1) with fixed positive β to update continuation estimates toward the model’s Bellman return under the product of empirical marginals plus their weighted joint entropy. The return uses reward weight 1−δ and discount δ. Use εₙ in both updates.

$$
\epsilon_n\downarrow0,\qquad\operatorname{dist}(x_n,\mathcal N_0)\longrightarrow 0\quad\text{almost surely}
$$

Which positive deterministic schedules decreasing to zero guarantee almost-sure convergence in distance to the unregularized stationary Nash set N₀ along one trajectory? A sufficient condition can specify its dependence on the game. Shared bounded reward feedback, common finite initial continuation estimates and fixed common defaults for as-yet unseen states and actions specify one case of the authors’ question.

## What the evidence establishes

- **Baudin & Laraki · Nov 2022** · [Theorem 3.1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2022/file/7f7fa581cc8a1970a4332920cdf87395-Paper-Conference.pdf#page=6>) — For a fixed positive smoothing weight, the empirical action frequencies approach the set of regularized stationary equilibria almost surely.
- **Baudin & Laraki · Jul 2022** · [Theorem 4.1, p. 6](<https://proceedings.mlr.press/v162/baudin22a/baudin22a.pdf#page=6>) — An earlier asynchronous fictitious-play rule reaches the exact stationary equilibrium set almost surely in identical-interest ergodic games when players know the model.
- **Donmez et al. · 14 Mar 2025** · [Theorem 1 and Table 2, p. 10](<https://arxiv.org/pdf/2302.09806v4#page=10>) — An episodic logit-Q variant in stochastic teams reaches team-optimal estimated play under its revision and step-size conditions. It learns joint-action values and uses a strategy supported on the most frequent joint actions.
- **Ünlü et al. · 3 Dec 2026** · [Theorem 1, p. 8](<https://arxiv.org/pdf/2612.06568v1#page=8>) — A different Q-learning update with visitation-scaled softmax reaches a fixed-temperature approximate Nash set almost surely in Markov potential games while observing only own actions.

The target concerns the product of statewise empirical marginals along a single continuing trajectory in an identical-interest game with observed joint actions.

## Source

Lucas Baudin, Rida Laraki · [Smooth Fictitious Play in Stochastic Games with Perturbed Payoffs and Unknown Transitions](<https://proceedings.neurips.cc/paper_files/paper/2022/file/7f7fa581cc8a1970a4332920cdf87395-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 6, second open direction, with the discrete MFP rule on p. 6, p. 10.

[July 2022 preprint, p. 9](<https://arxiv.org/pdf/2207.03109v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-242) · [All questions](../../../README.md)
