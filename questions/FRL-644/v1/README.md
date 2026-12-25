# Can a model-free oracle-efficient algorithm achieve polynomial sample complexity and sharp horizon scaling in imitation learning from observation alone?

FRL-644 · Revision 1 · Open question · Adapted from the formulation of 22 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-644.html)

Imitation learning › Imitation from observation · Action-free online ILfO · Model-free sample and horizon complexity

Imitation learning from state-only trajectories without expert actions is exponentially harder than passive behavior cloning, and the MobILE algorithm solves it statistically only via realizable transition-model learning and intractable optimistic model planning. Can a model-free algorithm solve ILfO with sharp horizon dependence?

## Formulation

Consider an episodic MDP with horizon H, unknown transitions P, unknown rewards with normalized episode return in [0, 1], and an unknown expert policy π^e. The learner receives N_e state-only expert trajectories (s_1, …, s_H) with no action labels and interacts online with the environment for K reward-free episodes. The goal is to output a policy whose return matches V^(π^e) within ε with probability at least 1 − δ without maintaining a realizable forward transition model class P.

$$
V^{\pi^e} - V^{\widehat\pi} \le \varepsilon,\qquad N_e,\, K \le \operatorname{poly}(S, A, H, \varepsilon^{-1})\ \text{or}\ \operatorname{poly}(d, H, \varepsilon^{-1})\ \text{(model-free)}.
$$

Does there exist a model-free, computationally oracle-efficient ILfO algorithm achieving polynomial sample complexity in tabular or linear MDPs without requiring a realizable forward dynamics model class or inverse-dynamics uniqueness, and what is the exact minimax horizon exponent in (N_e, K) under normalized returns?

## What the evidence establishes

- **Kidambi et al. · 22 Feb 2021** · [Sections 3–5 and Section 7, p. 11, p. 11](<https://arxiv.org/pdf/2102.10769v1#page=11>) — Proves an exponential separation between passive ILfO and interactive ILfO and introduces model-based MobILE, leaving model-free oracle-efficient algorithms and tight horizon rates open.
- **Rajaraman et al. · Dec 2021** · [Theorem 2, p. 6, and Theorem 5, p. 8, p. 6](<https://proceedings.neurips.cc/paper/2021/file/09dbc1177211571ef3e1ca961cc39363-Paper.pdf#page=6>) — Establishes sharp horizon separations for action-labeled behavior cloning and interactive imitation learning, providing the benchmark that state-only ILfO has yet to match.

Action-labeled demonstrations, known reward functions, and deterministic or non-aliasing inverse-dynamics assumptions are excluded. Model-based algorithms requiring global optimistic planning over a transition model class do not resolve the question.

## Source

Rahul Kidambi, Jonathan Chang, Wen Sun · [MobILE: Model-Based Imitation Learning From Observation Alone](<https://arxiv.org/pdf/2102.10769v1#page=11>) · arXiv 2102.10769v1 · Section 7, Conclusions and Future Work, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-644) · [All questions](../../../README.md)
