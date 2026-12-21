# Can full-data evaluation match the independent-data rate under adaptive logging?

FRL-249 · Revision 1 · Open question · Posed 2 Dec 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-249.html)

Learning theory › Adaptive offline evaluation · Tabular logged trajectories · Pointwise absolute error

In a dataset collected as the logging policy changes, different transitions can have very different sample counts. Does the ordinary plug-in evaluator keep the optimal leading horizon dependence when it uses every observation?

## Formulation

Consider an H-step tabular MDP with S states, A actions, unknown stage-dependent transitions, deterministic rewards in [−1,1], and a common initial-state law. The dataset has n full episodes. A possibly randomized rule chooses each Markov logging policy using earlier episodes. Fix a Markov target policy π before data collection. For a fixed positive d̄, assume all stage–state–action counts reach nd̄ with probability at least one minus δ/2. Form the empirical MDP using every observation in each row and the empirical initial law. Evaluate π in that model to obtain the full-data estimate v̂π. Empty rows contribute zero.

$$
|\widehat v^\pi-v^\pi|\le\widetilde O\!\left(\frac{H}{\sqrt{n\bar d}}+\frac{H^3S}{n\bar d}\right)\quad\text{with probability }1-\delta
$$

Does this estimator attain the displayed high-probability bound for every fixed target and every adaptive logging rule satisfying the realized count condition? The formula specifies the authors’ proposed horizon improvement and keeps the existing lower-order term as a convention.

## What the evidence establishes

- **Madhow et al. · 1 May 2024** · [Corollary 3.4, p. 7](<https://arxiv.org/pdf/2306.14063v2#page=7>) — The leading worst-case error bound for the full-data estimate is of order √(H³/(nd̄)) up to logarithms. Theorem 3.3 can be tighter on a particular instance.
- **Madhow et al. · Jun 2025** · [Theorem 3, p. 6](<https://raw.githubusercontent.com/mlresearch/v283/main/assets/madhow25a/madhow25a.pdf#page=6>) — The authors state a leading bound of order H/√(nd̄) for the estimator that keeps the same number of observations in every empirical row.
- **Yin et al. · Apr 2021** · [Lemma 3.4, p. 5](<https://proceedings.mlr.press/v130/yin21a/yin21a.pdf#page=5>) — For independent trajectories from one fixed logging policy, the empirical-model estimate has the same linear-in-H leading error for any fixed target. Its coverage parameter comes from the logging policy’s population occupancy.

The pointwise guarantee fixes the target before data collection and uses the unmodified empirical MDP.

## Source

Sunil Madhow, Dan Qiao, Ming Yin, Yu-Xiang Wang · [Offline Policy Evaluation for Reinforcement Learning with Adaptively Collected Data](<https://arxiv.org/pdf/2306.14063v2#page=9>) · arXiv 2306.14063v2 · Section 5, paragraph on the horizon gap, and Section 2.2, p. 5, p. 9.

[Original formulation · NeurIPS 2022 Offline RL Workshop, p. 6](<https://drive.usercontent.google.com/download?id=1I4YI7GFxOwkPrZcJioBqugVCk-JTu_qo&export=download#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-249) · [All questions](../../../README.md)
