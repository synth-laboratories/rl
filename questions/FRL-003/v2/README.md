# Must longer horizons cost more episodes?

FRL-003 · Revision 2 · Answered · Posed Jul 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-003.html)

Planning › Sample complexity · Tabular MDP · Episodes

Jiang and Agarwal asked whether a longer planning horizon inevitably raises the number of episodes required for a near-optimal policy.

## Formulation

Take a time-homogeneous Markov decision process with unknown transitions and rewards, a fixed initial distribution and fixed numbers of states and actions. Rewards are nonnegative. Every policy has total reward at most one almost surely per H-step episode. Compare with the best time-dependent policy at fixed accuracy ε and failure probability δ.

$$
\sum_{h=1}^{H} r_h\leq 1,\qquad r_h\geq 0
$$

The 2018 conjecture asked for an episode lower bound growing as a fixed positive power of H. For fixed state and action counts, ε and δ, a bound polynomial in log H already rules out every such power.

## What the evidence establishes

- **Wang et al. · 9 Jul 2020** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2005.00527v2#page=2>) — Wang, Du, Yang and Kakade reduced the horizon dependence to logarithmic factors, ruling out every fixed positive power.
- **Li et al. · 1 Nov 2021** · [Corollary 5.11, p. 44](<https://arxiv.org/pdf/2111.00633v1#page=44>) — Li, Wang and Yang removed the remaining horizon dependence. Their bound can grow exponentially with the number of states.
- **Zhang et al. · Jun 2022** · [Theorem 1 and PAC conversion, p. 2](<https://proceedings.mlr.press/v178/zhang22a/zhang22a.pdf#page=2>) — Zhang, Ji and Du obtained a horizon-independent episode guarantee polynomial in the state and action counts for known deterministic rewards.
- **Li & Yang · Jul 2023** · [Theorem 6.1 and Remark 6.2, p. 7](<https://proceedings.mlr.press/v202/li23ak/li23ak.pdf#page=7>) — Li and Yang obtained Õ(S²A/ε² + S⁹A³/ε) episodes for stochastic rewards with a fixed start state. Assumption 3.3 bounds the expected sum of absolute rewards from each reachable state.

This result counts complete episodes. An episode still takes H interactions. Neither the bound nor its proof specifies the training curve of a particular learning algorithm.

## Source

Nan Jiang, Alekh Agarwal · [Open Problem: The Dependence of Sample Complexity Lower Bounds on Planning Horizon](<https://proceedings.mlr.press/v75/jiang18a/jiang18a.pdf#page=2>) · COLT · PMLR 75 · §2 · problem statement, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-003) · [All questions](../../../README.md)
