# Must longer horizons cost more episodes?

FRL-003 · Revision 1 · Answered · [FrontierRL](https://frontierrl.vercel.app/questions/frl-003.html)

Planning › Sample complexity · Tabular MDP · Episodes

Jiang and Agarwal asked whether a longer planning horizon inevitably raises the number of episodes required for a near-optimal policy.

## Formulation

Take a time-homogeneous Markov decision process with unknown transitions and rewards, a fixed initial distribution and fixed numbers of states and actions. Rewards are nonnegative. Every policy has total reward at most one almost surely per H-step episode. Compare with the best time-dependent policy at fixed accuracy ε and failure probability δ.

$$
\sum_{h=1}^{H} r_h\leq 1,\qquad r_h\geq 0
$$

The proposed lower bound would force the episode count to grow as a positive power of H. With the remaining parameters fixed, a uniform bound independent of H rules this out.

## What the evidence establishes

- **Wang et al. · 9 Jul 2020** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2005.00527v2#page=2>) — Wang, Du, Yang and Kakade reduced the horizon dependence to logarithmic factors, ruling out every fixed positive power.
- **Li et al. · 1 Nov 2021** · [Corollary 5.11, p. 44](<https://arxiv.org/pdf/2111.00633v1#page=44>) — Li, Wang and Yang removed the remaining horizon dependence. Their bound can grow exponentially with the number of states.
- **Zhang et al. · 28 Jun 2022** · [Theorem 1 and PAC conversion, p. 2](<https://proceedings.mlr.press/v178/zhang22a/zhang22a.pdf#page=2>) — Zhang, Ji and Du obtained a horizon-independent episode guarantee with polynomial dependence on state and action counts.

An episode still costs H interactions. The statement leaves room for long horizons to have serious computational and practical consequences.

## Source

Nan Jiang, Alekh Agarwal · [Open Problem: The Dependence of Sample Complexity Lower Bounds on Planning Horizon](<https://proceedings.mlr.press/v75/jiang18a/jiang18a.pdf#page=2>) · COLT · PMLR 75 · §2 · problem statement, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-003) · [All questions](../../../README.md)
