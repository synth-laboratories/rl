# Must longer horizons cost more episodes?

FRL-003 · Published solution · NeurIPS 2020

**With total reward capped at one, the episode bound can be independent of the horizon H. Each episode still takes H steps.**

Wang, Du, Yang and Kakade bounded the number of episodes by a polynomial in log H. This rules out a lower bound growing as any fixed positive power of H when the other parameters are fixed. Li, Wang and Yang later removed the dependence on H entirely. Zhang, Ji and Du obtained a horizon-independent bound with polynomial dependence on the numbers of states and actions.

## What the original question asked

[Nan Jiang and Alekh Agarwal](<https://proceedings.mlr.press/v75/jiang18a/jiang18a.pdf#page=2>) asked whether an episode lower bound had to grow as a positive power of the horizon. Take a time-homogeneous Markov decision process with unknown transitions and rewards, a fixed initial distribution and fixed numbers of states and actions. Rewards are nonnegative. Every policy has total reward at most one almost surely per H-step episode. Compare with the best time-dependent policy at fixed accuracy ε and failure probability δ.

## How the question was answered

**Ruosong Wang, Simon S. Du, Lin F. Yang, Sham M. Kakade** published [Is Long Horizon RL More Difficult Than Short Horizon RL?](<https://proceedings.neurips.cc/paper/2020/file/6734fa703f6633ab896eecbdfad8953a-Paper.pdf#page=2>) at NeurIPS 2020. Their [first public version](<https://arxiv.org/pdf/2005.00527v1#page=2>) appeared on 1 May 2020.

The authors construct a finite family of policies that approximates the best policy closely enough for the required accuracy. The logarithm of the family size grows only logarithmically with the horizon. Their Online Trajectory Synthesis algorithm uses data from real episodes to evaluate that family. [Theorem 4.1](<https://proceedings.neurips.cc/paper/2020/file/6734fa703f6633ab896eecbdfad8953a-Paper.pdf#page=5>) gives the guarantee. Theorem 1.1 summarizes it.

For fixed state and action counts, accuracy and confidence, the resulting upper bound grows at most as a polynomial in the logarithm of the horizon. Any fixed positive power of the horizon eventually exceeds such a polynomial. That is enough to rule out the proposed lower bound.

## What improved later

- **Li, Wang and Yang** · [Corollary 5.11, p. 44](<https://arxiv.org/pdf/2111.00633v1#page=44>) · Their bound removes horizon dependence, with potentially exponential dependence on the number of states.
- **Zhang, Ji and Du** · [Theorem 1 and PAC conversion, p. 2](<https://proceedings.mlr.press/v178/zhang22a/zhang22a.pdf#page=2>) · Their episode bound is independent of the horizon and polynomial in the state and action counts.

## Scope

The bound counts whole episodes. Multiplying by the number of steps per episode reintroduces the horizon. The guarantee does not predict the training time of a specific neural policy.

[Question](../../../questions/FRL-003/v1/) · [Source record](provenance.json) · [Review method](../../../VERIFICATION.md) · [FrontierRL](https://frontierrl.vercel.app/results#frl-003)
