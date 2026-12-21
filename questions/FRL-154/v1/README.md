# Can a safe learner match the square-root dependence on the state count?

FRL-154 · Revision 1 · Open question · Posed Aug 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-154.html)

Exploration › Safe online learning · Episodic constrained MDP · Safe cumulative regret

A learner can keep every deployed policy within an expected cost budget by exploring conservatively. Can it still learn with the same dependence on the number of states as an unconstrained learner?

## Formulation

In a tabular MDP with S states, A actions and H steps per episode, the start law is known. Transitions and mean rewards and costs are unknown, vary by stage and stay fixed across episodes. Means lie in [0,1]. Observe each transition and both outcomes. The observation noises are independent and centered, with moment-generating functions bounded by exp(u²/4). A supplied baseline Markov policy has known expected total cost C_b below a known budget C in (0,H). Fix c in (0,1) and assume C−C_b≥cH. In each of K online episodes the learner chooses a randomized Markov policy before play. The comparator maximizes expected total reward subject to expected episode cost at most C.

$$
R_K\le\widetilde O_c(H^{3/2}\sqrt{SAK}+P(S,A,H)),\qquad \max_{k\le K} V_g^{\pi_k}\le C
$$

For each fixed c, can one learning rule achieve both bounds on the same event of probability at least 1−δ for all admissible MDPs, K≥1 and δ in (0,1)? The cost V_g is the true expected episode cost from the known start law. R_K sums expected reward gaps, including baseline episodes. As a convention for comparing leading terms, P is a fixed polynomial and the omitted factors are logarithmic in the problem size, K and 1/δ.

## What the evidence establishes

- **Yu et al. · Aug 2025** · [Theorems 2–3 and Remark 4, p. 11](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_41.pdf#page=11>) — DOPE+ achieves zero violation with high probability. With baseline slack proportional to H, its leading regret has the target horizon and episode dependence and is linear in the state count.
- **Bura et al. · Nov 2022** · [Theorem 3, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2022/file/076a93fd42aa85f5ccee921a01d77dd5-Paper-Conference.pdf#page=6>) — DOPE gives zero violation and square-root growth in episodes with a larger leading power of the horizon.
- **Domingues et al. · Mar 2021** · [Theorem 9, p. 12](<https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf#page=12>) — In the unconstrained problem with stage-dependent transitions, the minimax lower bound has the displayed leading scaling in its stated parameter regime. Constant costs embed that lower bound in the constrained problem.
- **Zuo & Stradi · 8 Oct 2026** · [Theorem 2 and Remark 2, p. 8](<https://arxiv.org/pdf/2610.12153v1#page=8>) — MA-OPS maintains episode-wise feasibility and improves the dependence on the safety margin for adversarial rewards. Its leading regret still scales linearly in its state count.

Bounding realized cost on every sampled trajectory would change the safety criterion from the policy’s expected episode cost.

## Source

Kihyun Yu, Duksang Lee, William Overman, Dabeen Lee · [Improved Regret Bound for Safe Reinforcement Learning via Tighter Cost Pessimism and Reward Optimism](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_41.pdf#page=13>) · Reinforcement Learning Journal 6, 2025 · Section 7, Conclusion, and Section 18 on p. 53, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-154) · [All questions](../../../README.md)
