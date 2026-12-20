# Does QV-learning converge as the policy turns greedy?

FRL-022 · Revision 1 · Open question · Posed Aug 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-022.html)

Optimization › Temporal-difference control · Tabular QV-learning · Almost sure convergence

An agent learns a value for each state and each action from the same observation. When the policy also changes, do the two estimates reach optimality?

## Formulation

In a finite discounted MDP with bounded rewards, form the target below before changing either table. Move the visited Q entry and the current V entry toward it with the same learning rate. Leave the rest fixed. Under greedy-in-the-limit exploration every pair is visited infinitely often and the probability of a nongreedy action tends to zero.

$$
Y_t=R_{t+1}+\gamma V_t(S_{t+1})
$$

Which conditions on exploration and step sizes ensure almost sure convergence to optimal control? In particular, do divergent sums and summable squared steps at each updated entry suffice with greedy-in-the-limit exploration? Specify when the step size is chosen, and distinguish convergence of the greedy policy from convergence of both tables.

## What the evidence establishes

- **Daley et al. · Aug 2025** · [Theorem 3.1, p. 7](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_309.pdf#page=7>) — For a fixed behavior policy, the joint expected update operator contracts toward that policy’s action and state values.
- **Wiering · Oct 2005** · [§2 · QV learning, p. 1](<https://www.ai.rug.nl/~mwiering/GROUP/ARTICLES/QV_learning_ewrl.pdf#page=1>) — Wiering discussed greedy-in-the-limit exploration and step-size conditions in 2005. The workshop paper omits the convergence proof.
- **Xue et al. · 18 Sept 2025** · [Theorem 1, condition 4 · Appendix A.1, p. 5](<https://repository.tudelft.nl/file/File_5159ae89-2511-43b0-b92e-86ebb12cb55c#page=5>) — Xue and coauthors assume that V and Q for the action chosen by the exploration policy have equal limits. Appendix A.1 uses this condition in its analysis of a finite ergodic MDP.

The 2025 paper explicitly asks about control. The later theorem assumes agreement in the limit. Its fourth condition uses the action selected by the exploration policy, which can differ from the greedy maximizer.

## Source

Brett Daley, Prabhat Nagarajan, Martha White, Marlos C. Machado · [An Analysis of Action-Value Temporal-Difference Methods That Learn State Values](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_309.pdf#page=7>) · Reinforcement Learning Journal 6 · §3.1 after Theorem 3.1, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-022) · [All questions](../../../README.md)
