# Does the ordinary cross-entropy update reach optimal action values?

FRL-194 · Revision 1 · Conjecture · Posed 15 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-194.html)

Optimization › Actor dynamics · Exact tabular control · Action-value limit

An actor can train on the best action under its current value estimates as if that action were a classification label. Its values can fall after one update. Do they still reach the optimum over time?

## Formulation

Use a finite MDP with bounded rewards, discount factor γ in (0,1), at least three actions, and a unique Bellman-optimal action at every state. Start at arbitrary finite tabular logits θ₀. At each iteration t, let πₜ be the statewise softmax of θₜ, evaluate its exact action values Q^{πₜ}, and let gₜ(s) maximize Q^{πₜ}(s,·) using a fixed action ordering to break ties. The scalar ηₜ is a finite positive step size. The nonnegative state weights dₜ form a probability distribution and satisfy Σₜ ηₜdₜ(s)=∞ at every state. Q* is the optimal action-value function.

$$
\theta_{t+1}(s,a)=\theta_t(s,a)+\eta_t d_t(s)\bigl(\mathbf1\{a=g_t(s)\}-\pi_t(a\mid s)\bigr),\qquad Q^{\pi_t}\longrightarrow Q^*
$$

Do the action values converge to Q* for every such MDP, finite initialization, and sequence of state weights and step sizes? The authors conjecture global convergence for the ordinary update. This formulation takes the uniqueness and coverage assumptions from their adjacent theorem for the modified update and fixes an ordering for any ties during training.

## What the evidence establishes

- **Laroche & Tachet des Combes · Mar 2022** · [Appendix A.2, Proposition 1, p. 13](<https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=13>) — In a three-action example one ordinary cross-entropy step reduces the value, even with exact evaluation.
- **Laroche & Tachet des Combes · Mar 2022** · [Theorem 3, with Equations (12)–(13) on p. 3, p. 4](<https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=4>) — The modified step subtracts the same amount from each nongreedy logit. The paper proves global convergence of its action values when the optimal policy is unique and cumulative state weights diverge.
- **Laroche & Tachet des Combes · Mar 2022** · [Appendix A.4, proof of Theorem 6(iii), p. 22](<https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=22>) — With two actions the two updates agree. The modified-update theorem consequently settles that case.
- **Laroche & Tachet des Combes · Dec 2021** · [Theorem 2, p. 3](<https://proceedings.neurips.cc/paper/2021/file/ccb421d5f36c5a412816d494b15ca9f6-Paper.pdf#page=3>) — Infinite cumulative weight at each state guarantees convergence for the paper’s action-value-weighted softmax and projected direct updates.
- **Neumann et al. · 28 Feb 2023** · [Section 4.2, Theorem B.1, and scope discussion on p. 7, p. 6](<https://arxiv.org/pdf/1810.09103v4#page=6>) — With separate timescales for the critic, proposal policy and actor, the conditional cross-entropy actor tracks an optimizer based on upper action-value quantiles. The full actor–critic algorithm remains outside that theorem.

The exact greedy label is recomputed at every step. The ordinary update reduces each nongreedy logit in proportion to its current probability and can change the relative odds of two nongreedy actions.

## Source

Romain Laroche, Rémi Tachet des Combes · [Beyond the Policy Gradient Theorem for Efficient Policy Updates in Actor-Critic Algorithms](<https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=3>) · AISTATS · PMLR 151 · Section 3.1, ordinary cross-entropy conjecture following Equation (11), p. 3.

[Original formulation · February 2022 preprint, p. 3](<https://arxiv.org/pdf/2202.07496v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-194) · [All questions](../../../README.md)
