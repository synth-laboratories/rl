# How does the number of noisy sensor outcomes affect regret?

FRL-231 · Revision 1 · Open question · Posed 24 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-231.html)

Partial observability › Active partial sensing · Episodic online POMDP · Minimax regret

An agent chooses which pieces of the hidden state to see directly. A noisy sensor reports on the rest. How does the number of possible sensor readings affect regret?

## Formulation

In an H-step POMDP with unknown transitions, initial law and emissions, each hidden state has d coordinates in a finite alphabet. At each step the learner chooses exactly m coordinates, with m between 1 and d−1 inclusive, before seeing current feedback. It sees those coordinates and a symbol from an alphabet of size O, drawn from a stage- and query-dependent emission matrix on the unqueried coordinates. Each matrix has smallest column singular value at least a positive α. The learner then selects one queried coordinate and a control action. It observes the resulting reward in [0,1], a fixed stage-dependent function of that coordinate’s value and the action. The control action governs the state transition.

$$
\beta_*=\inf\{\beta\ge0:\mathfrak R_\delta(K,O)=\widetilde O(O^\beta\sqrt K)\text{ uniformly in }K,O\}
$$

What is the sharp exponent β*? Here ℜδ is the minimax high-probability bound on cumulative regret over K episodes at failure probability δ. Regret sums the expected episode-value gaps against the best history-dependent policy. Fix the other parameters, including the emission conditioning floor and δ, and vary K and feasible O. Both learner and comparator use exactly m queries per step in this specialization of the authors’ observation-side question.

## What the evidence establishes

- **Shi et al. · Jul 2026** · [Theorem 2 and Equation (9), p. 7](<https://mingshihomepage.com/papers/First-POMDP-POSI_TIT2026.pdf#page=7>) — At fixed remaining parameters, the regret bound is of order O√[K(O + 1)] up to logarithms. Theorem 3 on p. 9 gives a lower bound in terms of latent coordinate count.
- **Chen et al. · Jul 2023** · [Theorems 4 and 5, and Theorem 6 on p. 6, p. 5](<https://proceedings.mlr.press/v202/chen23ae/chen23ae.pdf#page=5>) — For ordinary revealing POMDPs, the PAC lower bound contains a square-root alphabet term capped by an exponential-in-horizon term. Those models use ordinary observations and a different revealing condition.
- **Guo et al. · May 2024** · [Theorems 5 and 6, p. 6](<https://proceedings.iclr.cc/paper_files/paper/2024/file/4958a8ad01f524de2ec5274678ffa5a4-Paper-Conference.pdf#page=6>) — Multiple independent readings of each visited hidden state improve sample guarantees under a multi-observation rank condition. Those extra readings arrive in hindsight.

Revealing extra state coordinates only after the episode changes what the agent can use in its next control decision.

## Source

Ming Shi, Yingbin Liang, Ness B. Shroff · [Reinforcement Learning With Partial Online State Information in POMDPs: Regret Bounds and Limits](<https://mingshihomepage.com/papers/First-POMDP-POSI_TIT2026.pdf#page=14>) · IEEE Transactions on Information Theory 72(7), author copy · Section VII, first open question and Subclass 1 on p. 5, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-231) · [All questions](../../../README.md)
