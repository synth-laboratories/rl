# Scope review · FRL-031 v1

**No.** One policy cannot guarantee a universal bias bound of $C/N$ simultaneously at all times and states in [revision 1](../../../../questions/FRL-031/v1/).

## The time quantifier matters

[Theorem 5](https://arxiv.org/pdf/2102.12948v1#page=10) fixes a state at a particular time. The [future-work discussion](https://arxiv.org/pdf/2102.12948v1#page=13) asks about all states simultaneously and draws a consequence for performance across time. The listed question makes the all-time reading explicit. Asking for all states at one specified layer would be weaker.

## Checking the observation model

The learner receives complete trajectories. Hiding extra information in the proof would make the lower bound suspect. [Lines 435–521](../lean/Solution.lean#L435-L521) define the finite states, action-dependent first transition, deterministic countdown, trajectories, demonstrations, learned probabilities, occupancy and signed error. A trajectory has $M+2$ state-action pairs. The Lean clock starts at zero, so the test at index $j+1$ is time $j+2$ in the paper. A state named `.inr 0` is the absorbing goal.

- [Lines 530–607](../lean/Solution.lean#L530-L607) prove the countdown for every action and coin stream and compute the exact conditional contrasts. The single fair bit per demonstration suffices because every later transition ignores the coin.
- [Lines 609–670](../lean/Solution.lean#L609-L670) average the learned probabilities and reconstruct the entire sample by filling missing bits arbitrarily. Independence is encoded by the uniform average over all ordered tuples of starts and all coin strings.
- [Lines 103–230](../lean/Solution.lean#L103-L230) construct the tree and prove that changing a bit leaves membership of its own node unchanged. [Lines 237–412](../lean/Solution.lean#L237-L412) establish the missing probability, paired inequality, tree bound and matching rule for the goal coordinates. [Lines 672–692](../lean/Solution.lean#L672-L692) transfer the lower bound to full trajectories and refute every universal constant. The expert and time are outside the training expectation.

A randomized learner gives a number in $[0,1]$ for every feasible training record and fresh start after integrating its internal and action randomness. Assigning an arbitrary probability to impossible inputs extends this to a total function. This explains why the formal learner includes all needed policies. Lean checks the result for every such function. The reader supplies the interpretation of general randomization through its marginal on this finite observation space.

The known-action subset is empty, as permitted. The construction uses $B+M+1$ states and horizon $M+2$. It does not establish a fixed-state lower bound, a regret lower bound or an upper bound over all state-time coordinates. The announced-deadline calculation in the paper is supplementary and outside the Lean target. GPT-6.2 Sol separately checked the source correspondence. Human review is pending.
