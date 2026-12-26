# When another epoch makes PPO learn the wrong action

Two epochs of unregularized PPO-Clip can drive a tabular policy almost surely to the strictly worse action, even though it samples both actions infinitely often. In a two-stage problem, one action pays $1/2$ occasionally and loses $1/20$ otherwise. Its mean exceeds the other action's zero return. Near extinction, a large win clips its own gradient on the second pass through the batch. The small losses stay active. The resulting average jump in the better action's log odds is negative. The failure disappears in this example with one pass or with the clip removed. The critic learns from TD updates throughout.

| Regime | What the analysis establishes |
| --- | --- |
| Constant steps, one binary decision with learned TD | The limiting rare-action jumps determine corner attraction, including the zero-drift case. The exact worst-case step threshold over a joint return range guarantees a zero **liminf** value gap. With two epochs that threshold is $2\eta_a mD/(BH)\le\log(1+\epsilon_+)$, where $D$ is the range length and $m$ the minibatch count. For any positive step and at least two epochs, some instances can still have recurrent swings and fail last-iterate convergence. |
| Vanishing steps, finite layered tabular MDPs | A weighted iterated-logarithm test for cumulative critic exposure gives almost-sure policy and critic convergence. For the stated power laws and both traces below one, the universal policy threshold is $b\le a$ when actor and critic steps have respective exponents $a,b$. With a full-return actor trace, the actor converges even if the critic does not. |
| Finite time, sufficiently small effective steps | Mean squared policy gradient and on-policy squared critic error are $O(1/N+1/\sqrt{NB})$ over $N$ fresh batches of $B$ trajectories, at a fixed positive critic-to-actor step ratio. The steps keep the ratios inside the clip. The bound accommodates frozen or refreshed detached advantages and avoids a minimum visitation assumption. |

The rate counts fresh trajectories separately from gradient updates. In a two-stage TD example, taking $K$ passes at the same small per-update actor step reduces the leading expected rollout count by a factor of $K$. Matching total actor and critic steps per batch gives the same small-step limiting dynamics. A small softmax gradient alone can also occur near a suboptimal corner.

The constant-step classification is for the specified binary family. The schedule and finite-time results use finite, separately parameterized tabular layers. A general constant-step stability boundary for shared critics, Adam or advantage standardization remains open. Human review is pending.

[Full argument](manuscript.md) · [Verification scope](review/scope.md) · [Literature review](review/literature.md) · [Exercise](exercise.md)
