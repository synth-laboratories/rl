# What an expert's path can teach us

Two buttons produce a green light with probabilities $3/4$ and $1/4$. An expert presses the first button two times out of three. A learner sees the light, never the expert's choice. Reproducing the green frequency $7/12$ is enough if the reward depends on the light. If a hidden reward pays for pressing a particular button and the two buttons act identically, the observation cannot even tell the learner which button to prefer.

This difference matters in [MobILE](https://arxiv.org/pdf/2102.10769v1#page=3), which studies costs on states. The proposed tabular method for that problem uses the expert's state paths and the learner's own experiments.

## A test of an action mixture

At each state, consider a region of possible action probabilities. Try a mixture near its center. If some next state occurs much too often or too rarely compared with the demonstrations, the learner runs a fresh test that records just that outcome by action. It uses the test to cut down the region. A geometric check keeps every candidate action sufficiently represented for the test.

The policy stays fixed during an episode. Information collected at different points on the same path is useful even if the learner cannot restart at an intermediate state. The analysis pays separately for visits under the two policies. It caps each path's charge before taking its expectation. This helps when one long, rare episode supplies most of the visits.

## How long episodes change the sample count

For fixed state and action counts and accuracy, the proposed powers of the horizon are as follows, ignoring logarithmic factors.

| Assumptions | Expert episodes | Learner episodes |
| --- | --- | --- |
| Stationary dynamics and expert, bounded state return | Constant | Constant |
| Stage-dependent dynamics and expert, total state reward in $[0,1]$ on each path | Linear | Linear |
| Stage-dependent dynamics and expert, each state reward in $[0,1/H]$, with replay | Constant | Linear |

In the second row a single event can determine the entire reward. A hidden preference at any of many possible times can then matter. In the last row the goal is to match the state frequencies at every time. The learner can compare them all by weighting subsets of states, using a formula that avoids listing the subsets. It reuses its own past transitions to fit values. The first two rows use the policy cuts and need no such buffer.

The results leave open the best dependence on the state and action counts. The [formal scope](review/scope.md) gives the precise parts checked in Lean. Human review and priority are pending.
