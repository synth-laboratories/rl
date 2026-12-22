# Does a greedy update based on hindsight always help?

**No.** Imagine two rooms. A robot can move to either one in a single step. In old runs with a left command, moving left gives a better chance of being on the left when a fresh random clock stops. After the move, the clock stops with probability $1/25$ before each further step. The same holds in old runs with a right command. Yet a robot comparing the two moves through hindsight can choose to move right when asked to go left.

Under the [specified update](../../../questions/FRL-499/v1), that reversal makes the robot worse on its original goals. Even an exact score can cause the error.

## What changes between the two moves?

The old controller acts differently under the two commands. When the robot is on the left, it moves right three times in four under a left command and only half the time under a right command. It also comes back much more often under a left command.

If you see the robot move right, you have learned something about its command. In the replay data, the chance the command was left rises from about 53% among moves to the left to 77% among moves to the right, starting in that same room. The critic gives the move to the right credit for the tendency of a particular controller to come back.

The new controller switches rooms on every step when asked to go left. When asked to go right, it stays wherever it started. From a uniform start each command now succeeds half the time.

## A controlled comparison

Judge the robot at a random time. Starting at time zero, stop with probability $1/25$ at each step and continue otherwise. Give equal weight to both commands.

| Rule | Chance of being in the requested room |
| --- | --- |
| Original collector | $41/64$, about 64% |
| Greedy with weights that depend on the move | $1/2$, or 50% |
| Greedy with the same weights on both moves | $49/50$, or 98% |

The question uses a Gaussian reward that gives some credit even for a miss. Multiplying the change in match probability by the reward gap between the two rooms gives the change in return. The sign holds for every positive bandwidth.

[Lean checks](review/scope.md) the comparisons above. The [prior work](review/literature.md) includes related route-selection failures reported by Ji, Tan and Eysenbach and by a Kerl reviewer. The [written analysis](manuscript.md) predicts which mixes of commands and which discounts cause the reversal, then bounds the worst possible drop in this two-room system. These results concern a single exact update. They leave the behavior of an entire neural training run open.
