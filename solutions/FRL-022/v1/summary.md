# When more exploration teaches the worse choice

**No.** Visiting every action infinitely often, becoming greedy in the limit and meeting the usual step-size conditions do not guarantee optimal QV control. Both tables can converge while the resulting policy still chooses a worse action.

## Two doors

You start in a room with a left and a right door. Behind the left door, one button pays 1 and the other pays 0. Behind the right door, both buttons pay ¾. Pressing any button puts you back in the first room. There is no reward for opening a door.

An agent that knows the rules should choose left, then press the good button. Will a learner discover that?

The learner keeps two estimates. Q gives a score to each action. V gives a score to each room. On a visit it updates the chosen action and the current room toward the same target, the reward plus the discounted value of the next room. If it has taken this action here $k$ times including today, it moves **both** estimates a fraction $1/k$ of the way to the target.

## Change just one number

On visit $n$ to a room, choose a random action with probability $n^{-p}$. Otherwise take the action with the higher Q score. With discount $1/10$, the true advantage of the left door is $1/40$.

| Exploration exponent | Limiting Q advantage of left | Greedy choice |
|---|---|---|
| $1/2$ | $-1/120$ | Eventually right |
| $2/3$ | $0$ | No eventual choice implied |
| $4/5$ | $+1/120$ | Eventually left |

All three schedules teach the learner which button pays 1. It presses the bad button a vanishing fraction of the time. A rare press uses a larger **update fraction** than a typical good press. Under the first schedule, the good button earns only two thirds of the weight in the room’s immediate reward average. This makes the room with a guaranteed ¾ look better.

The [paper](manuscript.md) also proves a guarantee for finite games with discount below one half. Suppose the agent visits every state infinitely often, as it will in a communicating game under these rules. If it explores with probability $1/n$ on each room’s local clock and uses the same $1/k$ step on both estimates, both tables converge to their optimal values. [Lean](lean/Solution.lean) checks the three-state result. The [scope review](review/scope.md) separates those checks from the written extensions. These are predictions about limits. They do not tell us when the learner will settle. Human technical review is pending.
