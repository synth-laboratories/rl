# Does a change in scoring change the cost of learning?

Consider a four-turn game with turns numbered 0 to 3. You start equally often in a waiting state or in a good state. Once you reach the good state you stay there. A reward is paid only if you are already there at the start of a turn. Let $b_t$ be the reward on turn $t$.

1. Can the final action affect the total reward?
2. If all four rewards are one, what are the common value cap $B$ and the sum $W=\sum_t t b_t$ in the lower bound? What if only the last reward is one?
3. Does paying only at turn zero give the same learning problem as paying only at the last turn?
4. If the horizon doubles with dimension, confidence and absolute accuracy fixed, by what factors do the leading episode counts change in these two schedules from question 2? Ignore logs and the sufficient sample threshold.
5. Can we condition on the fitted continuation as if it had been chosen before the games were recorded?
6. Does the proof require the recorded player to try every possible move?
7. Does the Lean check establish the chance that learning succeeds?

## Answer key

1. No. The last payment is decided before the final transition.
2. The first schedule gives $B=4$ and $W=0+1+2+3=6$. The last-turn schedule gives $B=1$ and $W=3$.
3. No. No action can affect a payment at turn zero. The two schedules have the same cap, but $W$ falls from three to zero.
4. The factors are eight and two. Squaring the leading error bound gives an episode requirement proportional to $B^2 H$. The cap doubles in the first schedule and stays fixed in the second.
5. No. The same episodes determine the future estimates. The proof tests a fixed finite family simultaneously and only then chooses a nearby member.
6. No. It requires enough variation in every feature direction. For example, two moves with identical features have identical rewards and transition laws. Logging just one of them loses no information about the other.
7. No. Lean checks the deterministic implications of the tests. The manuscript proves the probability bounds and the two-state lower bound.
