# A goal the agent forgets

**No.** A move that goes wrong one time in a thousand can eventually make a hindsight learner give up the only reliable way to reach a particular goal. Its average score still approaches the best possible score.

## A room with two switches

The agent starts in one of two ways. In the first, it has two moves to reach a green room. It can go straight there and stay, or visit a blue room first. In the blue room one switch always takes it to green. The other ordinarily keeps it in blue, but sometimes slips and takes it to green too. The chance of a slip is $e$.

In the second start the agent is already in blue. Its goal is to **stay blue** for one move. It learns to use the second switch.

Hindsight training asks which actions led to the outcomes that actually occurred. If the agent wanted to stay blue but slipped into green, it records another example of reaching green using the second switch. The fit uses the achieved label regardless of the goal originally requested.

The agent learns to take the direct route more often. This supplies fewer and fewer examples of using the reliable switch to get from blue to green. The slips keep coming. When asked to go from blue to green, the agent’s probability of choosing the reliable switch **tends to zero**. It then succeeds with probability $e$. At zero noise, the agent learns the reliable switch in one update and keeps it.

## Predicting the change

Let $r$ be the odds of the second start relative to the first. For small positive $e$, the first post-update drop to at most half probability on the reliable switch occurs after approximately

$$
\frac{\log(3/2)}{re}
$$

population updates. Doubling either the slip rate or the relative frequency of the second start roughly halves this time. The same leading term works for any fixed probability threshold strictly between zero and one. Each update fits exact action frequencies from the current policy, using every segment. The prediction counts these updates, with no estimate of how many sampled episodes would approximate one.

## Designing a third start

Occasionally start in blue and explicitly ask the agent to reach green. For $r=1$ and a 1% slip rate, the [design rule](manuscript.md) gives the following exact long-run forecasts. The other two starts share the rest equally.

| Share of all starts assigned to the new command | Limiting probability of the reliable switch |
|---|---|
| None | 0% |
| $1/199$ | 0% |
| $1/100$ | 50% |
| $5/104$ | 90% |

The first positive share is still too small to prevent collapse. A share just under 5% suffices to reach 90%. These are results for this three-state population model. [Lean](lean/Solution.lean) checks the counterexample, the timing law and the intervention. The [scope review](review/scope.md) explains the limits of the result. Human technical review is pending.
