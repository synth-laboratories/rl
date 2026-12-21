# Can behavior cloning learn efficiently when every mistake is cheap?

**No.** With just two policies to choose from, maximum likelihood can still pick the worse one after $H^2$ demonstrations of length $H$. The loss in expected return and the probability of picking it both stay bounded away from zero.

## The move you want to copy is rare

Imagine a game with a switch. Hitting it turns the light on for the rest of the episode. You earn a point for each step with the light on, including the step when you turn it on. Missing and waiting leave everything unchanged.

The expert rarely tries the switch. The second policy tries just as often but is slightly less likely to hit. Both policies keep acting even after the light comes on. The learner observes every move, including those that no longer matter.

Forcing the expert to wait once costs little because the expert would probably have waited anyway. Forcing a hit at the start gains at least half an episode’s worth of points in expectation. A ceiling on the cost of mistakes leaves room for very large gains.

## How much data distinguishes the policies?

The expert hits with probability $1/(4H)+1/(16H^2)$ per move. The second policy swaps the hit and miss probabilities. An excess of misses over hits in the demonstrations makes that second policy strictly more likely. Even a rule that always breaks ties in favor of the expert fails on these samples.

The difference in hit rates is only $1/(8H^2)$. It matters at order $H$ different moments, and a hit early in the episode pays off for order $H$ more moves. The resulting return gap exceeds $1/128$. For every sample size from one through $H^2$, the probability of a strict likelihood error is at least $1/512$.

This conclusion applies to fitting a policy by maximum likelihood. A learner free to choose any policy could hit on the first move in this game.

[Full proof](manuscript.md) · [Lean certificate](lean/Solution.lean) · [Scope](review/scope.md) · [Quiz](exercise.md)
