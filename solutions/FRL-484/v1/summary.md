# Does the Bayesian regret game have a value for Dirichlet-product priors?

**No.** The two orders of play have different values, even in a game with just two states and two decisions.

## One choice, one reward

Both actions start in state zero. Action A reaches state one with probability $X$, action B with probability $Y$. A move pays the state number **before** the transition. The first reward is zero and the second depends entirely on the first move. At that point the player may have learned something, but the information comes too late.

The two probabilities come from independent beta distributions. A comparator who sees the actual pair earns $\max(X,Y)$ in expectation.

| Who commits first? | What the other side can do | Game value |
|---|---|---|
| Nature chooses a prior | The player chooses the better mean | $1/4$ |
| The player fixes a policy | Nature favors the less popular action | $1/2$ |

## Where the quarter comes from

If nature keeps the two means equal to one half and makes each probability nearly zero or nearly one, the comparator usually finds at least one good action. It earns nearly three quarters. The player earns one half. No independent choice of priors does worse for the player because $\max(X,Y)\le X+Y-XY$ and the expectation of $XY$ factors.

If the player commits first, a fair coin caps the regret at one half. Nature can make the less likely action almost certain to succeed and the other almost certain to fail. The extreme probabilities are approached using positive distribution parameters.

A shared coin could instead put the two advantages on opposite sides every time. That would make the transition rows dependent. Independence is what keeps the two orders of play distinct.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
