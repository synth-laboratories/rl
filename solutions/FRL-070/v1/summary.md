# Must greedy preference learning pay an exponential cost?

**Yes.** The specified greedy rule can pay an exponential price, even when it considers just two possible preference models. Equivalently, the proposed uniform bound with a subexponential multiplier fails.

## The informative comparison hardly happens

The first player uses the equilibrium policy under its current maximum-likelihood model. The other always draws independently from the same reference policy. The two models differ very little on a pair the learner sees often. They disagree almost completely on a pair it rarely sees.

| Pair | Decoy probability the first wins | True probability |
|---|---:|---:|
| A against B | $1-q$ | $q$ |
| A against O | $1-q$ | $1-2q$ |
| B against O | $1/2$ | $1/2$ |

Here $q=(\eta+1)e^{6-\eta}$ is tiny for large $\eta$. The reference assigns B probability $q$. A win by A against O favors the decoy, even though that win is very likely in either world.

## Why a favorable tie rule cannot fix it

A first comparison of O against itself is uninformative. Even the true fitted equilibrium then puts substantial probability on A. One A win against O can make the decoy strictly more likely. With probability above one quarter that lead persists for a number of rounds on the scale of $1/q$.

A best response can exploit the missing comparison. Even after paying the regularization cost, the per-round loss stays large enough that the cumulative cost is exponential in $\eta$. The statistical complexity term grows only logarithmically with the horizon on this example.

An agent that chooses the second action for information can directly test the rare comparison. The lower bound relies on keeping that sampler fixed.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
