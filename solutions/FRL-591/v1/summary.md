# Can weak coverage amplify corrupted comparisons by its inverse?

**Yes.** With two features and within-context feature diameter one, the limiting policy loss at confidence $2/3$ is
$$
\min\left\{\frac12,\ \frac12\log\frac{1+2\alpha/\xi}{1-2\alpha/\xi}\right\}
$$
when $\alpha/\xi<1/2$, and $1/2$ thereafter. Here $\alpha$ is the fraction of comparison labels an adversary may change and $\xi$ is the coverage lower bound. For small ratios, loss is approximately $2\alpha/\xi$.

The hard design makes one reward direction useful in every context and reveals it in only a fraction $\xi$ of the logged pairs. The adversary can concentrate edits on those pairs. Extra data alone cannot remove the ambiguity. An upper bound comes from a policy that randomizes between two actions according to the strength of the observed preference signal.

The formula assumes known features and sampling design, a zero-sum reward parameter, and the specified action-averaged loss. The paper also treats the order of corruption and randomized response.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
