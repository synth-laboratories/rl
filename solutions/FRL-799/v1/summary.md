# Conditional prediction makes approximate sampling cheaper

A sampler can use a known model class by learning only from extensions whose probability the current predictor substantially underestimates. The reduction turns a bound on these prediction mistakes into a bound on prefix-oracle queries. For fixed violation factor, oracle distortion, alphabet size, and accuracy, a budget of $H$ mistakes gives $O(n(1+\sqrt H))$ queries, where $n$ is the sequence length. The oracle gives approximate prefix masses and exact normalized masses at complete sequences.

For a finite class of $S$ models, averaging each model's **conditional** law at the current prefix makes each witnessed update eliminate more than half the candidates while retaining the truth. This recovers the pinned paper's square-root dependence on $\log S$ with a different update and concentration analysis. For an explicit small class, exact leaf comparisons instead identify the target in at most $S-1$ queries. The worst-case order is $\Theta(S)$ for $2\le S\le n$ at every fixed distortion $R>1$. [Golowich, Moitra, and Rohatgi, Theorems 1.2, 3.2, and 4.12](https://arxiv.org/pdf/2606.11437v1)

| Setting | Result |
| --- | --- |
| Finite class or a finite two-sided multiplicative cover | A mistake bound from conditional halving or log-loss aggregation. Cover centers may differ from the true distribution. |
| Fixed-feature autoregressive softmax in dimension $d$ | A witnessed segment gives a separating cut. The resulting method uses $\widetilde O(bnR^5\sqrt d)$ prefix queries at constant accuracy for polynomially bounded parameter and feature norms, where $b$ is the alphabet size. It uses exact arithmetic and oracle operations. |
| Corrupted prefix responses | The sampler tolerates a small probability that a target path reaches a parent with any bad child. Even zero error along the target path alone can require exponentially many queries. |
| Small explicit classes | Exact identification and sampling in at most $S-1$ normalized leaf queries, with a matching worst-case order for $2\le S\le n$. |

The general minimax crossover, a tight class-dependent capacity, and computational guarantees from a general-purpose optimization oracle remain open. The formal certificate covers components of the argument, including exact trial-tree recursions, concentration inequalities, and separating-cut calculations. [Manuscript](manuscript.md) · [Verification scope](review/scope.md) · [Literature](review/literature.md) · [Exercises](exercise.md)
