# Exercise · The two temperatures in private expert selection

There are $K$ actions with a fixed, unknown permutation of their mean losses. In the Bernoulli product experiment, let $s_i$ be the count of losses equal to one for label $i$ after $n$ observations. Write $g_i(s)$ for its posterior expected gap under a uniform prior on the permutation. A permutation-equivariant decision rule chooses label $i$ with probability $v_i(s)$ given these counts. Define Gibbs weights
$$
w_i(s)=\frac{e^{-\varepsilon s_i}}{\sum_j e^{-\varepsilon s_j}}.
$$

1. Fix labels with $s_i\le s_j$ and means $u\le v$ assigned to them in that order. For $0<u\le v<1$, find the ratio of the likelihood of this assignment to the exchanged assignment. Explain why posterior expected gaps increase with counts.
2. Suppose the decision rule is pure $\varepsilon$-private under replacement of a full observation row. Explain why $v_i(s)\le e^{\varepsilon(s_j-s_i)}v_j(s)$ when $s_i\le s_j$. Show this implies $\sum_i w_i g_i\le\sum_i v_i g_i$.
3. Explain why the implementable block mechanism uses weights $e^{-\varepsilon s_i/2}$. How does it retain privacy when the selected label is played for a whole block?
4. Take $K=2$ and gaps $(0,1)$. Evaluate the benchmark as an explicit sum, and bound its eventual value up to universal constants.

## Answer key

**1. Posterior order.** The binomial coefficients cancel in the ratio, which equals
$$
\left(\frac{v(1-u)}{u(1-v)}\right)^{s_j-s_i}\ge1.
$$
Pair every permutation with the one swapping those labels. If the gaps on them are unequal, the larger likelihood in each pair assigns the smaller gap to the smaller count. The corresponding cross-multiplied inequality extends to boundary means. Thus $g_i\le g_j$.

**2. The count swap.** Given the counts, each column is a uniform binary string with its prescribed number of ones. Conditional on the current pair of strings, choose $s_j-s_i$ uniformly from rows of type $(0,1)$ and turn them into $(1,0)$. The column counts are exchanged and the overlap of the one-sets is unchanged. Row symmetry makes the result uniform at the new counts and overlap. The overlap law itself is invariant under exchanging the column counts. Other columns remain unchanged and independent. Group privacy across the changed rows, followed by permutation equivariance, gives the stated probability ratio.

In count order, the ratio $v_i/w_i$ is nondecreasing by that inequality. Since $g_i$ is also nondecreasing, the weighted covariance of $v_i/w_i$ and $g_i$ under $w$ is nonnegative. For example expand the covariance as half the sum of pairwise products of differences, with weights $w_iw_j$. The expectation of $v_i/w_i$ under $w$ is one. This yields $\sum_i w_i g_i\le\sum_i v_i g_i$. The Lean declaration `PrivateExperts.swap_bayes` proves this implication from the two order assumptions.

**3. The released draw.** Replacing a row changes each count by at most one. With inverse temperature $\varepsilon/2$, each unnormalized weight changes by at most a factor $e^{\varepsilon/2}$ in either direction. The normalizer changes by the same factor. Thus every output probability satisfies the factor $e^\varepsilon$ bound. A row belongs to one count block and affects one draw. The other block factors stay the same. Repeating the selected action and restricting to a prefix are postprocessing. When losses are fractional, the same proof applies on fixed data-independent conversion coins and then averages over them.

**4. Endpoint means.** The location is forced to be zero. The counts are $0$ and $n$ deterministically, and the gap cost is the probability of choosing the second action. Thus
$$
B_T=\sum_{n=0}^{T-1}\frac{1}{1+e^{\varepsilon n}}.
$$
The first term is $1/2$. The decreasing positive function $x\mapsto (1+e^{\varepsilon x})^{-1}$ has integral $\log 2/\varepsilon$ on $[0,\infty)$. Comparing the infinite sum with this integral gives
$$
\max\{1/2,\log 2/\varepsilon\}\le
\sup_T B_T\le 1/2+\log 2/\varepsilon .
$$
The minimax cost therefore has order $1+1/\varepsilon$ for this profile.

[Full argument](manuscript.md) · [Verification scope](review/scope.md)
