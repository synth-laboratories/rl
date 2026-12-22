# Does minimax-optimal Sequential Halving retain its instance-dependent error rate?

**No.** The specific allocation in [FRL-431](../../../questions/FRL-431/v1/) can return an inferior arm with probability at least $3/32$ even when the proposed instance-dependent guarantee, with any fixed power of a logarithm, predicts a vanishing error probability.

## How the algorithm chooses an arm

Imagine sampling $n$ sources of uncertain reward, with a total budget of $T$ samples. The goal is to recommend a source whose mean reward is within $\varepsilon$ of the largest mean. Sequential Halving samples every remaining source in each stage and discards the half with the lowest empirical means. Each stage ranks the sources using only its new observations.

For $n=2^d$, the allocation called Option 2 takes
$$
\left\lfloor\frac{T}{81n}\left(\frac{16}{9}\right)^{\ell-1}\ell\right\rfloor
$$
new samples from each surviving source at stage $\ell$, up to the final comparison at $\ell=d$.

## Why the final comparison matters

Consider an arm with rewards $1/4$ and $3/4$, each equally likely. A second arm always pays $1/2-1/n$. Every other arm pays zero. For $n\ge8$ and $T\ge81n$, the two leading arms survive every stage except the last because their observed rewards are always positive. The final choice is between them, and their means differ by just $1/n$.

For example, take $n=8$ and $T=648$. The three stages sample each remaining arm $1$, $3$ and $9$ times, respectively. The runner-up's final empirical mean is $3/8$. If the best arm draws its higher reward at most twice in the final nine samples, its mean is below $3/8$. This happens with exact probability $(1+9+36)/2^9=23/256$. Earlier draws cannot alter which two arms reach this comparison.

For a growing family, choose $n=2^{12k}$, $T=81n^2 2^k$ and $\varepsilon=1/(2n)$. The last stage uses $m$ samples per arm with
$$
\frac{m}{n^2}\le\frac{12k}{2^k}\longrightarrow 0.
$$
Resolving the gap in the final comparison requires a number of samples on the scale of $n^2$. A bound using the second and fourth moments of independent fair signs shows that the final comparison still goes wrong with probability at least $3/32$ for all sufficiently large $k$.

The instance-dependent scale $H_2(\varepsilon)$ from the question equals $2n^2$ on this family, as does the scale $M(\varepsilon)$ in the budget condition. The ratio $T/[2n^2(\log(2n))^q]$ tends to infinity for every fixed $q\ge0$. The proposed error bound would tend to zero, contradicting the constant lower bound.

## Why the worst-case guarantee still holds

The [minimax result of Zhao et al.](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=30) concerns worst-case performance and gives an error guarantee when the budget is sufficiently large relative to $n/\varepsilon^2$. The budget in this example is asymptotically small relative to that scale. Moreover, even on a wrong recommendation, the loss in mean reward is only $1/n$. The worst-case expected simple regret rate therefore remains compatible with this counterexample.

The [proof](manuscript.md) and [worked exercises](exercise.md) explain the failure for the published Option 2 allocation using fresh stage means. The [Lean certificate](lean/Solution.lean) checks the quantified counterexample, including the recursive selection and the probability bound. The paper also proves a separate result about a modified schedule. Splitting the budget between equal spending per round and a geometric allocation recovers both rate guarantees, with a logarithmic allowance on the instance-dependent rate. That argument is written only. Human review is pending.
