# FRL-607 · The sharp action exponent with a linear outcome factor

## Finite locally observable games

For $k$ actions, $m$ outcomes and $n$ rounds, the worst-case minimax regret is at most
$$
\min\{n,\,64m\sqrt{kn\log k}\}.
$$
The learner uses only the feedback from its chosen action. The comparison behind the bound follows an improving path under a changing nonnegative objective. A potential bounds the sum of squared loss-row changes on that path, and each feedback comparison is weighted by the cost of playing its action. [Manuscript §§1–3](manuscript.md#1-result-and-quantifiers) · [Lattimore and Szepesvári, v2 discussion](https://arxiv.org/pdf/1907.05772v2#page=15)

For sufficiently large $k$ and $m\ge\exp(Ck)$, a family of finite games forces regret of order $\min\{n,m\sqrt{kn}\}$. For each fixed $\epsilon>0$, the manuscript also constructs games at all sufficiently large $k$ and $m\ge k^{2+\epsilon}$ with the same lower rate up to a power of $\log k$. Thus the smallest uniform power of $k$ with a linear outcome factor is $1/2$, up to logarithms. The lower construction lets different actions use the same outcomes in different symbol chains. An alternative changes the feedback law only at the endpoints of its designated action's chain. [Manuscript §§5–6](manuscript.md#5-a-game-that-multiplies-the-two-costs)

## Fixed outcomes and related models

For each fixed $m\ge2$, the worst-case regret is $\Theta_m(\sqrt n)$ uniformly in $k\ge2$. Here a basis of feedback indicators and a sequence of partitions of the loss rows control the information cost independently of the number of actions. The intermediate outcome regimes and the remaining logarithms are open. [Manuscript §4](manuscript.md#4-fixing-the-number-of-outcomes)

Di Gennaro, Eldowa and Cesa-Bianchi's Lemma 4 gives a related cost-prefix span property in linear partial monitoring. Their Theorem 6 uses off-target feedback invariance for a lower bound with a free conditioning parameter in a continuous-observation game. Here finite symbol chains and guard actions realize the information constraint with an explicit number of outcomes. [Linear partial monitoring, Lemma 4](https://arxiv.org/pdf/2510.19158#page=8) · [Theorem 6](https://arxiv.org/pdf/2510.19158#page=46)

## Evidence

Lean checks the uniform upper bound and an explicit lower family with $k=2K$ and $m=2+8K2^K$ for powers of two $K\ge8$. The broader outcome-count regimes and fixed-outcome bounds are proved in the manuscript. The [verification scope](review/scope.md) details the two checked arguments. The [exercise](exercise.md) derives the path potential, and the [literature review](review/literature.md) traces earlier bounds. Human technical review is pending. Priority remains unestablished.
