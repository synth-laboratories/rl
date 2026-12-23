# Can equal immediate rewards isolate discount factors in continuous states?

FRL-533 · Revision 1 · Conjecture · Adapted from the formulation of 9 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-533.html)

Learning theory › Structural dynamic choice · Stationary logit choices with a continuous state · Discreteness of the identified set

Equal immediate payoffs can make two choices reveal how an agent values the future. Can such a comparison isolate the plausible discount factors when the state varies continuously?

## Formulation

Use a stationary infinite-horizon logit decision model with compact metric state space X and a finite action set. Each action a has a known Feller transition kernel Qₐ, so its expectation operator preserves continuous functions. Its payoff is an unknown continuous flow payoff plus an independent unit-scale type-I extreme-value shock. Assume a reference action K has zero flow payoff everywhere. Observe the positive continuous conditional choice probabilities pₐ at every state. The probabilities and kernels are rationalizable by some geometric discount β∈[0,1) and continuous flow payoffs obeying one equality uₖ(x)=uₗ(y), where k differs from K and the pairs (x,k),(y,l) differ. Let M be the bounded function given by the negative logarithm of the probability of reference action K. Suppose that the observed log odds for k versus K at x differ from those for l versus K at y, or the signed measure Qₖ(·|x)−Q_K(·|x)−Qₗ(·|y)+Q_K(·|y) integrates M to a nonzero number.

$$
\mathcal B\text{ is closed and discrete in }[0,1),\quad |\mathcal B\cap[0,1-\varepsilon]|<\infty\quad(0<\varepsilon<1)
$$

Let B be the set of all discount factors in [0,1) for which some continuous flow payoffs with the same reference payoff and exclusion yield the observed choice probabilities under the supplied transitions. Do both displayed conclusions hold? Closedness is relative to [0,1). The assumptions specialize the conjectured continuous-state extension to compact Feller models and preserve the observable nondegeneracy condition from the discrete-state result.

## What the evidence establishes

- **Abbring & Daljord · 16 Sept 2019** · [Theorem 1 and Corollary 1 on p. 11, p. 10](<https://arxiv.org/pdf/1808.10651v4#page=10>) — With finite states the same exclusion and observable nondegeneracy give closed discrete identification and finitely many candidates bounded away from 1.
- **Abbring et al. · 9 Jul 2025** · [Theorem 6, p. 19](<https://arxiv.org/pdf/2507.07286v1#page=19>) — In the finite-state geometric specialization the identified set has at most the number of states under the stated conditions.
- **Blevins · Nov 2014** · [Theorem 2 and Assumption 6 on p. 9, p. 10](<https://jblevins.org/research/dcident-qe.pdf#page=10>) — This continuous-state model identifies flow payoffs where behavior is observable given extra assumptions, including a known discount factor.

The bound on cardinality is local to compact discount ranges. Point identification and a global finite bound are stronger claims. State observations are exact, and the source conjecture concerns the geometric-discount theorem even though the paper also studies present bias.

## Source

Jaap H. Abbring, Øystein Daljord, Fedor Iskhakov · [Identifying Present-Biased Discount Functions in Dynamic Discrete Choice Models](<https://arxiv.org/pdf/2507.07286v1#page=19>) · arXiv 2507.07286v1 · Section 4.3, after Theorem 6 and before Section 5, p. 19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-533) · [All questions](../../../README.md)
