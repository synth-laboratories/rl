# At which beliefs can a finite-block forgetting bound vanish?

There is an exact test for membership in the singular set in [the question](../../../questions/FRL-302/v1/). Two mechanisms explain all the ways the finite-block forgetting rate can approach zero.

## Two tests on the model

For each possible initial state, compute the probabilities of all pairs (observation word, final hidden state) over one block. The word consists of all observations in the block. Use these probabilities to check two conditions at a limiting belief $\rho$. Membership in the singular set is equivalent to at least one condition holding.

1. Take the states of positive probability under $\rho$. Join any two whose possible pairs overlap, and find the connected components of this graph. Form a matrix with one row per word and one column per component. Each entry is the joint probability, under $\rho$, of starting in that component and seeing that word. Singularity occurs if the columns are linearly dependent.
2. Look for a state of zero probability under $\rho$ whose possible pairs are disjoint from those of every occupied state. Every word that this rare state can emit must also be possible from at least one other state whose possible pairs are all disjoint from those of the rare state. Those other states may themselves have zero probability under $\rho$.

The first mechanism gives a zero rate at $\rho$ itself. The second can give an arbitrarily small rate nearby, even when the rate at $\rho$ is infinite.

## Why rare states matter

Imagine two static hidden states which each emit either of two symbols, with respective probabilities $(3/4,1/4)$ and $(1/4,3/4)$. The two emission laws are distinguishable. Their probability columns are independent at any interior belief, giving a positive forgetting rate there. At a belief concentrated on one state the rate is infinite. Yet both concentrated beliefs are singular. The state with small initial probability can produce either symbol, and the final state identifies the initial state. Subtracting the rare state's posterior probability given the symbol from its indicator gives a centered test whose conditional expectation given the initial state retains almost all of the test’s second moment as the initial probability of that state tends to zero. The [worked exercises](exercise.md) calculate this effect explicitly.

[Mehta](https://arxiv.org/pdf/2610.15085v1#page=26) established continuity while the set of occupied states stays fixed. The [proof](manuscript.md) handles arbitrary changes of support and relative rates of vanishing probabilities. The [Lean certificate](lean/Solution.lean) establishes the singular-set equivalence through a matrix kernel test and the disjoint-support and word-coverage condition. The further formula for the value of the entire rate envelope is a written theorem. The result concerns the finite-block forgetting certificate. Convergence of actual posterior trajectories requires separate dynamical arguments.
