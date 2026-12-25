# Is there a strongly polynomial-time algorithm for discounted MDPs with a variable discount factor?

FRL-598 · Revision 1 · Open question · Adapted from the formulation of 23 Aug 2012 · [FrontierRL](https://frontierrltheory.com/questions/frl-598.html)

Optimization › Discounted MDPs · Variable discount factor · Arithmetic operations

Simplex and policy iteration are strongly polynomial when the discount factor is fixed or transitions are deterministic. Does any algorithm solve general finite stochastic discounted MDPs in strongly polynomial time when γ is part of the input?

## Formulation

A finite discounted MDP is specified by n states, m total state-action pairs, rational transition probabilities P(s'|s,a) in [0,1] summing to one, rational rewards r(s,a), and a rational discount factor γ in (0,1) supplied as part of the input. An optimal stationary deterministic policy π⋆ solves the Bellman optimality equation v⋆(s)=max_a (r(s,a)+γ ∑_{s'} P(s'|s,a) v⋆(s')).

$$
\mathrm{ops}(n,m,P,r,\gamma)\le \mathrm{poly}(n,m),\qquad \text{independent of }\mathrm{bit}(P,r,\gamma)\text{ and }(1-\gamma)^{-1}.
$$

Does there exist a strongly polynomial-time algorithm performing poly(n,m) elementary arithmetic operations (+,−,×,/,≤) independent of the bit-lengths of P, r, γ and independent of 1/(1−γ), while keeping intermediate bit-sizes polynomial in input encoding length, that computes an optimal stationary policy π⋆ for every finite discounted MDP?

## What the evidence establishes

- **Post & Ye · 31 Jan 2013** · [Theorem 1, p. 2, and Section 5, Open problems, p. 12, p. 12](<https://arxiv.org/pdf/1208.5083v2#page=12>) — Proves the simplex method with the largest-marginal-gain rule is strongly polynomial for deterministic MDPs with variable discount factor and poses extending strong polynomiality to general stochastic MDPs.

Algorithms whose operation count scales with 1/(1−γ) or log(1/(1−γ)) or input bit-length are weakly polynomial and do not resolve the question. Both deterministic and randomized pivoting, scaling, or combinatorial LP methods are permitted.

## Source

Ian Post, Yinyu Ye · [The simplex method is strongly polynomial for deterministic Markov decision processes](<https://arxiv.org/pdf/1208.5083v2#page=12>) · arXiv 1208.5083v2 · Section 5, Open problems, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-598) · [All questions](../../../README.md)
