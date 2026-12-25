# Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?

FRL-600 · Revision 1 · Open question · Adapted from the formulation of 23 Jan 2013 · [FrontierRL](https://frontierrltheory.com/questions/frl-600.html)

Optimization › Policy iteration · Binary-action discounted MDPs · Expected iterations

Mansour and Singh introduced randomized policy iteration on binary-action MDPs, flipping a uniformly random nonempty subset of improvable states at each step, and proved a subexponential upper bound. Is its worst-case expected iteration count polynomial in the number of states?

## Formulation

Consider a finite discounted MDP with n states and two actions per state, A(s)={0,1}. At each iteration from current policy π, let S(π) be the set of states with a strictly improving action under V^π. Mansour–Singh randomized policy iteration chooses a subset U⊆S(π) uniformly at random among all 2^|S(π)|−1 nonempty subsets, switches π(s) on all s in U to obtain π', and repeats until S(π)=∅.

$$
\max_{M\in\mathcal{M}_n}\max_{\pi_0\in\{0,1\}^n}\mathbb{E}\left[T_{\mathrm{MS}}(M,\pi_0)\right]\le\mathrm{poly}(n).
$$

Does there exist a polynomial P(n) such that for every finite two-action discounted MDP M on n states and every starting policy π₀, the expected number of iterations of Mansour–Singh randomized policy iteration is at most P(n), or is the worst-case expected iteration count super-polynomial in n?

## What the evidence establishes

- **Mansour & Singh · 23 Jan 2013** · [Theorem 4, p. 5, and Section 7, p. 8, p. 2](<https://arxiv.org/pdf/1301.6718v1#page=2>) — Proves an O(2^(0.773n)) expected-iteration bound for randomized policy iteration (later tightened to O(2^(0.708n)) and subexponentially) and asks whether the true worst-case bound is polynomial.

The update rule is fixed to Mansour–Singh's uniform nonempty-subset switching rule on binary-action MDPs (corresponding to an acyclic unique-sink orientation of the n-cube). Deterministic Howard policy iteration and single-state random-facet rules are distinct.

## Source

Yishay Mansour, Satinder Singh · [On the Complexity of Policy Iteration](<https://arxiv.org/pdf/1301.6718v1#page=2>) · arXiv 1301.6718v1 · Section 1, p. 2, and Section 7, Open problems, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-600) · [All questions](../../../README.md)
