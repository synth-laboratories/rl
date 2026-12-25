# Is there a polynomial-time asymptotically instance-optimal algorithm for online best-policy identification in communicating or linear MDPs?

FRL-640 · Revision 1 · Open question · Adapted from the formulation of 5 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-640.html)

Exploration › Best-policy identification · Communicating and linear MDPs · Asymptotic instance complexity

Fixed-confidence best-policy identification in communicating tabular MDPs and linear MDPs satisfies an exact information-theoretic lower bound T^*(M) log(1/δ), but computing the optimal exploration allocation requires solving a nonconvex max-min program over all alternative MDPs. Can a polynomial-time algorithm match T^*(M) up to a universal constant?

## Formulation

Consider fixed-confidence best-policy identification in an unknown discounted communicating tabular MDP M with S states, A actions, and unique optimal policy π^* (observed along a single controlled trajectory), or in a discounted d-dimensional linear MDP under a generative model. A δ-PAC learner stops at a random time τ_δ and outputs π^* with probability at least 1 − δ. Let Ω(M) be the polytope of feasible stationary occupancy allocations and Alt(M) be the set of alternative MDPs with a different optimal policy, defining characteristic time T^*(M).

$$
\limsup_{\delta\to 0}\frac{\mathbb{E}_M[\tau_\delta]}{\log(1/\delta)} \le C\cdot T^*(M),\qquad T^*(M)^{-1} = \sup_{\omega\in\Omega(M)}\inf_{M'\in\mathrm{Alt}(M)}\sum_{s,a}\omega(s,a)\,\mathrm{KL}(P_M\|P_{M'}).
$$

Does there exist a polynomial-time (in S, A, 1/(1−γ) or d, 1/(1−γ)) δ-PAC algorithm attaining the displayed asymptotic instance-optimality bound for an absolute constant C (ideally C = 1) across all communicating tabular MDPs or linear MDPs, or is constant-factor approximation of T^*(M) computationally hard?

## What the evidence establishes

- **Marjani et al. · 5 Jun 2021** · [Lemma 1 and Section 3–4, pp. 4–8, p. 4](<https://arxiv.org/pdf/2106.02847v1#page=4>) — Derives the exact navigation lower bound T^*(M) log(1/δ) for online BPI in communicating MDPs and shows tractable convex relaxations lose extra factors in S and 1/(1−γ).
- **Taupin et al. · 11 Aug 2022** · [Theorems 1–3, pp. 5–7, p. 5](<https://arxiv.org/pdf/2208.05633v1#page=5>) — Derives the nonconvex instance-specific lower bound for fixed-confidence BPI in discounted linear MDPs and gives a tractable allocation algorithm with suboptimal multiplicative gaps.

Deterministic-transition MDPs and computationally intractable algorithms that enumerate all A^S policies or solve nonconvex global saddle points are excluded. Minimax regret minimization is a distinct objective.

## Source

Aymen Al Marjani, Aurélien Garivier, Alexandre Proutière · [Navigating to the Best Policy in Markov Decision Processes](<https://arxiv.org/pdf/2106.02847v1#page=4>) · arXiv 2106.02847v1 · Section 3, Lemma 1 and navigation lower bound, pp. 4–5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-640) · [All questions](../../../README.md)
