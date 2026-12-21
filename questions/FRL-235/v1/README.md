# Can one trajectory cover every state repeatedly without an extra logarithm?

FRL-235 · Revision 1 · Conjecture · Posed Mar 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-235.html)

Markov chains › Trajectory coverage · One irreducible Markov trajectory · Worst-start expected visit time

A learner estimating a fixed policy’s transition model needs repeated observations at each state. Is the time to collect them determined, up to constant factors, by the first cover time and the rarest state’s stationary probability?

## Formulation

Let P be a finite irreducible discrete-time Markov chain on n states with stationary distribution π and smallest stationary mass π*. Start a single trajectory at any state X₀. For an integer k ≥ 1, let τₖ be the first time t at which each state appears at least k times among X₁ through Xₜ. The initial state at time zero is omitted and every step counts, including consecutive visits created by self-loops. Write tₖ for the largest expected τₖ over starting states. In particular, t₁ is the ordinary cover time with this counting convention. The question is uniform in the chain, n and k, and includes periodic and nonreversible chains.

$$
t_k=\Theta\!\left(t_1+\frac{k}{\pi_*}\right)
$$

Do universal positive constants give this two-sided bound? The lower bound is known. An upper bound of the same order would remove the logarithmic loss in the known general estimate.

## What the evidence establishes

- **Chan et al. · Mar 2021** · [Theorem 22 and equation (10), with Lemma 13 on p. 11, p. 18](<https://proceedings.mlr.press/v132/chan21a/chan21a.pdf#page=18>) — Every irreducible chain satisfies the proposed lower bound. The upper bound is of order log n times the sum of the worst-case hitting time and k divided by the smallest stationary mass.
- **Chan et al. · Mar 2021** · [Theorem 19, p. 15](<https://proceedings.mlr.press/v132/chan21a/chan21a.pdf#page=15>) — The upper bound holds with a universal constant for discrete-time reversible chains, matching the lower bound.
- **Ding · 15 May 2026** · [Theorem 3.2.1 and Corollary 3.2.2, p. 69](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2026/EECS-2026-169.pdf#page=69>) — For continuous-time simple walks on undirected graphs, the expected extra time from the first cover to the second is at most a constant times the geometric mean of the worst-case hitting and cover times.
- **Holmes & Peres · 2 Dec 2026** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2612.04666v1#page=2>) — In an irreducible chain with at least two states and fixed visit quotas, increasing a common holding probability strictly increases each expected time to meet the quotas, counting the starting visit.

This is a repeated-visit stopping time for a single fixed transition kernel and a worst-case start.

## Source

Siu On Chan, Qinghua Ding, Sing Hei Li · [Learning and Testing Irreducible Markov Chains via the k-Cover Time](<https://proceedings.mlr.press/v132/chan21a/chan21a.pdf#page=17>) · ALT 2021 · Section 5, first paragraph, and Section 6 on p. 21, with Definition 4 on p. 6, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-235) · [All questions](../../../README.md)
