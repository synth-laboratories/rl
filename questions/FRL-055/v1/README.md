# Can a short-memory agent beat the necklace policy?

FRL-055 · Revision 1 · Conjecture · Posed 16 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-055.html)

Partial observability › Finite memory · Two arms and a rolling window · Long-run error

An agent can use its recent actions to encode older evidence. Can any other strategy make fewer mistakes in the long run?

## Formulation

Each pull gives a fresh ±1 payout. One of two arms, chosen uniformly, pays +1 with probability (1+μ)/2 and the other with (1−μ)/2, for fixed μ strictly between zero and one. An independent coin resets the game each step with probability r. Redraw the assignment and refill the window from a fixed law independent of it, without a reset signal. A stationary randomized policy sees only the last m action–reward pairs. Fix m ≥ 1. Group length-m action strings by cyclic rotation. Join classes with representatives one bit apart. Let n(m) count vertices on a longest simple path between the two constant strings, including both endpoints.

$$
q_*=(1+\alpha^{m(1-n(m))})^{-1}
$$

Set α = (1−μ)/(1+μ). At each r take the infimum stationary probability of choosing the worse arm over all such policies. Does it tend to q* as r tends to zero?

## What the evidence establishes

- **Cover & Hellman · Mar 1970** · [Section II, equations 6–7, p. 2](<https://isl.stanford.edu/~cover/papers/transIT/0185cove.pdf#page=2>) — Cover and Hellman distinguish a sliding window from a finite memory whose contents the agent can update freely. Their optimality result allows free updates.
- **Geiger et al. · 18 Nov 2021** · [Theorem 4.3 and Definition 4.1, pp. 6–7, p. 7](<https://arxiv.org/pdf/2106.08849v2#page=7>) — The necklace policy approaches the displayed error as its switching probabilities and the reset rate vanish on different scales.
- **Dzoba · 17 Oct 2026** · [Abstract and introduction, p. 1](<https://arxiv.org/pdf/2610.24758v1#page=1>) — A conditional result about ordering necklaces concerns which paths exist. It gives no lower bound on mistakes by other policies.

The path need not visit every class. The comparison includes every policy with the same window and no extra memory or clock.

## Source

Mario Geiger, Christophe Eloy, Matthieu Wyart · [How Memory Architecture Affects Learning in a Simple POMDP: The Two-Hypothesis Testing Problem](<https://arxiv.org/pdf/2106.08849v2#page=9>) · arXiv 2106.08849v2 · Section 6, Table 1, p. 9.

[Original formulation · 2021 preprint, p. 8](<https://arxiv.org/pdf/2106.08849v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-055) · [All questions](../../../README.md)
