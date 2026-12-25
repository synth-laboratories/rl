# Can optimization-free Follow-the-Perturbed-Leader achieve best-of-both-worlds regret for non-size-invariant combinatorial semi-bandits?

FRL-647 · Revision 1 · Open question · Adapted from the formulation of 14 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-647.html)

Exploration › Combinatorial semi-bandits · Optimization-free FTPL · Best-of-both-worlds regret

Follow-the-Perturbed-Leader with Fréchet perturbations recently achieved optimization-free best-of-both-worlds regret for fixed-cardinality m-set semi-bandits using only linear optimization oracle calls. Can FTPL achieve optimal best-of-both-worlds regret for arbitrary non-size-invariant action sets such as shortest paths or general matchings?

## Formulation

Consider a combinatorial semi-bandit over T rounds with d base arms and an arbitrary action set A ⊆ {0, 1}^d of maximum size m = max_{a in A} ||a||_1 where action cardinalities ||a||_1 may vary across A. At each round t, an FTPL policy draws a random perturbation ξ_t in R^d, selects a_t in argmax_{a in A} ⟨a, −L̂_{t−1} + η_t^(−1) ξ_t⟩ via a linear optimization oracle over A (with geometric resampling and no convex program over conv(A)), and observes semi-bandit losses {ℓ_{t,i} : a_{t,i} = 1}.

$$
\mathbb{E}[R_T] = O\bigl(\sqrt{m d T}\bigr)\ \text{(adv.)}\quad\text{and}\quad \mathbb{E}[R_T] = O\!\left(\sum_{i\notin a^*}\frac{\log T}{\Delta_i}\right)\ \text{(stoch.)}.
$$

Does there exist an efficiently sampleable perturbation distribution and step-size schedule for FTPL (using only poly(d) linear-oracle calls per round) that attains the displayed best-of-both-worlds regret for arbitrary non-size-invariant combinatorial sets A ⊆ {0, 1}^d, or do varying action sizes separate FTPL from FTRL?

## What the evidence establishes

- **Chen & Honda · 14 Jun 2025** · [Section 1, p. 1, and Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/2506.12490v1#page=6>) — Proves Fréchet-FTPL achieves best-of-both-worlds optimality in size-invariant combinatorial semi-bandits with O(d²) geometric resampling overhead.
- **Chen et al. · 12 Mar 2026** · [Section 1, p. 3, and Discussion, p. 11, p. 11](<https://arxiv.org/pdf/2603.11764v1#page=11>) — Improves computational efficiency of best-of-both-worlds FTPL for m-set semi-bandits while leaving general non-size-invariant combinatorial structures to future work.

Size-invariant m-set semi-bandits (where ||a||_1 = m for all a in A) are already resolved by Fréchet-FTPL. Hybrid FTRL methods that solve a d-dimensional convex optimization over conv(A) every round violate the optimization-free requirement.

## Source

Botao Chen, Junya Honda · [Note on Follow-the-Perturbed-Leader in Combinatorial Semi-Bandit Problems](<https://arxiv.org/pdf/2506.12490v1#page=6>) · arXiv 2506.12490v1 · Section 1, p. 1, and Theorem 1, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-647) · [All questions](../../../README.md)
