# Can a learner do without the identity of the updated spin?

FRL-028 · Revision 1 · Open question · Posed 11 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-028.html)

Partial observability › Online prediction · Glauber dynamics · Expected regret

A configuration can repeat because the chosen spin kept its value. Can an efficient predictor learn from the sequence alone when those updates leave no visible trace?

## Formulation

Start at a known binary vector X₀ of length n. Each round independently selects a uniform index i and resets its bit to one with probability σ(hᵢ + ∑ⱼ Aᵢⱼ Xₜ₋₁,ⱼ), and to zero otherwise. Here σ is logistic, A is symmetric with zero diagonal, and all entries of A and h are unknown and bounded in magnitude by B ≥ 1. The learner observes the new vector, predicts a binary label and sees the true label. The learner knows B. The label function is fixed before sampling and may lie outside the comparator class of VC dimension d. Both the function and the comparators take only the current configuration as input.

$$
\mathbb E R_T\lesssim \sqrt{dT}\left(1+n\sqrt{\log(BTn)}\right)
$$

Can a learner with an agnostic empirical risk minimization oracle meet this bound up to a universal factor in time polynomial in n, T and B without seeing the chosen index? Require the bound uniformly in the start, model, label rule and class, averaging over the trajectory and learner. Regret counts excess mistakes over the best fixed classifier in hindsight.

## What the evidence establishes

- **Voitovych et al. · 11 Jun 2026** · [Theorem 5.6, p. 18](<https://arxiv.org/pdf/2606.13576v1#page=18>) — The benchmark holds uniformly over initial configurations and parameters when the selected index is supplied on every round, including repeats.
- **Gaitonde et al. · 21 Jul 2025** · [Theorems 1.1 and 1.2, p. 5](<https://arxiv.org/pdf/2507.15173v1#page=5>) — These results infer the interaction graph or its parameters from dynamics without observing attempted updates. Their continuous-time model reveals flips. Their bounds depend on the interaction width, and the parameter estimation result assumes a known graph.

Every configuration and every repeat is observed. The hidden datum is the selected index. The authors ask for a similar guarantee. Here the benchmark is the same order as Theorem 5.6. The learner has no simulator for the true parameters.

## Source

Sasha Voitovych, Abhishek Shetty, Noah Golowich, Alexander Rakhlin · [Learning with Simulators: No Regret in a Computationally Bounded World](<https://arxiv.org/pdf/2606.13576v1#page=18>) · arXiv 2606.13576v1 · §5.2.2, after Theorem 5.6, p. 18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-028) · [All questions](../../../README.md)
