# Which regret exponents can finite games have under Rustichini’s benchmark?

FRL-411 · Revision 1 · Conjecture · Posed 22 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-411.html)

Learning theory › Partial monitoring · Finite Rustichini games · Minimax regret exponent

When observations cannot distinguish outcomes that require different decisions, the usual best-in-hindsight benchmark can be impossible. A benchmark based on the information obtainable from feedback reveals finer learning rates even in finite games.

## Formulation

Fix a finite partial monitoring game with k actions, finite latent outcomes Z, known losses L(a,z) in [0,1] and known signals S(a,z). An oblivious adversary fixes distributions x₁,…,x_T on Z. At round t the learner chooses pₜ from past actions and signals, draws aₜ from pₜ and observes S(aₜ,zₜ), where zₜ is independently drawn from xₜ. Write x∼y if S(a,z) has the same law under x and y for every action a. Let V(p,x)=max_{y∼x} E[L(a,z)] for independent a∼p and z∼y, and V*(x)=min_p V(p,x). Let R_T* be the infimum over learners of the supremum over x₁,…,x_T of E[Σₜ V(pₜ,xₜ)]−T V*((Σₜ xₜ)/T). The game is fixed as T grows.

$$
\lim_{T\to\infty}\frac{\log R_T^*}{\log T}\in \{0,\tfrac12\}\cup\left\{\frac{2^i}{2^{i+1}-1}:i=1,2,\ldots\right\}
$$

Lattimore conjectures that for every fixed finite Rustichini game this limit exists and belongs to the displayed list, including 2/3, 4/7 and 8/15. For an identically zero-regret game the displayed exponent is defined to be 0. The question otherwise uses the ordinary logarithm of minimax regret. Equation (2) and the analysis in Appendix E evaluate the regret at the learner’s action distribution pₜ.

## What the evidence establishes

- **Lattimore & Szepesvári · Jun 2019** · [Theorem 9, p. 8](<https://proceedings.mlr.press/v99/lattimore19a/lattimore19a.pdf#page=8>) — For ordinary regret against the best action in hindsight, finite partial monitoring has four possible regimes with regret zero, square-root, two-thirds-power or linear in the horizon.
- **Kwon & Perchet · Apr 2017** · [Theorem 4.1, p. 7](<https://proceedings.mlr.press/v54/kwon17a/kwon17a.pdf#page=7>) — Approachability with partial monitoring provides a general upper bound of order T^(2/3) on cumulative Rustichini regret, as discussed in Lattimore’s 2022 paper.
- **Lattimore · Jul 2022** · [Theorem 3, p. 5](<https://proceedings.mlr.press/v178/lattimore22a/lattimore22a.pdf#page=5>) — A generalized information ratio determines the upper limiting exponent of minimax regret for each finite Rustichini game. The theorem does not classify which exponents occur.
- **Lattimore · Jul 2022** · [Theorem 9, p. 11](<https://proceedings.mlr.press/v178/lattimore22a/lattimore22a.pdf#page=11>) — One finite example has Rustichini minimax regret with upper limiting exponent 4/7, beyond the ordinary finite-game classification.

Infinite latent outcome spaces or the ordinary best-in-hindsight regret criterion lead to different classification problems.

## Source

Tor Lattimore · [Minimax Regret for Partial Monitoring: Infinite Outcomes and Rustichini’s Regret](<https://proceedings.mlr.press/v178/lattimore22a/lattimore22a.pdf#page=12>) · COLT 2022 · Section 6, Classification of finite Rustichini games, p. 12.

[Original formulation · February 2022 preprint, p. 12](<https://arxiv.org/pdf/2202.10997v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-411) · [All questions](../../../README.md)
