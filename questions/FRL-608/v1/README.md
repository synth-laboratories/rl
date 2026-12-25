# What is the exact logarithmic factor in minimax regret for strongly observable undirected feedback graphs?

FRL-608 · Revision 1 · Open question · Adapted from the formulation of 24 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-608.html)

Exploration › Feedback-graph bandits · Undirected strongly observable · Exact logarithmic factor

For adversarial bandits on an undirected feedback graph with K vertices and independence number α, minimax regret lies between Ω(√(α T log(K)/log(α))) and O(√(α T (1 + log(K/α)))). Which logarithmic factor is tight?

## Formulation

Let G=(V,E) be a known undirected feedback graph on K=|V| actions with self-loops at every vertex (hence strongly observable) and independence number α=α(G)≥2. Over T rounds an oblivious adversary picks losses ℓₜ in [0,1]^K; upon choosing Iₜ in V, the learner observes ℓₜ(j) for every neighbor j of Iₜ in G (including Iₜ). Write R⋆(G,T) for the minimax expected regret.

$$
\Omega\!\left(\sqrt{\alpha T\,\frac{\ln K}{\ln \alpha}}\right)\le R^\star(G,T)\le O\!\left(\sqrt{\alpha T\left(1+\ln\frac{K}{\alpha}\right)}\right).
$$

Determine whether the minimax regret over undirected strongly observable feedback graphs scales as Θ(√(α T (1 + ln(K/α)))), Θ(√(α T ln(K)/ln(α))), or an intermediate graph-dependent rate, closing the logarithmic gap when α grows polynomially in K.

## What the evidence establishes

- **Alon et al. · Jul 2015** · [Theorems 2 and 3, pp. 3–5, p. 3](<https://proceedings.mlr.press/v40/Alon15.pdf#page=3>) — Classifies feedback graphs and proves Ω(√(α T)) lower and O(√(α T log K)) upper bounds for strongly observable graphs.
- **Eldowa et al. · 28 Oct 2023** · [Theorems 1–2, pp. 3–6, and Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2305.15383v2#page=10>) — Improves the upper bound via q-Tsallis FTRL to O(√(α T (1 + log(K/α)))) and proves an Ω(√(α T log(K)/log(α))) lower bound, leaving the remaining logarithmic gap open.

The graph G is fixed, known, undirected, and has self-loops on every node. Directed graphs without self-loops or weakly observable graphs follow different regimes.

## Source

Khaled Eldowa, Emmanuel Esposito, Tommaso Cesari, Nicolò Cesa-Bianchi · [On the Minimax Regret for Online Learning with Feedback Graphs](<https://arxiv.org/pdf/2305.15383v2#page=10>) · arXiv 2305.15383v2 · Section 6, Conclusions and Future Work, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-608) · [All questions](../../../README.md)
