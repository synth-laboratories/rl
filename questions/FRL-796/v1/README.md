# Can a single hybrid RL algorithm simultaneously beat offline-only and online-only minimax rates without single-policy concentrability, and are optimism and pessimism strictly beneficial?

FRL-796 · Revision 1 · Conjecture · Adapted from the formulation of 8 Aug 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-796.html)

Learning theory › Unified hybrid RL without concentrability and optimism–pessimism · Linear and general function-approximation hybrid offline-plus-online RL with C* = ∞ · Simultaneous offline- and online-minimax domination and optimism–pessimism separation

Without single-policy concentrability in linear MDPs, two separate hybrid algorithms—RAPPEL (reward-agnostic exploration plus pessimism) and HYRULE (warm-started optimism)—individually beat offline-only and online-only minimax barriers. Whether one unified polynomial-time algorithm can dominate both rates simultaneously (including beyond linear MDPs), and whether optimism and pessimism are strictly needed in hybrid RL, remains an open conjecture.

## Formulation

In hybrid RL over a d-dimensional linear MDP (or Bellman-complete class F), a learner receives N_off offline episodes from an arbitrary behavior policy π_b without assuming finite single-policy concentrability C* and conducts N_on online episodes. Partition the state–action space X = X_off ⊔ X_on with projected feature dimensions d_off, d_on and partial offline concentrability c_off(X_off). RAPPEL beats the offline-only minimax suboptimality bound, while HYRULE achieves regret Õ(√(c_off(X_off)^2 d H^3 N_on^2 / N_off) + √(d_on d H^3 N_on)) beating online-only minimax √(d^2 H^3 N_on), using two distinct algorithms.

$$
\mathrm{SubOpt}(\hat{\pi})\le\widetilde{O}\Bigl(\min\Bigl\{\mathcal{E}_{\mathrm{off}}^*,\mathcal{E}_{\mathrm{on}}^*,\sqrt{\frac{c_{\mathrm{off}}dH^3}{N_{\mathrm{off}}}}+\sqrt{\frac{d_{\mathrm{on}}dH^3}{N_{\mathrm{on}}}}\Bigr\}\Bigr)\quad\text{at }C^*=\infty.
$$

Determine whether a single polynomial-time hybrid RL algorithm can simultaneously beat both offline-only and online-only minimax lower bounds without single-policy concentrability (in linear MDPs and general function approximation), and prove or refute the optimism–pessimism conjecture by quantifying the minimax separation among greedy (neither optimistic nor pessimistic), purely optimistic, purely pessimistic, and combined optimistic–pessimistic hybrid algorithms.

## What the evidence establishes

- **Song et al. · 11 Mar 2023** · [Theorem 1, pp. 4–6, p. 5](<https://arxiv.org/pdf/2210.06718v3#page=5>) — Proves Hy-Q achieves polynomial hybrid regret under finite single-policy concentrability C* and bilinear rank d without explicit optimism or pessimism, sharpening the question when C* = ∞.
- **Amortila et al. · 4 Jun 2024** · [Sections 3–5, pp. 6–12, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — Derives general function-approximation hybrid regret via density ratios, with suboptimal d, H scaling and without dominating offline-only minimax bounds.
- **Tan et al. · 8 Aug 2024** · [Table 2, p. 4, Theorems 1–2, pp. 8–11, and Section 5, p. 14, p. 14](<https://arxiv.org/pdf/2408.04526v1#page=14>) — Separately beats offline-only and online-only linear-MDP barriers without C* via RAPPEL and HYRULE, explicitly posing a single unified algorithm and conjecturing strict benefits of optimism and pessimism in hybrid RL.
- **Sentenac et al. · 7 Dec 2026** · [Sections 2–4, pp. 4–10, p. 5](<https://arxiv.org/pdf/2502.08259v3#page=5>) — Analyzes balancing optimism and pessimism in bandit and structured offline-to-online learning without resolving unified linear-MDP or general function-approximation hybrid RL.

This entry covers the unified hybrid offline-plus-online algorithm and optimism–pessimism conjecture without single-policy concentrability, separate from the purely offline cubic-horizon linear-MDP question posed on the same page. Algorithms requiring finite global C*, tabular-only PAC bounds, or pairs of separate algorithms for offline and online improvements do not settle the conjecture.

## Source

Kevin Tan, Wei Fan, Yuting Wei · [Hybrid Reinforcement Learning Breaks Sample Size Barriers in Linear MDPs](<https://arxiv.org/pdf/2408.04526v1#page=14>) · arXiv 2408.04526v1 · Section 5, p. 14, Table 2, p. 4, and Theorems 1–2, pp. 7–11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-796) · [All questions](../../../README.md)
