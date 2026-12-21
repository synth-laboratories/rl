# Can short observation sequences make planning efficient?

FRL-089 · Revision 1 · Open question · Posed Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-089.html)

Partial observability › Multi-step observability · Known overcomplete POMDPs · Planning time

A single observation may reveal little about a hidden state. Suppose every policy that reacts only to its latest observation produces short observation sequences that distinguish state beliefs. Is that enough to plan well with access to the full history?

## Formulation

Consider a known finite-horizon tabular POMDP with H stages, S states, A actions and O possible observations, allowing S to exceed O. The transition and observation kernels may vary by stage. Known rewards in [0,1] depend on the current observation and are summed. A reactive policy chooses an action using only the stage and the current observation. Let Kₕ,ₘ under π map a belief just before the stage-h observation to the law of the next m observations, beginning at h, with actions marginalized out. Fix 2 ≤ m ≤ H and a positive γ. Require the inequality for every reactive policy π, each stage h ≤ H − m + 1 and every pair of state beliefs b and b′.

$$
\|K_{h,m}^{\pi}b-K_{h,m}^{\pi}b'\|_1\ge\gamma\|b-b'\|_1
$$

For fixed m and γ, does this condition allow a planner to find a policy within ε of the best full-history policy for every positive ε? Require planning and action selection to take quasipolynomial time in the model description length and 1/ε. The observation window uses the authors’ preceding hidden Markov model definition. The time target uses their one-step planning benchmark.

## What the evidence establishes

- **Golowich et al. · 2 Jun 2023** · [Theorems 1.2–1.3, p. 4](<https://dspace.mit.edu/server/api/core/bitstreams/22b32f34-b741-4dc7-8ec6-2910a6e591da/content#page=4>) — The one-step belief separation condition yields exponential filter stability and a quasipolynomial planner.
- **Golowich et al. · 2 Jun 2023** · [Theorem 1.7, p. 5](<https://dspace.mit.edu/server/api/core/bitstreams/22b32f34-b741-4dc7-8ec6-2910a6e591da/content#page=5>) — For an uncontrolled hidden Markov model, several observations can suffice for quasipolynomial learning of its observation law, even with singular transitions.
- **Liu et al. · 28 Jun 2022** · [Corollary 8, p. 11](<https://proceedings.mlr.press/v178/liu22f/liu22f.pdf#page=11>) — An algorithm learns an overcomplete POMDP with polynomial sample complexity for fixed window length using tests indexed by fixed action sequences. Its optimization is computationally expensive.
- **Dobson et al. · 6 Nov 2026** · [Theorem 1 and Theorem 5, p. 13, p. 4](<https://arxiv.org/pdf/2611.09778v1#page=4>) — Decoding the state from a single observation with uniformly positive success probability suffices for quasipolynomial planning and includes Euclidean observability.

Using only a prescribed exploratory action sequence to distinguish beliefs changes the premise.

## Source

Noah Golowich, Ankur Moitra, Dhruv Rohatgi · [Planning and Learning in Partially Observable Systems via Filter Stability](<https://dspace.mit.edu/server/api/core/bitstreams/22b32f34-b741-4dc7-8ec6-2910a6e591da/content#page=5>) · STOC 2023 · Section 1.2, Multi-step observable POMDPs?, p. 5.

[Reactive-policy formulation · Rohatgi’s February 2023 thesis, p. 15](<https://dspace.mit.edu/server/api/core/bitstreams/60f0e5db-6093-4e5f-81c9-79ad1c47e325/content#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-089) · [All questions](../../../README.md)
