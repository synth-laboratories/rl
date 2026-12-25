# What is the exact r-round adaptivity versus interventional budget frontier in active causal DAG discovery?

FRL-691 · Revision 1 · Open question · Adapted from the formulation of 9 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-691.html)

Exploration › Active causal discovery · r-round interventional DAG search · Verification-competitive frontier

In r-round adaptive causal DAG discovery from an observational essential graph, atomic interventions achieve O(min{r, log n} · n^{1/min{r, log n}}) competitive ratio against the verification number versus an Ω(n^{1/r}) lower bound. Closing this gap for bounded-size k ≥ 1, weighted, off-target, and finite-sample noisy interventions remains open.

## Formulation

Let G^* = (V, E^*) be an unknown n-vertex causal DAG whose observational essential graph E(G^*) is given. Across r sequential adaptive rounds (1 ≤ r ≤ n), a learner selects a batch I_j of interventions, each targeting a subset I ⊆ V of size |I| ≤ k (with optional vertex weights w_v or stochastic off-target realizations), and observes the updated interventional essential graph until all edges are oriented. Let ν_k(G^*) be the minimum number of size-at-most-k interventions needed by an omniscient oracle to verify G^* within E(G^*).

$$
\Omega\!\bigl(n^{1/r}\,\nu_k(G^*)\bigr)\ \le\ \mathrm{OPT}_r(G^*,k)\ \le\ O\!\bigl(\min\{r,\log n\}\,n^{1/\min\{r,\log n\}}\,\nu_k(G^*)\bigr).
$$

First, determine the exact minimax r-round competitive ratio against ν_k(G^*) for bounded intervention size k ≥ 1—closing the min{r, log n} factor for k = 1 and establishing tight (r, k, clique-size) trade-offs for k ≥ 2 under deterministic and randomized learners. Second, under finite-sample noisy observations and stochastic off-target interventions, establish matching upper and lower bounds on total sample complexity as a function of adaptive rounds r.

## What the evidence establishes

- **Shanmugam et al. · 30 Oct 2015** · [Section 1, p. 2, Section 3, Theorems 1–4, pp. 4–5, and Section 6, p. 8, p. 4](<https://arxiv.org/pdf/1511.00041v1#page=4>) — Establishes separating-system upper bounds and information-theoretic lower bounds for learning causal DAGs with bounded-size interventions |I| ≤ k.
- **Choo & Shiragur · 9 Jun 2023** · [Section 1, Theorems 1–3, p. 2, and Section 6, Conclusion, p. 12, p. 12](<https://arxiv.org/pdf/2306.05781v1#page=12>) — Introduces r-adaptivity for causal graph discovery, proving O(min{r, log n} · n^{1/min{r, log n}}) verification-competitive bounds for atomic interventions and highlighting tighter bounds and bounded-size extensions as open.
- **Choo et al. · 13 Feb 2024** · [Section 3, Theorems 2–3, p. 4, and Section 4, Theorems 6–8, p. 5, p. 5](<https://arxiv.org/pdf/2402.08229v1#page=5>) — Characterizes causal DAG verification and search under off-target interventions, showing Ω(n) deterministic competitive barriers and leaving probabilistic and finite-sample frontiers open.

Purely non-adaptive (r = 1) separating systems, fully adaptive (r = n) single-intervention algorithms, and infinite-sample noiseless oracles alone do not settle the general r-round bounded-size, off-target, or finite-sample frontier.

## Source

Davin Choo, Kirankumar Shiragur · [Adaptivity Complexity for Causal Graph Discovery](<https://arxiv.org/pdf/2306.05781v1#page=12>) · arXiv 2306.05781v1 · Section 1, Theorems 1–3, p. 2, and Section 6, Conclusion, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-691) · [All questions](../../../README.md)
