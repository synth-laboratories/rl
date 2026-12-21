# How does capping the replay buffer change Q-learning’s convergence rate?

FRL-193 · Revision 1 · Open question · Posed 8 Dec 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-193.html)

Learning theory › Q-learning with replay · Tabular discounted control · Updates to sup-norm accuracy

A learner can save memory by discarding its oldest experiences. How does that change the rate at which Q-learning approaches the correct action values?

## Formulation

Use a continuing finite MDP, discount γ in (0,1), rewards bounded in magnitude by R, and a fixed finite initial Q-table. Each fresh transition induces an asynchronous Bellman-max Q-update and enters the replay buffer. After every K fresh steps, perform M extra updates, drawing each transition uniformly with replacement from the current buffer. Every update uses the current table and the reciprocal of the visited pair’s count, including that update and all its earlier replay updates. Assume every state-action pair is visited within each window of C fresh steps almost surely. Fix integer capacity B and evict the oldest transition when the buffer fills.

$$
\Pr\!\left(\forall t\ge T:\ \|Q_t-Q^*\|_\infty\le\varepsilon\right)\ge1-\delta.
$$

For positive accuracy ε and failure probability δ in (0,1), how does the least sufficient deterministic T depend on B, K and M uniformly over the stated MDPs and exploration processes? If there is no finite T in some regimes, when does the guarantee hold? Here t counts every update. The fixed FIFO rule specifies one case of the authors’ capacity question, and the probability criterion is their Corollary 1 benchmark.

## What the evidence establishes

- **Szlak & Shamir · 8 Dec 2021** · [Corollary 1 and the following discussion, p. 5](<https://arxiv.org/pdf/2112.04213v1#page=5>) — With a growing history and the paper’s covering condition, inverse-count asynchronous Q-learning keeps every sufficiently late iterate within a prescribed sup-norm error with high probability.
- **Lim & Lee · 15 Apr 2025** · [Theorem 3.6 on pp. 10–11 and Remark 3.7, p. 10](<https://arxiv.org/pdf/2306.09746v2#page=10>) — With a fixed policy, stationary initialization and constant steps, the tabular TD prediction bound has root-mean-square replay terms of order L⁻¹/⁴ + N⁻¹/⁴ at fixed chain parameters.
- **Shashua et al. · Jul 2022** · [Section 3 and Theorems 2–3 on p. 7, p. 3](<https://proceedings.mlr.press/v162/di-castro22a/di-castro22a.pdf#page=3>) — A fixed rolling buffer and its sampled indices admit a Markov state representation. The resulting actor–critic analysis gives asymptotic guarantees under its stationarity and approximation conditions.
- **Szlak & Shamir · 8 Dec 2021** · [Theorem 1, p. 8](<https://arxiv.org/pdf/2112.04229v1#page=8>) — The same authors give almost-sure convergence to a replay-weighted Bellman fixed point when the effective sampling probabilities converge and the steps satisfy stochastic approximation conditions.

The buffer keeps updating during ordinary environmental interaction. Freezing the buffer would instead define a static-data problem.

## Source

Liran Szlak, Ohad Shamir · [Convergence Results For Q-Learning With Experience Replay](<https://arxiv.org/pdf/2112.04213v1#page=11>) · arXiv 2112.04213v1 · Section 6, Discussion, pp. 11–12, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-193) · [All questions](../../../README.md)
