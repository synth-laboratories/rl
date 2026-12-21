# Can Q-learning certify when to refresh its frozen target?

FRL-174 · Revision 1 · Open question · Posed 16 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-174.html)

Optimization › Adaptive target updates · Tabular Markov data · Bellman fit error

Tabular Q-learning with a frozen target can spend many updates fitting one Bellman backup. A trustworthy stopping test would let the data determine when that fit is accurate enough to copy into the target.

## Formulation

Use a finite discounted MDP with bounded rewards and discount γ in (0,1). At the start of cycle n, freeze Q_n and initialize a second table from it. On one Markov trajectory, each inner step moves the visited coordinate toward the reward plus γ times the next state’s maximum in Q_n. Use a uniformly ε-soft behavior policy, possibly varying with time, and positive-probability paths of uniformly bounded length between state–action pairs, as in Assumption 5. Algorithm 3 compares a threshold with the mean absolute magnitude of the per-pair averages of signed TD errors recorded before each update. It refreshes at a cap even when the test never fires. Let τ_n be the time at which a calibrated test certifies accuracy, with τ_n infinite if it never does.

$$
\Pr\!\left(\tau_n\le B_n,\ \|Q_{n,\tau_n}-T^*Q_n\|_\infty\le\varepsilon_n\mid\mathcal F_{n,0}\right)\ge1-\delta_n
$$

Can the running-residual trigger be calibrated to certify the current Bellman fit within a quantitative transition budget B_n? The display gives an editorial one-cycle formulation of the authors’ request for guarantees on the estimate and stopping rule. It conditions on the history at the start of the cycle. A refresh at the cap counts as a certificate only if the test certifies it.

## What the evidence establishes

- **Weissmann et al. · Jul 2026** · [Appendix D.2, Algorithm 3, p. 25](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/weissmann26a/weissmann26a.pdf#page=25>) — The conference paper describes a trigger based on per-pair averages of signed TD errors recorded at changing iterates. Its cap forces a refresh even when its test has yet to fire.
- **Wille et al. · 16 Dec 2026** · [Proposition 3, p. 10](<https://arxiv.org/pdf/2612.27450v1#page=10>) — The expected outer error has a discount contraction term plus the conditional expected inner error at refresh. Summable inner errors are sufficient for almost-sure convergence.
- **Wille et al. · 16 Dec 2026** · [Theorem 14, p. 18](<https://arxiv.org/pdf/2612.27450v1#page=18>) — A predetermined schedule with progressively longer cycles removes an accuracy-dependent logarithmic factor relative to the optimized fixed-period bound.
- **Lee & He · Jun 2020** · [Propositions 1–2 and Theorem 3, p. 5](<https://proceedings.mlr.press/v120/lee20a/lee20a.pdf#page=5>) — Periodic Q-learning gave an expected sup-norm guarantee with a prescribed, common number of stochastic-gradient steps between refreshes and independent asynchronous sampling.

The certificate would use the within-cycle running residuals. A scheduled refresh or a separate estimator of the frozen Bellman target poses a different question.

## Source

Benedikt Wille, Simon Weissmann, Tilman Aach, Sebastian Kassing, Leif Döring · [On Target Update Schedules in Q-learning Under Independent and Markovian Sampling](<https://arxiv.org/pdf/2612.27450v1#page=22>) · arXiv 2612.27450v1 · Section 6, direction (iv), p. 22.

[Original accuracy trigger and Algorithm 3 · February 2026 preprint, pp. 31–32](<https://arxiv.org/pdf/2602.03911v1#page=31>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-174) · [All questions](../../../README.md)
