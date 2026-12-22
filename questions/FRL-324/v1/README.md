# Can bandits with switching costs retain the optimal stochastic gap dependence?

FRL-324 · Revision 1 · Open question · Posed 7 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-324.html)

Exploration › Costly exploration · Independent and adversarial bandits · Regret with action switches

Batching exploration can reduce the cost of changing actions under independent losses. Can one learner exploit this setting while remaining robust to arbitrary loss sequences?

## Formulation

There are K arms, with 2 ≤ K and K smaller than the known horizon T. At each round t the learner chooses I_t and observes only ℓ_t(I_t), for a loss vector ℓ_t in [0,1]^K. Each change of arm after the first round costs one. Let S_T be the switch count and C_T=E[Σ_t ℓ_t(I_t)+S_T]−min_i Σ_t E[ℓ_t(i)]. In the adversarial regime a deterministic loss table is fixed before play. In the stochastic regime the vectors are independent and identically distributed from an unknown joint law on [0,1]^K with a unique best mean-loss arm i* and positive gaps Δ_i=E[ℓ_t(i)−ℓ_t(i*)] for i ≠ i*. The same algorithm receives no advance information about the regime or the gaps.

$$
C_T^{\rm adv}=\widetilde O(K^{1/3}T^{2/3}),\qquad C_T^{\rm iid}=\widetilde O\!\left(\sum_{i\ne i^*}\Delta_i^{-1}\right)
$$

Can one algorithm satisfy both expected cost-regret bounds uniformly over K, T and eligible loss laws? The authors ask for the best simultaneous rate and highlight the stochastic-only inverse-gap expression as a benchmark. We fix unit switch cost and a free initial choice, and allow logarithmic factors in K and T.

## What the evidence establishes

- **Rouyer et al. · Jul 2021** · [Theorem 1 and discussion on p. 8, p. 3](<https://proceedings.mlr.press/v139/rouyer21a/rouyer21a.pdf#page=3>) — The first simultaneous switching-cost algorithm preserves the adversarial rate but incurs a polynomial horizon factor in its constrained gap-dependent bound.
- **Esfandiari et al. · May 2021** · [Theorem 1 and Algorithm 1, p. 4](<https://cdn.aaai.org/ojs/16901/16901-13-20395-1-2-20210518.pdf#page=4>) — With independent and identically distributed losses, batched successive elimination attains the ordinary inverse-gap loss bound with logarithmically many batches. Observations from each arm can be collected consecutively within a batch.
- **Amir et al. · Dec 2022** · [Theorem 1, Theorem 2 on p. 4, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2022/file/6590cb829f5ffef50050f3e5845fbb4c-Paper-Conference.pdf#page=3>) — With unit switching cost, the simultaneous bound for general K has an extra inverse minimum-gap factor multiplying the usual inverse-gap sum, and is capped by the adversarial rate. For two arms this is inverse-square in the gap up to logarithms. The matching two-arm lower bound assumes an adversarial bound without extra logarithmic factors and uses the more general temporally correlated constrained regime.
- **Gan · 22 Nov 2026** · [Theorem 1, p. 2](<https://arxiv.org/pdf/2611.29438v1#page=2>) — A November 2026 AI-assisted preprint claims an improved adversarial minimax rate of order K to the one-third times (T divided by log(2+T/K)) to the two-thirds, capped by T, under unit switching cost and an arbitrary fixed loss table.

Allowing dependence across rounds while maintaining expected gaps changes the stochastic side to the constrained regime, where temporally correlated lower-bound constructions are available.

## Source

Idan Amir, Guy Azov, Tomer Koren, Roi Livni · [Better Best of Both Worlds Bounds for Bandits with Switching Costs](<https://proceedings.neurips.cc/paper_files/paper/2022/file/6590cb829f5ffef50050f3e5845fbb4c-Paper-Conference.pdf#page=9>) · NeurIPS 2022 · Section 6, Open Question 3 and following stochastic benchmark, p. 9.

[Original sharper-gap question · June 2022 preprint, p. 13](<https://arxiv.org/pdf/2206.03098v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-324) · [All questions](../../../README.md)
