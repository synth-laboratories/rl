# What is the exact optimal competitive ratio of online bipartite matching with arbitrary stochastic rewards?

FRL-672 · Revision 1 · Open question · Adapted from the formulation of 5 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-672.html)

Planning › Online resource allocation · Stochastic-reward bipartite matching · Optimal competitive ratio

Perturbed Greedy finally broke the 0.5 barrier for online bipartite matching with arbitrary heterogeneous success probabilities against an adaptive offline benchmark, reaching 0.591 unweighted and 0.531 vertex-weighted. What are the exact optimal competitive ratios up to the 0.621 upper bound?

## Formulation

A set L of offline vertices with nonnegative weights w_i (w_i = 1 in the unweighted case) is known upfront, while online vertices j in R arrive sequentially. Upon arrival of j, its incident edges (i, j) and arbitrary success probabilities p_{ij} in [0, 1] are revealed. An online randomized algorithm irrevocably probes at most one currently unmatched neighbor i; the match succeeds independently with probability p_{ij} (consuming i for reward w_i) and fails otherwise (leaving i available). Performance is the worst-case competitive ratio against the optimal adaptive offline algorithm knowing all edges and probabilities in advance.

$$
0.591 \le \Gamma^*_{\mathrm{unw}} \le 0.621,\qquad 0.531 \le \Gamma^*_{\mathrm{vw}} \le 0.621.
$$

Determine the exact optimal randomized competitive ratios Γ^*_unw and Γ^*_vw for online bipartite matching with arbitrary stochastic rewards against the adaptive offline benchmark (and against the non-adaptive benchmark), and determine whether vertex weights strictly lower the optimal ratio relative to the unweighted case.

## What the evidence establishes

- **Huang & Zhang · 5 Feb 2020** · [Section 1, pp. 1–3, p. 3](<https://arxiv.org/pdf/2002.01802v1#page=3>) — Introduces the Configuration LP online primal-dual framework for stochastic rewards, surpassing 0.5 for vanishing probabilities while highlighting arbitrary unequal probabilities as open.
- **Huang et al. · 19 Sept 2023** · [Abstract, p. 1, and Section 1, pp. 2–4, p. 2](<https://arxiv.org/pdf/2309.10289v1#page=2>) — Refines Configuration LP analyses for vanishing and equal-probability regimes while leaving arbitrary heterogeneous probabilities against adaptive offline open.
- **Udwani · 2 Nov 2026** · [Abstract, p. 1, Main Result, p. 4, and Section 6, Open Problems, pp. 28–29, p. 4](<https://arxiv.org/pdf/2611.03598v1#page=4>) — Proves Perturbed Greedy beats 0.5 for arbitrary edge probabilities against adaptive offline, achieving 0.591 unweighted and 0.531 vertex-weighted while leaving exact optimal guarantees open.

Algorithms restricted to vanishing probabilities p_{ij} → 0, uniform equal probabilities, or non-adaptive offline benchmarks do not settle the general arbitrary-probability adaptive-benchmark competitive ratio.

## Source

Zhiyi Huang, Qiankun Zhang · [Online Primal Dual Meets Online Matching with Stochastic Rewards: Configuration LP to the Rescue](<https://arxiv.org/pdf/2002.01802v1#page=3>) · arXiv 2002.01802v1 · Section 1, Open problem, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-672) · [All questions](../../../README.md)
