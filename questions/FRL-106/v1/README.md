# Can efficient fine-tuning work with poorly conditioned features?

FRL-106 · Revision 1 · Open question · Posed 9 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-106.html)

Learning theory › Offline-to-online learning · Linear MDP · Online episodes and computation

A learner can save new trials by targeting gaps in its old data. Can it retain the same episode bound with polynomial computation even when some feature directions are hard to excite?

## Formulation

Consider an H-stage linear MDP with finite states and actions, a fixed start, known d-dimensional features of Euclidean norm at most one, and unknown linear transitions and reward means with the parameter bounds in Definition 3.1. Rewards lie in [0,1]. The learner receives a free stage-tagged log from this MDP. Given the logged past and current state, action and stage, each logged outcome follows its environment law. The learner can run fresh episodes from the same start. For each stage h, let Ωₕ be the covariances attainable by mixtures of Markov policies. Allow the largest minimum eigenvalue at a stage to be arbitrarily small or zero. For any ε and δ in (0,1/2), require an ε-optimal policy and the episode bound on a single event of probability at least 1−δ.

$$
N_{\mathrm{on}}\le\iota_0\sum_{h=1}^H T_{\mathrm{o2o}}^h(D_{\mathrm{off}},\varepsilon;\beta_0)+C_0\varepsilon^{-8/5}
$$

Use the fixed linear-softmax policy cover from Lemma A.14 of PEDEL, specified implicitly. The benchmark is the least online count for which one attainable covariance, scaled by that count and added to the logged covariance sum, covers each policy’s mean feature vector. The squared Mahalanobis norm must be at most the policy’s squared gap floored at ε², divided by β₀. Use the orders of β, the log factor ι₀ and the polynomial remainder coefficient in published Theorem 2 with inverse minimum eigenvalue omitted. As editorial conventions, use the inverse on the covariance range and charge infinite error outside it. Use polynomial arithmetic time in the explicit finite input, sample counts, 1/ε and log(1/δ).

## What the evidence establishes

- **Wagenmaker & Pacchiano · Jul 2023** · [Theorem 2, p. 6](<https://proceedings.mlr.press/v202/wagenmaker23a/wagenmaker23a.pdf#page=6>) — FTPEDEL attains the gap-weighted online episode bound with an additive learning-to-explore term. It enumerates a policy cover and its guarantee depends on the worst stage’s best minimum covariance eigenvalue.
- **Wagenmaker & Jamieson · 20 Jul 2023** · [Section 6, Conclusion, with the policy cover in Lemma A.14 on p. 26, p. 14](<https://arxiv.org/pdf/2207.02575v2#page=14>) — PEDEL gives an instance-dependent episode bound for online learning with an empty log. It also enumerates a policy class and explicitly leaves computational efficiency open.
- **Tan et al. · Dec 2024** · [Theorem 2 and Corollary 2, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d9251dc20346dffe9b6db86dcc6f8cc9-Paper-Conference.pdf#page=8>) — HYRULE gives a terminal-policy guarantee through online regret after a prescribed sample threshold. Its complexity depends on an optimal partition into feature domains.
- **Li & Zhang · 7 Oct 2026** · [Corollary 6.3, p. 12](<https://arxiv.org/pdf/2604.13966v2#page=12>) — Li and Zhang give a sample-efficient method when a supplied reference value function obeys a separable gap and its inaccuracies have bounded visitation probability.

The learner starts with logged transitions and receives fresh episodes from the environment where it will deploy its policy.

## Source

Andrew Wagenmaker, Aldo Pacchiano · [Leveraging Offline Data in Online Reinforcement Learning](<https://proceedings.mlr.press/v202/wagenmaker23a/wagenmaker23a.pdf#page=9>) · ICML 2023 · Section 6, Improving FTPEDEL, with Definitions 4.1–4.2 on p. 5, p. 9.

[Original formulation · November 2022 preprint, p. 16](<https://arxiv.org/pdf/2211.04974v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-106) · [All questions](../../../README.md)
