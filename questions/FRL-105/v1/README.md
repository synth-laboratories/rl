# What does it cost to preserve an offline recommendation score?

FRL-105 · Revision 1 · Open question · Posed 3 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-105.html)

Learning theory › Hybrid policy identification · Historical logs and fresh episodes · Expected online episodes

Historical episodes can guide a policy recommendation before the learner pays for any fresh data. How many new episodes are needed to certify a policy if several ways to preserve its offline score remain available?

## Formulation

Take a finite tabular H-stage MDP with known initial law, legal actions and deterministic rewards in [0,1]. The transition class is a product of known compact row polytopes with common known supports and a positive probability floor. The learner gets n independent full episodes from a known replayable policy, then collects fresh online episodes. It must stop almost surely and return a randomized Markov policy that is ε-optimal in expected return with probability at least 1−δ in every model, averaging over both data sources and learner randomness. Fix a true model θ with finite positive I and Assumption 3.1. Here I is the maximum, over recommendation policies, of the infimum of the one-episode logging KL from θ to models where the policy fails the ε tolerance.

$$
c_{\rm AF}=\inf_{\{\mathcal A_\delta\}\in\rm AF}\liminf_{\delta\downarrow0}\frac{\mathbb E_\theta[\tau_\delta]}{\sqrt L},\quad n=\lfloor L/I+\kappa\sqrt L\rfloor,\quad L=\log(1/\delta)
$$

Characterize the coefficient for a fixed instance, tolerance ε and offset κ with several residual directions and a set of first-order score-preserving shifts. A policy's offline score is the infimum of the realized log-likelihood ratio of the true model to alternatives where that policy is more than ε suboptimal. AF learners may use history-dependent exploration and revise the recommendation. The final score may fall short of the best score on the same log by only o(√L) in probability at θ. The learner gets n and the confidence target, with the same n used to define validity across models. It does not get θ, I or κ. The stopping time τδ counts paid episodes and can be zero. The first-order set contains feasible local shifts v of the unique population maximizer minimizing maxⱼ(zⱼ−gⱼᵀv), where z is the Gaussian limit of the signed log deficits and gⱼ is the evidence gradient for active alternative j.

## What the evidence establishes

- **Wang et al. · 3 Dec 2026** · [Theorem 4.1, p. 5](<https://arxiv.org/pdf/2612.05912v1#page=5>) — The joint coefficient has an exact formula. The score-preserving coefficient has general bounds and an exact formula under the theorem's single-residual condition.
- **Agrawal et al. · 15 Jun 2023** · [Theorem 2.1 and Theorem 3.3 on p. 9, p. 4](<https://arxiv.org/pdf/2306.09048v1#page=4>) — For a unique best arm with historical pulls, a KL allocation yields an online sample lower bound that is matched asymptotically in the stated budget regimes.
- **Kone & Jamieson · 30 Aug 2026** · [Theorem 4 and Lemma 5, p. 7](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kone26a/kone26a.pdf#page=7>) — Posterior sampling attains the leading log(1/δ) coefficient for exact policy identification in a purely online episodic MDP under the stated stopping conditions.
- **Liu & Song · 5 Mar 2026** · [Theorem 2, p. 13](<https://arxiv.org/pdf/2603.04685v1#page=13>) — With independent testing streams and simultaneous stopping, the expected sample size has a square-root logarithmic correction in a multiple-bottleneck regime.

Freezing the empirical offline maximizer before exploration is a stronger constraint than preserving its score asymptotically.

## Source

Kaixiang Wang, Zhaojiacheng Zhou, Junjie Li, Jiong Lou, Jie Li · [The Price of Decoupling Recommendation and Exploration in Hybrid Policy Identification](<https://arxiv.org/pdf/2612.05912v1#page=41>) · arXiv 2612.05912v1 · Appendix J.1, Asymptotic Regime and Offline Scaling, p. 41.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-105) · [All questions](../../../README.md)
