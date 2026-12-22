# How much do many optimal actions help when the data are uneven?

FRL-202 · Revision 2 · Open question · Posed Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-202.html)

Learning theory › Offline bandit learning · Uneven behavior sampling · Expected simple regret

Uniform logging gives a rate that improves with the number of optimal arms. The authors ask how this rate changes when the logged actions have different probabilities.

## Formulation

Consider a stochastic bandit with A ≥ 2 arms, means in [0,1] and exactly K strictly suboptimal arms, with 1 ≤ K ≤ A−1. The log consists of n ≥ 1 independent draws from a fixed full-support action distribution p and the reward of each drawn arm. A logged reward is its arm’s mean plus noise. The noises are independent of the actions and drawn independently from a common unknown centered 1-sub-Gaussian law. The learner knows p and K and recommends one arm â, possibly at random. Its loss is μ*−μâ, where μ* is the largest mean.

$$
R_{n,K}(p)=\inf_{\mathcal A}\sup_{\nu:\,|\{a:\mu_a<\mu^*\}|=K}\mathbb E_{\nu,p}[\mu^*-\mu_{\widehat a(\mathcal D;p,K)}]
$$

What is this minimax risk up to logarithmic factors as a function of n, K and the entire logging distribution p? The supremum ranges over the bandit instances in the setup. Expectation includes the log and the learner’s randomization. Full support, knowledge of p and K, and an explicit common arm-independent noise law specify the editorial formulation.

## What the evidence establishes

- **Ji et al. · 26 Oct 2026** · [Theorem B.2 and Remark B.3, p. 17](<https://arxiv.org/pdf/2605.02141v2#page=17>) — For uniform logging, empirical best-arm selection attains an expected gap of order K/√(An) up to logarithms when A ≥ 3 and n ≥ 8A log(A²n). Theorem B.1 on p. 16 gives a matching lower bound up to logarithms for large n. The ICML 2026 DEMO workshop paper also poses the nonuniform question in Remark C.3.
- **Sentenac et al. · 7 Dec 2026** · [Theorem 2 and Theorem 3 on p. 16, p. 15](<https://arxiv.org/pdf/2502.08259v3#page=15>) — The minimax rate for historical data with prescribed per-arm counts includes the case of one recommendation. Its worst case ranges over bandits with unrestricted numbers of optimal arms.
- **Rashidinejad et al. · Dec 2021** · [Theorems 1–2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2021/file/60ce36723c17bbac504f2ef4c8a46995-Paper.pdf#page=5>) — A general offline-bandit benchmark measures coverage by the probability of sampling an optimal arm and varies the logger subject to a scalar coverage constraint.
- **Ji et al. · 1 Oct 2026** · [Theorems 5.1–5.2 and the minimax rate that follows, p. 6](<https://arxiv.org/pdf/2609.38659v2#page=6>) — The same authors characterize expected cumulative regret with multiple optimal arms when the learner chooses which arms to sample online.

The learner receives a fixed log and incurs the expected loss of one recommendation.

## Source

Kaixuan Ji, Qiwei Di, Heyang Zhao, Qingyue Zhao, Quanquan Gu · [On the Optimal Sample Complexity of Offline Multi-Armed Bandits with KL Regularization](<https://arxiv.org/pdf/2605.02141v2#page=17>) · arXiv 2605.02141v2 · Appendix B.3, Remark B.3, p. 17.

[Original formulation · ICML 2026 DEMO workshop, Remark C.3, p. 14](<https://openreview.net/pdf?id=IdpMWLxg1e#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-202) · [All questions](../../../README.md)
