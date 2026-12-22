# Can a regret-optimal bandit commit at the sharper logarithmic rate?

FRL-339 · Revision 1 · Open question · Posed 1 Sept 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-339.html)

Exploration › Regret and identification · Unknown-gap Gaussian bandits · Commitment rounds

A bandit may collect rewards while learning which action to use permanently. How quickly can it commit while preserving a sharp regret guarantee and a small probability of choosing the wrong arm?

## Formulation

Take a bandit with two independent unit-variance Gaussian reward streams of fixed unknown unequal means μ_1 and μ_2 in [0,1]. The learner knows the total number T of rounds but has no given lower bound on the gap Δ=|μ_1−μ_2|. At each round it observes only the reward of the chosen arm. At a data-dependent stopping time τ_T≤T it irrevocably recommends an arm using information available up to that time and plays it for every remaining round. Write R_μ(T) for the expected cumulative regret over all T rounds. Require one algorithm family for which the probability of recommending the inferior arm is O_μ(1/T) and the absolute difference |R_μ(T)−2 log(T)/Δ| is O_μ(√log T) at every fixed unequal pair of means.

$$
\mathbb E_\mu[\tau_T]=O_\mu\!\left((\log T)^{3/2}\right)
$$

Can one horizon-aware algorithm family also attain this bound at every fixed unequal pair of means? All three rates are pointwise in the means, including the confidence rate. The implicit constants and starting horizons may depend on the fixed means. The absolute regret correction is the definition in Section 4.3.

## What the evidence establishes

- **Zhang & Ying · Dec 2023** · [Corollary 2, p. 7, and Theorem 3, p. 8, p. 7](<https://papers.neurips.cc/paper_files/paper/2023/file/35fdecdf8861bc15110d48fbec3193cf-Paper-Conference.pdf#page=7>) — The unknown-gap EOCP variant has expected commitment time of order (log T)², error probability of order 1/T and a one-sided square-root-log regret correction. The authors give a lower bound of order (log T)^(3/2) on adaptive commitment time for the specified absolute square-root-log regret violation.
- **Yang et al. · May 2026** · [Theorem 7, following Theorem 5 on PDF page 7, p. 10](<https://www.jmlr.org/papers/volume27/24-1612/24-1612.pdf#page=10>) — A fixed-confidence method attains the optimal leading regret coefficient before stopping, with sample complexity smaller than log(1/δ) times (log log(1/δ))². It provides first-order asymptotics without the specified square-root-log correction.
- **Qin & Russo · 30 Jul 2024** · [Proposition 2, following Lemma 3 on PDF page 23, p. 24](<https://arxiv.org/pdf/2402.10592v2#page=24>) — A normalized asymptotic frontier describes the tradeoff between regret and experiment length in Gaussian bandits with fixed allocation parameters. Its minimal-regret endpoint has diverging normalized length.

A known positive lower bound on the gap, or a first-order regret guarantee without a square-root-log correction, changes the commitment-rate question.

## Source

Qining Zhang, Lei Ying · [Fast and Regret Optimal Best Arm Identification: Fundamental Limits and Low-Complexity Algorithms](<https://papers.neurips.cc/paper_files/paper/2023/file/35fdecdf8861bc15110d48fbec3193cf-Paper-Conference.pdf#page=8>) · NeurIPS 2023 · Section 4.3, Sample Optimality, p. 8.

[Original rate gap · September 2023 preprint, p. 8](<https://arxiv.org/pdf/2309.00591v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-339) · [All questions](../../../README.md)
