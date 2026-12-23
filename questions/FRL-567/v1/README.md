# Can censored budget allocation attain logarithmic regret?

FRL-567 · Revision 1 · Open question · Adapted from the formulation of 5 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-567.html)

Learning theory › Stochastic bandits · Censored resource allocation · Expected regret

A learner splits a fixed budget across tasks, but observes a task’s reward only when it completes. When completion probabilities have diminishing returns, can expected regret grow with a single logarithm of time?

## Formulation

Fix K≥2 and known exponents a₁,…,a_K in (0,1). In round t the learner allocates one unit of budget as Xₜ in Δ_K={x∈[0,1]^K: Σ_k x_k=1}. Conditional on this allocation and the past, task k completes independently with probability Xₜ,ₖ raised to a_k. The fresh randomness generating completions is independent of the reward vectors Gₜ in [0,1]^K. Reward vectors are independent across rounds. Each coordinate has a fixed marginal distribution and an unknown strictly positive mean μ_k, with dependence across coordinates allowed. The learner receives the sum of the rewards of completed tasks. For feedback it sees the complete vector of completion indicators and the individually labeled reward of each completed task. Write Φ_μ(x)=Σ_k μ_k x_k^{a_k} for the expected reward from allocation x.

$$
R_T = T\max_{x\in\Delta_K}\Phi_\mu(x)-\sum_{t=1}^T \mathbb E[\Phi_\mu(X_t)] \ \le \ C(K,a_1,\ldots,a_K,\min_k\mu_k)\log T.
$$

Does one learning rule, given K, the exponents and T, achieve the bound for every T≥2 and every admissible law? The constant must be uniform for a fixed K, exponent tuple and minimum mean. The learner receives no lower bound on the means. This asks for a single logarithm in the problem of Remark 2, allowing changes to the algorithm.

## What the evidence establishes

- **Bachoc et al. · 5 Nov 2026** · [Assumption 1 and Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/2508.05844v3#page=6>) — Algorithm 2 attains expected regret of order (log T)² for this power-curve model, with a constant depending on K, the extreme exponents and the smallest reward mean.
- **Bachoc et al. · 5 Nov 2026** · [Theorem 2, p. 8, p. 8](<https://arxiv.org/pdf/2508.05844v3#page=8>) — With only the total reward as feedback, even two tasks with square-root completion curves can incur square-root regret. The lower bound concerns the weaker observation model.
- **Montanari et al. · 20 Nov 2026** · [Theorem 4.6, p. 7, p. 7](<https://arxiv.org/pdf/2602.06565v3#page=7>) — A concurrent parametric threshold model attains a squared-logarithm fast rate under global smoothness, curvature, and a supplied interiority bound. Its assumptions omit the singular power curves here.

Completion probabilities are known and use the power curves in Assumption 1. Rewards are revealed separately for completed tasks immediately after the round. Any measurable learning rule is allowed. The target is a single logarithm in expected regret, with no extra logarithmic factors hidden.

## Source

François Bachoc, Nicolò Cesa-Bianchi, Tommaso Cesari, Roberto Colomboni · [Online Budget Allocation with Censored Semi-Bandit Feedback](<https://arxiv.org/pdf/2508.05844v3#page=7>) · arXiv 2508.05844v3 · NeurIPS 2026 · Section 2, Remark 2, PDF and printed p. 7. Section 1.1, pp. 2–3, specifies the feedback and regret. Assumption 1 and Theorem 1, p. 6, give the power-curve regime and the squared-logarithm bound., p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-567) · [All questions](../../../README.md)
