# How much regret does learning each user’s favorite cost in dueling bandits?

FRL-552 · Revision 1 · Open question · Adapted from the formulation of 5 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-552.html)

Learning theory › Dueling bandits · Stationary labeled multi-user comparisons · Expected cumulative product-welfare regret

A single duel can elicit comparisons from every user. Can a learner use those comparisons to find each user’s reference arm and maximize welfare without paying the full cost of two separate learning problems?

## Formulation

There are K arms and D users. Each user d has an unknown stationary comparison matrix P_d with P_d(i,j)+P_d(j,i)=1 and P_d(i,i)=1/2. User d has a unique Condorcet winner a*_d. From previous comparisons a learner chooses two distributions π_t and π′_t on the arms, draws one arm independently from each, and receives one labeled Bernoulli comparison per user for the chosen pair. The bits are sampled independently across users conditional on the pair, with fresh comparison noise each round. Define s_d(i)=2P_d(i,a*_d) and let W(π) be the product across users of their expected scores under π. The learner starts without the identities of the winners.

$$
R_T=\sum_{t=1}^T\left[\max_\pi W(\pi)-\tfrac12(W(\pi_t)+W(\pi_t^\prime))\right],\quad\Delta=\min_{d,i\ne j}|P_d(i,j)-1/2|
$$

Given K ≥ 2, D ≥ 1, T and a promised gap floor Δ₀ in (0,1/2], what is the minimax expected regret up to logarithmic factors in K, D, T and 1/Δ₀? Minimize over algorithms and take the worst case over preference matrices with Δ ≥ Δ₀. The learner knows the floor and these dimensions but neither the gaps nor the winners. Is a separate cost of order KD/Δ₀² necessary in the regimes where it dominates the other learning terms and stays below the trivial bound T?

## What the evidence establishes

- **Ahmed & Ghasemi · 5 Sept 2026** · [Theorem 4.1 and Appendix A.1, p. 5](<https://arxiv.org/pdf/2605.01961v3#page=5>) — For even K and D at least four, the lower bound scales as T to the two-thirds power times the cube root of min(K,D). Its class has no prescribed gap floor and allows arbitrarily small margins. It leaves the price of identifying winners at a fixed floor open.
- **Ahmed & Ghasemi · 5 Sept 2026** · [Theorems 4.2 and 4.3, pp. 7–8, p. 7](<https://arxiv.org/pdf/2605.01961v3#page=7>) — Identifying the winners first and exploring the relevant comparisons afterwards gives an upper bound with leading terms Õ(K D/Δ² + D^{2/3} K^{1/3}|A*|^{1/3} T^{2/3}), where A* is the set of distinct user winners. The full bounds include tuning and optimization terms.
- **Hossain et al. · Dec 2021** · [Theorem 3, p. 7](<https://papers.nips.cc/paper_files/paper/2021/file/c96ebeee051996333b6d70b2da6191b0-Paper.pdf#page=7>) — The stochastic fair bandit also optimizes a product over users and obtains regret bounds by observing each user’s direct reward for the selected arm. Its protocol supplies the utility samples without having to learn reference arms.
- **Zhang et al. · Dec 2024** · [Theorems 3.1–3.2, pp. 5–6, p. 5](<https://papers.neurips.cc/paper_files/paper/2024/file/6a183ab792c56627d4c9dc45c1f5a616-Paper-Conference.pdf#page=5>) — For direct vector rewards and geometric-mean welfare, the stochastic bandit guarantees and lower bound depend on a different normalization and information structure.

This version specifies a worst-case comparison at a promised gap for all distinct pairs, using product welfare. Taking its geometric mean changes the regret. Ahmed and Ghasemi’s later Borda formulation scores an arm against a range of alternatives and removes the need to identify a separate reference arm for each user.

## Source

Maheed H. Ahmed, Mahsa Ghasemi · [Multi-User Dueling Bandits: A Fair Approach using Nash Social Welfare](<https://arxiv.org/pdf/2605.01961v3#page=9>) · arXiv 2605.01961v3 · Section 4.3, Regret Bound Gap, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-552) · [All questions](../../../README.md)
