# Does satisficing Thompson sampling attain square-root regret?

FRL-144 · Revision 1 · Conjecture · Posed 7 Jan 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-144.html)

Exploration › Time-sensitive exploration · Infinite Bernoulli bandit · Bayesian cumulative regret

With infinitely many Bernoulli arms, an agent can aim for the first arm whose mean exceeds a threshold. Does posterior sampling for that target attain the best possible order of regret?

## Formulation

Start with no observations and countably many arms labeled by the positive integers. Their means are independent Uniform[0,1] draws. At each round the learner observes only one fresh Bernoulli reward Xₜ from its chosen arm, conditionally independent of past rewards given the means and current choice. The learner knows the prior and the integer horizon T≥9. It sets D=3/√T once. At each round it draws a candidate mean independently from the current posterior of each previously tried arm and pulls the earliest-tried arm with a draw at least 1−D. If none qualifies, it pulls the lowest-numbered untried arm. The supremum of the true means is 1 almost surely.

$$
\mathbb E\!\left[\sum_{t=1}^{T}(1-X_t)\right]=\Theta(\sqrt T)
$$

Does this specific policy attain square-root Bayesian cumulative regret as the known, undiscounted horizon T grows? The expectation averages over arm means, observed rewards and posterior draws. The lower bound already holds for all policies, so the unresolved claim is the upper bound for this rule and tolerance.

## What the evidence establishes

- **Russo & Roy · 14 Mar 2022** · [Theorem 4 and the uniform-prior calculation in §7.5 on pp. 14–15, p. 14](<https://web.stanford.edu/~bvr/pubs/satisficingMOOR.pdf#page=14>) — The discounted bound, tuned for the uniform prior with tolerance of the order of the cube root of one minus the discount, gives a two-thirds power of the effective horizon up to logarithms.
- **Bonald & Proutière · Dec 2013** · [Proposition 1 and Theorem 1 on pp. 4–5, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2013/file/fc2c7c47b918d0c2d792a719dfb602ef-Paper.pdf#page=4>) — A policy that screens arms by two successive targets attains square-root cumulative regret with the same prior, Bernoulli feedback and known horizon. Every policy in this model has a matching lower bound in order.
- **Chan & Hu · Jul 2022** · [Theorem 1 and §4 on p. 6, p. 9](<https://www3.stat.sinica.edu.tw/statistica/oldpdf/A32n322.pdf#page=9>) — A confidence-bound target policy can also attain the optimal asymptotic order in the uniform Bernoulli case. Its rule continues or permanently discards the current arm based on a confidence bound.

If each pull reveals the arm’s exact mean, the discounted analogue already has a square-root bound.

## Source

Daniel Russo, Benjamin Van Roy · [Satisficing in Time-Sensitive Bandit Learning](<https://web.stanford.edu/~bvr/pubs/satisficingMOOR.pdf#page=15>) · Mathematics of Operations Research · Articles in Advance 2022 · Section 7.5, Figure 2(b), with the policy in Section 7.1 on pp. 12–13, p. 15.

[Original conjecture · arXiv 1803.02855v2, §7.5, p. 17](<https://arxiv.org/pdf/1803.02855v2#page=17>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-144) · [All questions](../../../README.md)
