# Does covering an optimal policy reduce the price of Bellman error?

FRL-018 · Revision 1 · Open question · Posed 17 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-018.html)

Learning theory › Offline reinforcement learning · Linear features · Value loss

A small error in representing a Bellman backup can cause a much larger loss offline. Does the same penalty persist when the data cover an optimal policy?

## Formulation

In a finite-horizon MDP with a fixed start, the learner knows bounded linear features and receives n logged transitions under Assumptions 2.1–2.3. Rewards are exactly linear. Each greedy Bellman backup of an admissible linear function can be uniformly approximated within ε_BE/2 in the next required class. Write d for the feature dimension and B for the parameter bound in Assumption 2.2. Let Σₕ be the sum of feature outer products logged at stage h. Suppose the following parameter is bounded for a true optimal policy.

$$
C_{D,\pi^\star}=\sum_{h=1}^H\left\|\mathbb E^{\pi^\star}\phi_h(X_h,A_h)\right\|_{n\Sigma_h^{-1}}
$$

For a singular Σₕ, this entry interprets the inverse norm using the pseudoinverse on its range and infinity outside it. Can a polynomial-time learner achieve loss linear in ε_BE in addition to the sampling error? Or is a square-root loss unavoidable even with this optimal comparator? Track the feature dimension, horizon, coverage and confidence as well as n.

## What the evidence establishes

- **Golowich & Moitra · Aug 2024** · [Definition 2.2 and Theorem 3.1, p. 7](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_38.pdf#page=7>) — When ε_BE ≤ c₀(BH)⁻² d⁻³, the efficient upper bound includes a term of order √ε_BE up to logarithmic and structural factors, a sampling term of order 1/√n and numerical error.
- **Golowich & Moitra · Aug 2024** · [Theorem 4.1, p. 10](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_38.pdf#page=10>) — The expected lower bound matches the square-root dependence with dimension and horizon two and four actions. Its covered comparator can be suboptimal.

The norm applies to an expected feature vector. Taking the expectation of the norm strengthens the requirement. The displayed covariance comes from Definition 2.2. The algorithm on p. 9 separately adds ridge regularization.

## Source

Noah Golowich, Ankur Moitra · [The Role of Inherent Bellman Error in Offline Reinforcement Learning with Linear Function Approximation](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_38.pdf#page=4>) · Reinforcement Learning Journal 1 · After Remark 1.1, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-018) · [All questions](../../../README.md)
