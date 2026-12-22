# How does minimax regret depend on the number of structured arms?

FRL-330 · Revision 1 · Open question · Posed Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-330.html)

Exploration › Minimax linear bandits · Fixed adversarial linear bandits · Expected cumulative regret

A set of K linear bandit arms can share information through d unknown loss coordinates. What is the sharp cost of this structure when the action set size lies between d and 2 to the power d?

## Formulation

Let d≥2 and let K be an integer with d≤K≤2ᵈ. A learner knows the fixed set X of K distinct action vectors spanning ℝᵈ. At each of T rounds the environment selects θ_t in ℝᵈ before the learner chooses x_t in X, with |x·θ_t|≤1 for all x in X. The only feedback is a scalar in [−1,1] with conditional mean x_t·θ_t given the past, loss vector and selected action, also allowing exact scalar losses. The environment may depend on the past. Regret is the maximum over fixed x in X of the expected sum of (x_t−x)·θ_t. Let ℛ(d,K,T) be the supremum over such sets of the minimax regret, with the infimum over policies knowing X and T and the supremum over these loss environments.

$$
\liminf_{T\to\infty}\frac{\mathcal R(d,K,T)}{\sqrt T}\ge c\sqrt{d\max\{1,\log(K/d)\}}
$$

Does this lower bound hold for a positive universal c and all d and K in the stated range? Corollary 1 gives the corresponding asymptotic upper bound for one fixed context. The large-horizon minimax convention and distinct full-rank action vectors specify the authors’ question and isolate its dependence on d and K. Losses may be randomized within the stated bounded observation model.

## What the evidence establishes

- **Ito · Dec 2024** · [Corollary 1, first bound, p. 7](<https://papers.neurips.cc/paper_files/paper/2024/file/7169e48889a07662f4168e3911c4a69e-Paper-Conference.pdf#page=7>) — With a singleton context, Corollary 1 gives O(√(dT log₊(K/d)) + λ₀ T^((1−β)/2)), where log₊(x)=max(1,log x), β is of order 1/log₊(K/d) and λ₀ is bounded by d.
- **Ito · Dec 2024** · [Theorem 4 and Corollary 2, p. 10](<https://papers.neurips.cc/paper_files/paper/2024/file/7169e48889a07662f4168e3911c4a69e-Paper-Conference.pdf#page=10>) — A matching contextual lower bound in the parameter range K≤2ᵈ≤KS uses S independently presented contexts. At S=1 the range forces K=2ᵈ.
- **Bubeck et al. · Jun 2012** · [Theorem 4, p. 6](<https://proceedings.mlr.press/v23/bubeck12a/bubeck12a.pdf#page=6>) — Exponential weights with exploration from John's ellipsoid gives regret of order the square root of dT log K for finite fixed action sets with exact bounded losses.
- **Dani et al. · Dec 2007** · [Theorem 4.3, p. 8](<https://papers.neurips.cc/paper_files/paper/2007/file/bf62768ca46b6c3b5bea9515d1a1fc45-Paper.pdf#page=8>) — The unit binary hypercube gives a bounded-loss linear bandit lower bound of order d√T for sufficiently large T, establishing the exponential-cardinality endpoint.

Allowing the arm features to vary with the round introduces contextual linear bandits, where the minimax rate can differ.

## Source

Shinji Ito · [On the Minimax Regret for Contextual Linear Bandits and Multi-Armed Bandits with Expert Advice](<https://papers.neurips.cc/paper_files/paper/2024/file/7169e48889a07662f4168e3911c4a69e-Paper-Conference.pdf#page=2>) · NeurIPS 2024 · Section 1, discussion following Table 1, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-330) · [All questions](../../../README.md)
