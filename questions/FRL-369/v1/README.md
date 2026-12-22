# What is the sharp regret exponent when all arm rewards rise with diminishing increments?

FRL-369 · Revision 1 · Open question · Posed 22 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-369.html)

Learning theory › Nonstationary bandits · Restless rising rewards · Dynamic regret

Each arm's mean reward rises on its own calendar and its increments diminish. What is the best worst-case regret rate when the learner can observe only one arm each round?

## Formulation

Consider a two-armed bandit with T rounds and unknown reward laws specified ahead of time for all positive integer rounds. At round t the learner observes only the chosen arm's reward, drawn independently of earlier rewards, with mean μ_i(t) in [0,1] and unit sub-Gaussian noise. The means evolve with calendar time regardless of which arm the learner chooses. Their increments γ_i(t)=μ_i(t+1)−μ_i(t) are nonnegative and nonincreasing in t. Impose Σ_{t=1}^{T−1} max_i γ_i(t)≤1. Let E_T be this class and R_T* the infimum over deterministic history-dependent policies of the supremum over E_T of expected cumulative regret Σ_{t=1}^T [max_i μ_i(t)−μ_{I_t}(t)]. Policies may use T and the stated noise and variation budgets.

$$
\rho^*:=\limsup_{T\to\infty}\frac{\log R_T^*}{\log T}\in[3/5,7/11]
$$

Determine the optimal horizon exponent ρ*. Migali's thesis explicitly poses the remaining gap and the later NeurIPS paper restates it. Fixing the arm count, variation budget and noise bound is an editorial normalization that isolates their horizon question. Polylogarithmic factors do not affect the exponent.

## What the evidence establishes

- **Migali et al. · Dec 2025** · [Theorem 3.3, p. 6](<https://papers.neurips.cc/paper_files/paper/2025/file/1aa670dafbd4b32ebf483f8372e612c5-Paper-Conference.pdf#page=6>) — The published follow-up proves that every deterministic policy has an instance with regret at least a constant times T to the power 3/5 at fixed arm count, unit sub-Gaussian parameter and positive variation.
- **Migali et al. · Dec 2025** · [Theorem 4.4, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/1aa670dafbd4b32ebf483f8372e612c5-Paper-Conference.pdf#page=9>) — Rising Concave Budgeted Exploration achieves regret of order T to the power 7/11 up to logarithms in the same regime, even without knowing the horizon or variation budget.
- **Metelli et al. · Jul 2022** · [Theorem 5.3, p. 7](<https://proceedings.mlr.press/v162/metelli22a/metelli22a.pdf#page=7>) — An earlier sliding-window approach obtained an increment-dependent rate including a noise term of order T to the power 2/3 up to logarithms.
- **Jia et al. · Jul 2023** · [Section 5, p. 7](<https://proceedings.mlr.press/v202/jia23c/jia23c.pdf#page=7>) — For two-armed bandits with twice-Hölder-smooth normalized-time mean functions, the budgeted-exploration analysis reaches the 3/5 exponent. Arbitrary discrete concave rising means can have larger changes in slope than a fixed smoothness bound permits.

If arm rewards depend on their own number of pulls, the learner changes the future reward sequences by acting, and the same per-round oracle need not be the optimal comparator.

## Source

Cristiano Migali · [Towards Closing the Gap in Restless Rising Bandits](<https://www.politesi.polimi.it/retrieve/af4195f5-9aed-42c5-9bac-09bb2e8011c2/2025_07_Migali_Tesi.pdf#page=15>) · Politecnico di Milano master's thesis · Section 8, final paragraph, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-369) · [All questions](../../../README.md)
