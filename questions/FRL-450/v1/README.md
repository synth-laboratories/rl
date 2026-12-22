# Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?

FRL-450 · Revision 1 · Conjecture · Posed 19 Aug 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-450.html)

Exploration › Bayesian pure exploration · Gaussian fixed-budget bandit · Simple-regret exponent

An exact Bayesian learner minimizes its posterior expected loss after the final recommendation. At some instances with equally good suboptimal arms, its frequentist error cannot decay exponentially. Is that failure exceptional among mean vectors?

## Formulation

Fix three arms with independent streams of i.i.d. N(μ_i,1) observations and unknown μ∈ℝ³. For each known integer horizon T≥3, observe each arm once in index order. Independent improper flat priors give the proper posterior product of N(μ̂_i(t),1/N_i(t)) after t≥3 observations, where N_i(t) counts pulls and μ̂_i(t) is the sample mean. At each subsequent posterior state choose an arm by exact backward induction over all remaining pulls, minimizing posterior expected terminal loss μ*−μ_{J_T}, where μ*=max_i μ_i. Recommend an arm J_T of maximal final posterior mean. Choose the smallest index among equally optimal sampling actions or recommendations. Define frequentist simple regret R_μ(T)=E_μ[μ*−μ_{J_T}] under the fixed actual means, including initialization.

$$
\liminf_{T\to\infty}-\frac{1}{T}\log R_\mu(T)>0\quad\text{for Lebesgue-a.e. }\mu\in\mathbb R^3
$$

Does this positive exponential rate hold at Lebesgue-almost every mean vector in the three-arm model used for the paper’s counterexample? The authors conjecture almost-everywhere exponential convergence under unspecified prior regularity. This specializes their question to the initialized flat-prior model and specifies Lebesgue measure and the sampling tie convention editorially. The exponent may depend on μ, each horizon has its own optimal policy, and −log 0=+∞.

## What the evidence establishes

- **Komiyama & Gharat · 7 Dec 2026** · [Theorem 2, p. 10](<https://arxiv.org/pdf/2202.05193v4#page=10>) — For means (0,0,Δ) with positive Δ, every Bayes optimal policy has simple regret bounded below by a negative power of T along sufficiently large odd horizons. Thus its lower exponential rate is zero at these instances.
- **Komiyama & Gharat · 7 Dec 2026** · [Lemma 17, p. 29](<https://arxiv.org/pdf/2202.05193v4#page=29>) — With two arms and positive integer sample counts, choosing an arm with the smaller current count is an exact Bayes optimal sampling action. This gives a benchmark for the role of a third arm.
- **Komiyama et al. · 26 Jul 2023** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2111.09885v3#page=7>) — For Bernoulli arms and regular priors, a two-stage policy attains an O(1/T) prior-averaged simple-regret upper bound. This controls a Bayesian average rather than the rate at almost every fixed Gaussian instance.
- **Kato · 25 Jul 2026** · [Corollary 7.3, p. 20](<https://arxiv.org/pdf/2506.24007v6#page=20>) — For regular priors on compact mean domains in exponential families, a two-stage strategy attains the exact leading constant of the optimal prior-averaged simple regret. This asymptotic optimality does not establish the fixed-instance rate of the exact finite-horizon Bayesian policy.

Replacing exact posterior optimization by a frequentist exploration rule or measuring only prior-averaged simple regret changes the question.

## Source

Junpei Komiyama, Sarvesh Gharat · [Suboptimal Frequentist Performance of the Bayes Optimal Algorithm in Best Arm Identification](<https://arxiv.org/pdf/2202.05193v4#page=18>) · arXiv 2202.05193v4 · Section 7, Conjecture 9, p. 18.

[Original conjecture · Komiyama, August 2022 preprint v2, Conjecture 8, p. 14](<https://arxiv.org/pdf/2202.05193v2#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-450) · [All questions](../../../README.md)
