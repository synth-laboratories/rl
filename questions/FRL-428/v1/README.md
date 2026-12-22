# Can a Gaussian bandit rank arms independently and attain all three regret guarantees?

FRL-428 · Revision 1 · Open question · Posed Jul 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-428.html)

Exploration › Stochastic bandits · Gaussian arms · Cumulative regret

Adaptive confidence bounds attain three important measures of regret simultaneously. Can the same guarantees hold when each arm's score depends on its own samples and public parameters alone?

## Formulation

Consider K≥2 arms with independent rewards N(μ_i,1), where μ∈R^K is unknown. The known horizon is T≥K. Define Δ_i=max_j μ_j−μ_i and let R_T(μ) be the expected sum of the gaps of the arms played. Consider policies that first play each arm once and then select an arm maximizing a deterministic measurable score. The score for arm i may depend on its label, K,T and round t, as well as its ordered observations, including their number. Scores cannot depend on the realized observations or pull counts of any other arm. Ties in the maximization use a fixed ordering. Write R_T^wc for the supremum of R_T(μ) over vectors with all gaps at most one.

$$
R_T^{\rm wc}=O(\sqrt{KT}),\quad R_T(\mu)=O(\sum_{\Delta_i>0}(\Delta_i+\log T/\Delta_i)),\quad \lim_{T\to\infty}\frac{R_T(\mu)}{\log T}=\sum_{\Delta_i>0}\frac{2}{\Delta_i}
$$

Does a family of such index policies obey all three guarantees? The constants in the finite-time bounds must be universal. The second bound holds for every K, T and real mean vector, and the limit is for every fixed K and real mean vector, including ties among best arms. Deterministic scores, label dependence, initialization, fixed tie-breaking and including the public clock are editorial conventions for the true-index class.

## What the evidence establishes

- **Lattimore · Jul 2018** · [Theorem 1(a)–(c), p. 5](<https://jmlr.org/papers/volume19/17-513/17-513.pdf#page=5>) — ADA-UCB satisfies all three criteria. Its index uses a confidence adjustment depending on the entire vector of pull counts.
- **Ménard & Garivier · 20 Sept 2017** · [Theorem 2, following Theorem 1 on p. 4, p. 5](<https://arxiv.org/pdf/1702.07211v2#page=5>) — KL-UCB++ attains minimax and exact asymptotic optimality for bounded-mean exponential-family problems, including Gaussian rewards, using separate arm indices. Its displayed finite-time per-arm bound does not supply the uniform sub-UCB guarantee.
- **Lattimore · 24 Feb 2016** · [Algorithm 1 and Theorems 1–2, p. 3](<https://arxiv.org/pdf/1507.07880v3#page=3>) — The original horizon-dependent OCUCB index has minimax and problem-dependent finite-time order guarantees. Its theorems use a fixed exploration parameter greater than two and do not establish the exact asymptotic constant.
- **Qin et al. · 4 Nov 2026** · [Discussion of constant minimax ratio and Sub-UCB, p. 9](<https://arxiv.org/pdf/2502.14379v3#page=9>) — Exp-KL-MS attains several criteria with a square-root logarithmic factor in its worst-case ratio. Its November 2026 discussion still highlights the challenge of combining constant minimax ratio with sub-UCB.

A policy whose score uses the realized sampling histories of other arms or whose decision is a general function of the joint history lies outside this true-index class.

## Source

Tor Lattimore · [Refining the Confidence Level for Optimistic Bandit Strategies](<https://jmlr.org/papers/volume19/17-513/17-513.pdf#page=4>) · JMLR 19(20), 2018 · Section 2, paragraph preceding Table 1, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-428) · [All questions](../../../README.md)
