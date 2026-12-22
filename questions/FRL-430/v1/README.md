# Can a bandit attain the exact logarithmic regret with only a kurtosis bound?

FRL-430 · Revision 1 · Open question · Posed 27 Mar 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-430.html)

Exploration › Robust bandits · Nonparametric stochastic rewards · Expected regret leading constant

A known bound on kurtosis controls outliers without revealing the scale of the rewards. Can a learner use just that information to explore each arm at the information-theoretically optimal rate?

## Formulation

There are K≥2 arms with independent i.i.d. rewards from unknown laws νᵢ on the real line. The learner knows a common κ₀ above one. Write Hκ₀ for all laws with positive finite variance, finite fourth moment and standardized fourth central moment E[(X−EX)⁴]/Var(X)² strictly below κ₀. No means, variances, support bounds or absolute moment bounds are supplied. Let μᵢ=Eνᵢ[X], μ*=maxᵢ μᵢ, Δᵢ=μ*−μᵢ and Nᵢ(n) be the count through round n. Expected pseudo-regret is Rₙ=ΣᵢΔᵢE[Nᵢ(n)]. Consistency means Rₙ=o(nᵖ) for every p∈(0,1) and every instance in Hκ₀. Write Dκ₀(ν,m) for the infimum of KL(ν‖λ) over λ∈Hκ₀ with mean strictly above m.

$$
\limsup_{n\to\infty}\frac{R_n}{\log n}\leq\sum_{i:\Delta_i>0}\frac{\Delta_i}{D_{\kappa_0}(\nu_i,\mu^*)}
$$

For each known κ₀ above one and K≥2, does a single consistent policy achieve the upper bound for every fixed instance in Hκ₀? The converse bound follows from equation (6). Take infimum of the empty set to be infinity and use extended nonnegative reciprocals. The strict kurtosis inequality follows the class Hκ₀ in Section 3, while Assumption 1 for the existing upper bound uses the inclusive inequality. Positive variance makes kurtosis well-defined. This asks about statistical existence, without computational restrictions.

## What the evidence establishes

- **Lattimore · Dec 2017** · [Theorem 2, p. 2](<https://proceedings.neurips.cc/paper_files/paper/2017/file/fed33392d3a48aa149a87a38b875ba4a-Paper.pdf#page=2>) — A robust scale-invariant upper confidence policy has logarithmic expected regret with leading bound CΣᵢΔᵢ(κ₀−1+σᵢ²/Δᵢ²), where σᵢ² is the unknown variance and C is universal.
- **Lattimore · Dec 2017** · [Section 3, equation (6) and Theorem 7, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2017/file/fed33392d3a48aa149a87a38b875ba4a-Paper.pdf#page=6>) — The information lower bound is explicit as an optimization over alternative reward laws. For κ₀≥7/2, the paper obtains useful upper estimates on the infimum and a regret lower bound matching the robust upper estimate up to constants under additional interior conditions.
- **Agrawal et al. · Aug 2021** · [Theorem 1 and Corollary 2, p. 6](<https://proceedings.mlr.press/v134/agrawal21a/agrawal21a.pdf#page=6>) — For a known absolute (1+ε)-moment bound and known ε strictly positive, KLinf-UCB achieves the exact information coefficient when its tuning slack is zero. The competing alternatives are from that absolute moment class.
- **Panda & Agrawal · 16 Apr 2026** · [Theorem 3.1; Assumptions 2.3–2.4 on page 4, p. 5](<https://arxiv.org/pdf/2604.14876v1#page=5>) — Generalized KLinf-UCB matches the information coefficient for classes obeying two specified empirical information-concentration inequalities. The authors verify these for bounded support and known absolute moment bounds, leaving other classes to be checked.

Admitting distributions on the kurtosis boundary or supplying an absolute moment bound changes the class of alternatives in the information lower bound.

## Source

Tor Lattimore · [A Scale Free Algorithm for Stochastic Bandits with Bounded Kurtosis](<https://proceedings.neurips.cc/paper_files/paper/2017/file/fed33392d3a48aa149a87a38b875ba4a-Paper.pdf#page=8>) · NeurIPS 2017 · Section 4, Optimal constants; equation (6) on page 6, p. 8.

[Original formulation · 27 March 2017 preprint, p. 9](<https://arxiv.org/pdf/1703.08937v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-430) · [All questions](../../../README.md)
