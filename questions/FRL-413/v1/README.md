# Can a surrogate-loss oracle match the statistical margin-regret rate?

FRL-413 · Revision 1 · Open question · Posed 28 Jun 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-413.html)

Learning theory › Contextual bandit theory · Agnostic stochastic bandits · Expected margin regret

A real-valued score can make a policy class far easier to learn with bandit feedback than its discrete decisions suggest. Can empirical surrogate-loss minimization realize the known statistical guarantee for moderately complex score classes?

## Formulation

Each of T rounds draws (x,ℓ) independently from one unknown joint law on contexts and [0,1]^K losses, with K≥2. The learner sees x, chooses a, and observes only ℓ(a). A class F of measurable zero-sum score maps x↦f(x)∈[−1,1]^K satisfies log N(ε,F,T)≤C ε^(−p) for every depth T and ε in (0,1], with p in (0,2). Here N is the maximum, over binary context trees of depth T, of the smallest output-tree cover approximating each score map along each path within ε at every time and coordinate. Fix γ∈(0,1] and set Lγ(f)=E[Σ_a ℓ(a)1{f(x)_a≥−γ}]. An exact weighted ramp ERM oracle over F uses φγ(s)=min(1,max(0,1+s/γ)), and returned score maps can be evaluated.

$$
\mathbb E\sum_{t=1}^T\ell_t(a_t)\le T\inf_{f\in\mathcal F}L_\gamma(f)+\widetilde O\!\left((KT)^{(p+2)/(p+4)}\gamma^{-2p/(p+4)}\right)
$$

Can one algorithm achieve the displayed bound for every such context-loss law and score class with access to the stated oracle? On any finite dataset (x_i,w_i) with nonnegative K-vector weights, it returns a minimizer of Σ_i⟨w_i,φγ(f(x_i))⟩ over F, assumed to exist. We adopt the authors' ramp version and specify oracle efficiency by polynomially many calls, query entries and unit-cost real operations in T, K and 1/γ for fixed p and C, including unit-cost returned-map evaluations. The entropy parameters p and C and the margin γ are supplied, and the learner has only the ordinary round observations. Logarithmic factors may be suppressed.

## What the evidence establishes

- **Foster & Krishnamurthy · Dec 2018** · [Proposition 5, moderate-complexity regime, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2018/file/01e9565cecc4e989123f9620c1d09c09-Paper.pdf#page=5>) — An unrestricted contextual bandit strategy attains the displayed margin-regret bound even with adversarially chosen losses and contexts. The construction uses a nonconstructive sequential covering argument.
- **Foster & Krishnamurthy · Dec 2018** · [Theorem 9 and discussion, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2018/file/01e9565cecc4e989123f9620c1d09c09-Paper.pdf#page=9>) — SMOOTHFTL uses weighted hinge-loss minimization for stochastic contexts and losses when the entropy exponent exceeds two, and the authors describe the analogous weighted ramp version. They explicitly ask for an algorithm in the moderate-complexity range.
- **Bibaut et al. · Aug 2020** · [Theorems 1–2 and Definitions 1–2, p. 5](<https://proceedings.mlr.press/v124/bibaut20a/bibaut20a.pdf#page=5>) — Generalized Policy Elimination achieves strong stochastic nonparametric policy-regret rates under a policy bracketing-entropy condition. Its exploration search uses two linearly constrained optimization oracles over stochastic policies.
- **Girard et al. · Aug 2026** · [Conditions 4.2–4.3 and Theorem 4.4, p. 3](<https://raw.githubusercontent.com/mlresearch/v337/main/assets/girard26a/girard26a.pdf#page=3>) — Agnostic best-in-class policy regret can be fast for p in (0,2) under log-policy entropy and a Hölderian policy error bound, using a pessimistic policy-update oracle with a variance penalty.

The benchmark is the specified margin-based loss of real score maps. Optimization over normalized policies using constrained regression or a variance-penalized objective gives separate oracle models.

## Source

Dylan J. Foster, Akshay Krishnamurthy · [Contextual bandits with surrogate losses: Margin bounds and efficient algorithms](<https://proceedings.neurips.cc/paper_files/paper/2018/file/01e9565cecc4e989123f9620c1d09c09-Paper.pdf#page=9>) · NeurIPS 2018 · Section 3.2, after Theorem 9, p. 9.

[Original formulation · 2018 preprint, p. 12](<https://arxiv.org/pdf/1806.10745v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-413) · [All questions](../../../README.md)
