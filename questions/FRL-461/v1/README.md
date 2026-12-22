# Can minimax linear evaluation match its risk bound beyond kernel classes?

FRL-461 · Revision 1 · Conjecture · Posed 16 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-461.html)

Learning theory › Counterfactual estimation · Offline contextual bandits · Mean squared error

When the logging policy rarely or never visits actions we want to evaluate, the structure of the reward function determines what we can learn from the data. Can minimax linear estimation exploit this structure for general Donsker classes?

## Formulation

Observe n independent triples (X,A,Y) with a common law, unknown context distribution ξ and unknown logging policy b. The reward mean μ(x,a) is defined for all context-action pairs, including unobserved ones. The conditional noise is centered and uniformly sub-Gaussian with known positive constant variance σ². A known pointwise measurable, convex, symmetric, uniformly bounded class F contains 2μ. Assume F is Donsker under both the logged and target joint laws, meaning the centered empirical processes indexed by F have tight Gaussian limits. The known target policy π need not overlap b. Define L(f)=Eξ∫f(X,a)π(da|X), g(X)=∫μ(X,a)π(da|X), and mₙ=sup{L(f): f∈F, Eξ,b[f(X,A)²]≤σ²/(4n)}. The target is v=L(μ).

$$
\mathbb E[(\widehat v_n-v)^2]\le C\left[\frac{\operatorname{Var}_\xi(g(X))}{n}+m_n^2\right]+o(n^{-1})
$$

Is there a single estimator sequence, linear in the rewards with weights based only on the observed context-action pairs, F, σ and π, that attains the displayed risk for every fixed instance as n grows? Final clipping to the known value range is allowed, as in the kernel result. C is universal and the lower-order term may depend on the instance and class. This policy-value specialization, the pointwise risk convention and Donsker conditions under both laws make the authors’ more general conjecture concrete. Compare with their local lower bound under its bounded-kurtosis condition for g(X)−v (or zero contextual variance). No computational-efficiency requirement is imposed. A nonvanishing modulus is allowed if the value is not point-identified.

## What the evidence establishes

- **Mou et al. · 16 Jan 2023** · [Theorem 1(a), Equations (12) and (16a), p. 11](<https://arxiv.org/pdf/2301.06240v1#page=11>) — The local minimax lower bound for convex symmetric classes has a context-sampling variance term and a localized reward-function modulus, even when the logger is known.
- **Mou et al. · 16 Jan 2023** · [Theorem 2 and footnote 4, pp. 14–15, p. 15](<https://arxiv.org/pdf/2301.06240v1#page=15>) — A regularized two-stage kernel regression estimator with final clipping attains the leading mean squared error benchmark under homoskedastic noise and the stated effective-dimension conditions, without knowing the logger.
- **Hirshberg & Wager · 19 Nov 2020** · [Theorem 2, with Section 1.3 and Appendix A.1, p. 13](<https://arxiv.org/pdf/1712.00038v6#page=13>) — Augmented minimax linear estimation has finite-sample theory for mean-square continuous functionals. Its square-integrable Riesz representer may fail to exist under the weak coverage here.
- **Kong · 18 Oct 2025** · [Theorem 2, Corollary 1 and Remark 3, pp. 14–15, p. 14](<https://arxiv.org/pdf/2510.16661v1#page=14>) — Pure minimax linear weights chosen by a confidence-interval length criterion yield root-n inference with additional Donsker and Riesz-representer assumptions. The paper separately conjectures the analogous result for weights chosen to minimize worst-case root mean squared error.

Known design laws, a mean-square continuous target or an effective-dimension condition on a kernel class each give a more specialized estimation problem.

## Source

Wenlong Mou, Peng Ding, Martin J. Wainwright, Peter L. Bartlett · [Kernel-based off-policy estimation without overlap: Instance optimality beyond semiparametric efficiency](<https://arxiv.org/pdf/2301.06240v1#page=42>) · arXiv 2301.06240v1 · Section 6, second bullet, with Equation (12) and Theorem 1(a) on p. 11, p. 42.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-461) · [All questions](../../../README.md)
