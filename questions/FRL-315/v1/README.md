# Can a fixed-budget best-arm learner match its optimal rate uniformly across instances?

FRL-315 · Revision 1 · Open question · Posed 9 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-315.html)

Exploration › Minimax pure exploration · Fixed budget · Uniform error exponent

A sampling rule may have an excellent asymptotic error bound for each individual bandit. The guarantee could become weaker when difficult bandits are allowed to vary with the sampling budget.

## Formulation

Consider an integer K of at least three and K independent Gaussian arms of known common variance one and unknown mean vector μ∈ℝᴷ with a unique best arm. Let H(μ) be the sum of inverse squared gaps from the best arm to each suboptimal arm. For each integer budget T of at least K, an algorithm A_T adaptively takes T observations and recommends one arm. Its error probability p_A(T,μ) includes rewards and any learner randomness. A is a single sequence of such budget-dependent algorithms, independent of μ. Define g_A(T,μ)=(H(μ)/T)log(1/p_A(T,μ)), treating zero error as infinite exponent, and R*=sup_A inf_μ liminf as T→∞ of g_A(T,μ).

$$
\sup_A\liminf_{T\to\infty}\inf_\mu g_A(T,\mu)=R^*
$$

Does taking the worst instance before the budget limit preserve the optimal normalized exponent? The authors characterize R* by a limit of multibatch allocation games. Both suprema use the same algorithm class, and the inner infimum on the left permits a different mean vector at every budget. The question selects the unit-variance Gaussian model and the standard inverse-squared-gap complexity H₁ in their framework.

## What the evidence establishes

- **Komiyama et al. · Nov 2022** · [Theorem 7 and Remark 4, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2022/file/43c18853329c7504996b255252b6cb1f-Paper-Conference.pdf#page=7>) — Delayed optimal tracking achieves arbitrarily close to the exact pointwise minimax normalized exponent, expressed as a limit of multibatch allocation games.
- **Komiyama et al. · 4 May 2026** · [Theorem 2, p. 6](<https://arxiv.org/pdf/2510.23199v3#page=6>) — The one-shot game upper bound is achievable to within a factor of two, in the pointwise rate setting.
- **Khair & Komiyama · 15 Oct 2026** · [Theorem 3 and Corollary 5 on pp. 7–8, p. 7](<https://arxiv.org/pdf/2610.22051v1#page=7>) — H₁-balanced Successive Rejects has a finite-budget exponential error bound and achieves at least eleven twelfths of the optimal Gaussian pointwise minimax rate for every fixed number of arms. Its finite-budget prefactor remains when the instance can change with T.

The target is equality of optimal rates for each fixed K with H as defined above. An estimate of their order as K grows addresses a separate question.

## Source

Junpei Komiyama, Taira Tsuchiya, Junya Honda · [Minimax Optimal Algorithms for Fixed-Budget Best Arm Identification](<https://proceedings.neurips.cc/paper_files/paper/2022/file/43c18853329c7504996b255252b6cb1f-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 5, fourth discussion item (interchange of the worst case and sample-size limit), p. 10.

[Original formulation · June 2022 preprint, section 5, pp. 9–10](<https://arxiv.org/pdf/2206.04646v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-315) · [All questions](../../../README.md)
