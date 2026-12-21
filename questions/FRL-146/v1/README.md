# Can a learner estimate one return without paying for the full function class?

FRL-146 · Revision 1 · Open question · Posed 26 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-146.html)

Learning theory › Off-policy evaluation · Discounted nonlinear values · Return prediction error

Estimating every state-action value can require a large dataset. Does estimating only one policy’s expected return avoid paying the same statistical cost?

## Formulation

Fix a policy π with known start law in a discounted MDP with discount γ in (0,1) and rewards in [0,R]. Observe n independent transition tuples with state-action marginal μ and unknown transition and reward laws. A supplied finite F takes values in [0,Vₘₐₓ], where Vₘₐₓ=R/(1−γ), contains Qπ and is closed under the policy Bellman operator Tπ. Let C be the supremum over f∈F of the squared mean of f−Tπf under the normalized discounted occupancy of π divided by its second moment under μ, with 0/0 set to zero. Assume C is finite. Fit f by minimizing the largest empirical excess squared error against another member of F, using r+γf(s′,π) as the target. Average the fitted f over the initial state and action.

$$
\left|\widehat J-J(\pi)\right|\lesssim \frac{V_{\max}}{1-\gamma}\sqrt{\frac{C\log(2/\delta)}{n}}+r_n
$$

For each fixed target policy and start law, does this estimator satisfy the bound with probability at least 1−δ? The leading coefficient should be independent of class size. This reading allows a remainder that is uniformly o(n to the minus one-half) at fixed C, discount, reward bound, class size and confidence. Any sample threshold and remainder must be explicit in those parameters.

## What the evidence establishes

- **Jiang & Xie · 5 Oct 2025** · [Eq. (22), refining the bound in Eq. (19) on p. 11, p. 12](<https://arxiv.org/pdf/2510.04088v1#page=12>) — Under Bellman closure, a known bound for empirical residual minimization pays the square root of log|F| in the leading error. Averaging the residual under the target occupancy gives a sharper coverage coefficient.
- **Amortila et al. · Apr 2026** · [Theorem 1 and §5.3 on pp. 9–10, p. 6](<https://proceedings.iclr.cc/paper_files/paper/2026/file/858e773f5c99a4186b548f3f531fb07e-Paper-Conference.pdf#page=6>) — With linear features and invertible population moment matrices, least-squares TD avoids explicit dimension dependence in the leading term. Its lower-order term and sample threshold can depend on dimension.
- **Li & Jiang · 23 Oct 2026** · [Corollary 10 and limitations on p. 10, p. 9](<https://arxiv.org/pdf/2605.06474v3#page=9>) — Recursive moment matching gives a leading term without a class-size factor for finite-horizon trajectory data under its weight stability conditions. The discounted infinite-horizon case is explicitly left for further study.

A log of full trajectories supplies trajectory prefixes that this independent-transition model omits.

## Source

Philip Amortila, Audrey Huang, Akshay Krishnamurthy, Nan Jiang · [A Unifying View of Coverage in Linear Off-policy Evaluation](<https://proceedings.iclr.cc/paper_files/paper/2026/file/858e773f5c99a4186b548f3f531fb07e-Paper-Conference.pdf#page=10>) · ICLR 2026 · Section 5.3, discussion after Eq. (17), p. 10.

[Original formulation · 2026 preprint v1, §5.3, p. 10](<https://arxiv.org/pdf/2601.19030v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-146) · [All questions](../../../README.md)
