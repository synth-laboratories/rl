# Can intelligent data ordering accelerate SGD without a dimension penalty?

FRL-493 · Revision 1 · Open question · Posed 13 Mar 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-493.html)

Learning theory › Adaptive training data · Permutation-based stochastic gradient descent · Final optimization error independent of dimension

Choosing the order of training examples can substantially improve convergence over random shuffling. The strongest known general guarantees incur an extra cost that can grow with parameter dimension. Can choosing the permutations more effectively eliminate that cost?

## Formulation

Let F be the average of n differentiable component functions f_i on ℝ^d, with n≥2. Each f_i has L-Lipschitz gradient in Euclidean norm. The components need not be convex. Let F* be the finite infimum of F, and assume the Polyak–Łojasiewicz inequality ||∇F(w)||²/2≥μ(F(w)−F*) everywhere, for positive μ at most L. Assume that the Euclidean norm of ∇f_i(w)−∇F(w) is at most ν for every component and every w, where ν is positive. Let κ=L/μ. Start at w₀ with F(w₀)−F*≤ν²/L. At the start of each of K epochs a rule chooses a permutation of the n components using the supplied functions and previous iterates and gradients, then applies one ordinary gradient step for each component in precisely that order. The positive step size η is constant across the run. The result is the final iterate w_{nK}.

$$
\Pr\!\left(F(w_{nK})-F^\star\le C\,\frac{L^2\nu^2}{\mu^3n^2K^2}\,\log^c(2+nK\kappa)\right)\ge\tfrac12.
$$

Do there exist universal positive constants C,c and a rule attaining this bound for every such objective and every K with K≥Cκ log^c(2+nKκ)? Probability is over any randomness in the rule. The constants and logarithmic factors must be independent of d. The question uses the authors’ globally bounded gradient-deviation class, with an editorial choice of bounded initial gap, logarithmic epoch threshold and constant success probability. The cost of computing permutations is unrestricted here, so nK counts the prescribed gradient updates.

## What the evidence establishes

- **Rajput et al. · 25 Nov 2021** · [Theorems 1–2 (pp. 4–5), p. 4](<https://arxiv.org/pdf/2102.09718v2#page=4>) — Some scalar objectives admit exceptionally fast instance-specific orderings, whereas a higher-dimensional strongly convex quadratic construction rules out such rates for arbitrary orderings with a constant step size.
- **Lu et al. · Nov 2022** · [Theorem 1 and Assumptions 2–4 (pp. 4–5), p. 5](<https://proceedings.neurips.cc/paper_files/paper/2022/file/3acb49252187efa352a1ae0e4b066ced-Paper-Conference.pdf#page=5>) — Gradient-balancing herding improves the rate of SGD without replacement. Its convergence bound uses a mixed-norm smoothness parameter that can depend on the dimension.
- **Cha et al. · Jul 2023** · [Theorem 4.1, Proposition 4.4, Theorem 4.5 and Proposition 4.6 (pp. 7–8), p. 7](<https://proceedings.mlr.press/v202/cha23a/cha23a.pdf#page=7>) — A fixed four-dimensional lower bound for convex components establishes the n and K powers. The upper bound retains a squared herding factor. A lower bound with some nonconvex components and a gradient-dependent deviation allowance matches the upper bound’s condition-number dependence in that broader class.
- **Carrell et al. · 27 Feb 2026** · [Section 5.1 and Theorem 3 (pp. 6–7), p. 6](<https://arxiv.org/pdf/2502.12063v8#page=6>) — The authors quote the dimension-free question and obtain a constant-confidence bound proportional to the maximum effective rank of the component-gradient matrices encountered in training, with the same n and K powers. That rank can grow with dimension or the number of components.
- **Kim et al. · 4 Jun 2025** · [Theorem 3.7 and discussion, p. 7](<https://arxiv.org/pdf/2506.04126v1#page=7>) — When each component is strongly convex, ordering by the component gradients at the optimum can accelerate over small epoch counts. The upper bound retains a herding factor and assumes access to those optimum gradients.

The question concerns a uniform guarantee for Euclidean component smoothness and globally bounded gradient deviation, without assuming low rank or favorable gradient discrepancy. Bounds with a dimension-sensitive mixed-norm smoothness constant, a fixed-dimensional construction, or a modified update rule may establish related results.

## Source

Jaeyoung Cha, Jaewook Lee, Chulhee Yun · [Tighter Lower Bounds for Shuffling SGD: Random Permutations and Beyond](<https://proceedings.mlr.press/v202/cha23a/cha23a.pdf#page=9>) · ICML 2023 · Section 4.3, paragraph following Equation (7), p. 9.

[Initial preprint · March 2023, p. 12](<https://arxiv.org/pdf/2303.07160v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-493) · [All questions](../../../README.md)
