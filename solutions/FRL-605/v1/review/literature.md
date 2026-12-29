# Literature and attribution

Reviewed on 29 December 2026. Human review is pending. Priority remains unestablished.

## The problem and the earlier answer

[Van Erven, van der Hoeven, Kotłowski and Koolen, COLT 2020, p. 2](https://proceedings.mlr.press/v125/van-erven20a/van-erven20a.pdf#page=2) ask about their specific log-barrier FTRL rule. [Zimmert, Agarwal and Kale, COLT 2022](https://proceedings.mlr.press/v178/zimmert22a.html) give a lower bound for that candidate and develop BISONS. The frozen question here allows other algorithms. The proposed rule uses additional matrices and a different objective.

[Jézéquel, Ostrovskii and Gaillard](https://arxiv.org/abs/2209.13932) use a volumetric barrier for fast portfolio selection. Their regret has the target order. The cost of their method still depends on the horizon.

**[Jouanne, Santoni and Scullin, Theorem 1.1](https://arxiv.org/pdf/2612.38058#page=3) give a positive result with logarithms and exponentials as exact primitives.** They count $O(d^{14})$ arithmetic operations and comparisons plus $O(d^8)$ log or exponential evaluations per round. [Table 1](https://arxiv.org/pdf/2612.38058#page=5) and [§16.2](https://arxiv.org/pdf/2612.38058#page=88) cover variants with cubic total storage, $O(d^5)$ arithmetic operations and comparisons and $O(d^3)$ log or exponential evaluations. Those bounds leave open what follows using only field operations and comparisons. They do not preclude an arithmetic implementation by other means. Their main algorithm has its own Lean development. Their [Remark 11.13](https://arxiv.org/pdf/2612.38058#page=64) identifies the linear count of past rounds kept individually as a further question. They also distinguish the use of elementary functions from arithmetic alone. The present article treats their preprint as prior work throughout.

## What the proposal uses

The starting point is the treatment of past returns by quadratic summaries, discounts, tangent slack and inexact minimization in Jouanne, Santoni and Scullin §§8–11 and 15. In particular compare [Lemma 10.4](https://arxiv.org/pdf/2612.38058#page=44) for the scalar credit and [Lemma 15.3](https://arxiv.org/pdf/2612.38058#page=80) for the cost of a discount at an approximate minimizer. The paper here uses the square estimate on the loss terms alone and accounts separately for queued changes of determinant weights.

Minimizing a log determinant of exponentially weighted outer products minus a linear form in the log weights is a classical construction. See [Barthe's radial isotropy objective as presented in On Radial Isotropic Position, p. 6](https://arxiv.org/pdf/2005.04918#page=6) and [Hardt and Moitra, PDF p. 18](https://proceedings.mlr.press/v30/Hardt13.pdf#page=18). The covariance calculation uses Cauchy–Binet. The phase in §9 uses the established principle of accelerated gradient descent, for example [Bubeck, §3.7](https://arxiv.org/pdf/1405.4980#page=62). The paper gives its own inequalities for constraints, launch from a nonzero index and errors in the gradients.

## Contribution under review

The proposal uses a price for each **group** under an upper constraint on its log weight. A perturbation of the price avoids integer subset sums. This controls the distance to a joint minimizer even when returns approach zero. Exact preservation on merges and separate timing of the loss and determinant updates give a linear count of groups. The second theorem adds an arithmetic implementation using offset bounds from one side and a power approximation whose error shrinks with the unknown starting gap.

Searches included the exact titles, the authors of the recent preprint, horizon-independent portfolio regret, stored returns, field operations, radial isotropy, log-weight determinant scaling and accelerated optimization. I found no prior result combining these specific guarantees. Recent work may be missing from the search indexes. This comparison establishes no priority. The bound is on the number of groups acted on separately. Combined moments may reveal information about members and the total register count remains cubic. Neither theorem establishes practical constants, bit complexity or the sharp leading coefficient of regret.
