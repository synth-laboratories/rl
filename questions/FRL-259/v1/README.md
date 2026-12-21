# How fast does optimistic multiplicative weights first reach low exploitability?

FRL-259 · Revision 1 · Open question · Posed 16 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-259.html)

Optimization › Multiplicative weights dynamics · Three-action zero-sum games · Best-iterate duality gap

The players may both be close to equilibrium at some point in training, even if a late snapshot misses that window. The three-action case asks how long the worst game can delay that first good iterate.

## Formulation

Take a zero-sum 3×3 game with A in [−1,1]^{3×3}. The row minimizes and the column maximizes pᵀAq, with exact action payoffs. Set current and previous strategies to uniform. For fixed positive η at most 1/320, multiply p_t by exp(−ηA(2q_t−q_{t−1})) and q_t by exp(ηAᵀ(2p_t−p_{t−1})), entrywise, and normalize each. The gap G is max_j(Aᵀp)_j−min_i(Aq)_i. In each class take the supremum over A of min_{1≤t≤T} G(p_t,q_t). The exponent is the supremum of powers r giving a bound O_η(T^{−r}) for this quantity. The all class is the full cube. The interior class requires a unique fully mixed equilibrium and η ≤ (216‖A‖₂+36)⁻¹.

$$
p_3^{\mathrm{all}}(\eta)=p_3^{\mathrm{int}}(\eta)=\tfrac13
$$

For every fixed η in this range, do both worst-case best-iterate exponents equal one third? The constant must work for the entire class at that step size. The worst game can vary with T. The supremum allows logarithmic factors in the rate at the endpoint.

## What the evidence establishes

- **Zou · 17 Dec 2026** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2612.26146v2#page=6>) — For each fixed positive η at most 1/320, the preprint reports a lower bound of order (T log T)^(−1/3) over the interior class for sufficiently large T.
- **Zou · 17 Dec 2026** · [Theorem 4, p. 11](<https://arxiv.org/pdf/2612.26146v2#page=11>) — For each fixed positive η at most 1/4, the preprint reports a T^(−1/28) upper bound with one constant across all normalized three-action games, including singular matrices and boundary equilibria.
- **Lazarsfeld et al. · 8 Dec 2026** · [Theorem 5.2, p. 10](<https://arxiv.org/pdf/2605.13242v2#page=10>) — With two actions per side and an interior equilibrium, the paper proves a uniform best-iterate gap bound of order sqrt(log T / T) under repeated uniform initialization and its admissible fixed step-size condition.

Averaged, random and final iterates each have a separate rate question.

## Source

Zhen Zou · [Dimension-Dependent Best-Iterate Convergence of Optimistic Multiplicative Weights](<https://arxiv.org/pdf/2612.26146v2#page=13>) · arXiv 2612.26146v2 · Section 6, Open Questions (optimal three-action exponents), p. 13.

[Original formulation · arXiv v1, p. 12](<https://arxiv.org/pdf/2612.26146v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-259) · [All questions](../../../README.md)
