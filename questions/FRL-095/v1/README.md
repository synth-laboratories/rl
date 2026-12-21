# How fast can a fixed search budget reveal the best first move?

FRL-095 · Revision 1 · Open question · Posed 11 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-095.html)

Planning › Monte Carlo planning · Depth-two game tree · Identification error

A planner can simulate any of an opponent's possible replies, but the simulation budget is fixed. Which gaps in the tree determine how likely the planner is to choose the best first move?

## Formulation

A known depth-two tree has K ≥ 2 first moves and L ≥ 1 replies per move. Querying leaf (i,j) gives a fresh Gaussian draw of variance one and unknown mean μᵢⱼ, independent of past draws. The value of move i is vᵢ = minⱼ μᵢⱼ, and a unique move maximizes vᵢ. A possibly randomized planner knows K, L and its budget T. Each round it may query any leaf using its previous observations. After T rounds it outputs a first move. The guarantee must apply across all unknown mean matrices with a unique best move. This formulation selects exact identification and the Gaussian case shared by the paper’s upper and lower bounds.

$$
\Pr_\nu\!\left(\widehat i_T\ne\arg\max_i\min_j\mu_{ij}\right)
$$

Which leaf gaps govern this error for a single sampling rule across unknown instances? Seek a matching upper guarantee and worst-case lower bound over classes of comparably difficult instances, up to universal constants and logarithmic factors. The known lower bound can place the hard instance anywhere in a class defined by the reference instance’s gap complexity.

## What the evidence establishes

- **Li et al. · 11 May 2026** · [Theorem 2, stated on pp. 6–7, p. 7](<https://arxiv.org/pdf/2605.11324v1#page=7>) — For T larger than KL, Successive Rejects makes the error fall exponentially in (T − KL) divided by a logarithmic factor and a complexity using gaps at all leaves.
- **Li et al. · 11 May 2026** · [Theorem 7, p. 9](<https://arxiv.org/pdf/2605.11324v1#page=9>) — Every algorithm has a hard instance in a class bounded by four times the reference sum-of-inverse-squared-gaps complexity. The exponent scale uses one minimizing leaf of each losing move and every leaf of the winning move except one minimizing leaf.
- **Kaufmann & Koolen · Nov 2021** · [Section 5.2.2, using Theorem 17, p. 24](<https://www.jmlr.org/papers/volume22/18-798/18-798.pdf#page=24>) — When oracle sampling weights satisfy the required regularity, tracking them attains the optimal leading sample cost as the error target goes to zero, using a data-dependent stopping time.
- **Balagopalan et al. · Jul 2026** · [Theorem 3.2, with Definition 3.1, p. 4](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/balagopalan26a/balagopalan26a.pdf#page=4>) — A conversion turns suitable high-probability stopping-time guarantees into fixed-budget upper bounds with logarithmic overhead. It gives upper bounds from such inputs without supplying a matching tree-specific lower bound.

The planner can sample any leaf directly and must decide at a fixed budget. The target is an order-wise guarantee across instances in this two-ply max–min tree.

## Source

Yinan Li, Tuan Nguyen, Kwang-Sung Jun · [ε-Good Action Identification in Fixed-Budget Monte Carlo Tree Search](<https://arxiv.org/pdf/2605.11324v1#page=10>) · arXiv 2605.11324v1 · Section 5, upper–lower gap for exact identification, with Appendix F, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-095) · [All questions](../../../README.md)
