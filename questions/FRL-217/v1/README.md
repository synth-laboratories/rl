# Can fixed-step natural policy gradient beat a quadratic horizon cost?

FRL-217 · Revision 1 · Open question · Posed 25 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-217.html)

Optimization › Policy optimization · Finite-horizon MDPs · Worst-case iterations

The bound for exact natural policy gradient grows quadratically with episode length. Barua and Khodadadian ask whether this cost is necessary. Their follow-up establishes it when the step shrinks with the inverse horizon.

## Formulation

Fix a positive step size η and an action count A≥2 independently of H and T. Consider all finite tabular H-stage Markov decision processes with known transition laws and rewards in [0,1] per stage and undiscounted returns. Transitions and rewards may vary with the stage. Initialize each state-stage action distribution uniformly. At each iteration evaluate the exact action values Q under the current nonstationary policy. Simultaneously multiply every action probability by exp(ηQ) and renormalize within its distribution. Write E for the supremum, over those processes and starting states, of the gap between the optimal value and the value of the policy after T positive-integer updates.

$$
\sup_{T\ge1} T E_{H,T}(\eta)= o(H^2)\quad(H\to\infty)
$$

Can a subquadratic numerator bound the value loss at rate 1/T uniformly over update budgets? A quadratic obstruction could use a growing sequence of horizons and budgets, with a different process at each pair. Holding η and A fixed across runs specifies the regime within the authors’ question.

## What the evidence establishes

- **Barua & Khodadadian · Aug 2026** · [Theorem 1, p. 6](<https://rlj.cs.umass.edu/2026/papers/Paper56.pdf#page=6>) — The exact update from uniform initialization has a per-state error at most the sum of H log |A|/(η T) and H²/T when evaluated at the start of the episode.
- **Barua & Khodadadian · 21 Nov 2026** · [Theorem 1 and Remark 1, pp. 7–8, p. 7](<https://arxiv.org/pdf/2611.28628v1#page=7>) — The lower bound is a constant times min{H, H log A/(ηT)}. It matches the quadratic rate when η=1/H and leaves a factor of H for fixed η and A.
- **Barua & Khodadadian · Aug 2026** · [Corollary 1, p. 11](<https://rlj.cs.umass.edu/2026/papers/Paper56.pdf#page=11>) — A horizon-dependent schedule that increases the step after each update gives geometric convergence under the stated coverage condition.
- **Liu et al. · Nov 2026** · [Theorem 15, p. 37](<https://www.jmlr.org/papers/volume27/25-1626/25-1626.pdf#page=37>) — For infinite-horizon discounted problems, exact natural policy gradient converges geometrically for any fixed positive step. Its rate depends on the instance and the probabilities encountered during optimization.

The backward-sweep algorithm updates later decisions before it evaluates earlier ones within the same iteration.

## Source

Asha Barua, Sajad Khodadadian · [Finite-Time Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes](<https://rlj.cs.umass.edu/2026/papers/Paper56.pdf#page=6>) · Reinforcement Learning Journal 7 (2026) · Section 3.1, discussion after Theorem 1, p. 6.

[Original formulation · July 2026 preprint, p. 5](<https://arxiv.org/pdf/2607.22982v1#page=5>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-217) · [All questions](../../../README.md)
