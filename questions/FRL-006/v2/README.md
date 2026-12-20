# Do individual policy ratios suffice for quadratic accuracy scaling?

FRL-006 · Revision 2 · Open question · Posed 18 Jan 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-006.html)

Exploration › Density ratios · Online RL · Episodes

Can a learner reach the inverse-square accuracy rate when it only knows how to represent ratios between individual policies?

## Formulation

Use ordinary H-step episodes with countable states and actions, stage-dependent dynamics and total reward in [0,1]. A finite class F contains the optimal Q-function. Let Π denote its greedy policies under fixed tie breaking. Here dₕ is the stagewise state-action law. C_cov is the smallest uniform upper bound on ratios of these laws over Π to a common reference law at each stage. A bound on C_cov is given, with no access to the reference laws. The supplied finite W represents the ratios below for every pair in Π. Set 0/0 to one and a positive numerator over zero to infinity.

$$
w_h^{\pi,\pi'}(x,a)=\frac{d_h^\pi(x,a)}{d_h^{\pi'}(x,a)}
$$

Can a learner return an ε-optimal policy or episode-level mixture in expected value with probability at least 1 − δ using Õ(poly(H, C_cov) ε⁻² log(|F||W|/δ)) episodes? This version uses exact pairwise ratios. Requiring only clipped ratios changes the assumption.

## What the evidence establishes

- **Amortila et al. · 4 Jun 2024** · [Theorem 3.1, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — For ratios whose denominator may average several policies, the bound is Õ(H² C_cov ε⁻² log(|F||W|/δ)).
- **Amortila et al. · 4 Jun 2024** · [Theorem 3.2, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — With only pairwise realizability the construction gives Õ(H⁴ C_cov² ε⁻⁴ log(|F||W|/δ)). It pays for a larger class of weights.

A denominator formed by first sampling a policy for the episode gives a mixture occupancy. A proof that builds such ratios from pairs must account for how the size of the new class grows with the required accuracy.

## Source

Philip Amortila, Dylan J. Foster, Nan Jiang, Ayush Sekhari, Tengyang Xie · [Harnessing Density Ratios for Online Reinforcement Learning](<https://arxiv.org/pdf/2401.09681v2#page=8>) · arXiv 2401.09681v2 · After Theorem 3.2 · pp. 7–8, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-006) · [All questions](../../../README.md)
