# Do individual policy ratios suffice for quadratic accuracy scaling?

FRL-006 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-006.html)

Exploration › Density ratios · Online RL · Episodes

Can a learner reach the inverse-square accuracy rate when it only knows how to represent ratios between individual policies?

## Formulation

Consider online episodes, optimal Q-values in a supplied finite class and low coverability for its greedy policies. A second class realizes each stagewise state-action occupancy ratio between two such policies, with the support and clipping conventions of the paper.

$$
w_h^{\pi,\pi'}(x,a)=\frac{d_h^\pi(x,a)}{d_h^{\pi'}(x,a)}
$$

Determine whether ε-optimal learning needs only order ε⁻² episodes up to logs, polynomial horizon and coverage factors, and logarithmic dependence on the supplied classes. The denominator ranges over individual policies.

## What the evidence establishes

- **Amortila et al. · 4 Jun 2024** · [Theorem 3.1, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — An inverse-square rate holds for a stronger class accommodating mixture denominators.
- **Amortila et al. · 4 Jun 2024** · [Theorem 3.2, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — The guarantee under pairwise ratio realizability pays an inverse fourth power of accuracy.

A construction that expands the weight class must count its new complexity. The number of policies in a mixture may itself grow with the accuracy target.

## Source

Philip Amortila, Dylan J. Foster, Nan Jiang, Ayush Sekhari, Tengyang Xie · [Harnessing Density Ratios for Online Reinforcement Learning](<https://arxiv.org/pdf/2401.09681v2#page=8>) · arXiv 2401.09681v2 · After Theorem 3.2 · pp. 7–8, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-006) · [All questions](../../../README.md)
