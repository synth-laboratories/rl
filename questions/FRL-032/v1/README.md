# Can behavior cloning learn efficiently when every mistake is cheap?

FRL-032 · Revision 1 · Open question · Posed 20 Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-032.html)

Imitation learning › Recoverability · Stochastic expert · Demonstrations

Suppose a single deviation from an expert can cost little but occasionally help a lot. Does the number of demonstrations needed for imitation still grow only linearly with the horizon?

## Formulation

Consider a horizon H with hidden rewards in [0, 1] per step, countable states and actions, and a finite Markov policy class Π containing a possibly stochastic expert. Fit any maximum likelihood policy to n independent expert trajectories of states and actions. Let Dₕ(x,a) be the expert value at x minus its value after taking a once and then following the expert. Assume the positive part of Dₕ is bounded by an absolute constant everywhere.

$$
n=\widetilde O\left(H\log(|\Pi|/\delta)/\epsilon^2\right)
$$

Do this many demonstrations suffice for expected total reward within ε of the expert or better, with probability at least 1 − δ? This reading of the footnote keeps the log-loss learner and confidence guarantee, takes ε in (0, 1] and δ in (0, 1), and permits logarithmic factors in H, class size and inverse accuracy and confidence parameters.

## What the evidence establishes

- **Foster et al. · Dec 2024** · [Corollary 3.1 and footnote 9, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/da84e39ae51fd26bb5110d9659c06e13-Paper-Conference.pdf#page=9>) — The published result ties the sample requirement to the sum of expected squared action advantages. The footnote asks about a one-sided bound.
- **Foster et al. · 30 Nov 2024** · [Section 3.1, Equation 13 and footnote 13, p. 12](<https://arxiv.org/pdf/2407.15007v2#page=12>) — The linear dependence follows when the absolute value of every deviation is bounded. This stronger condition also controls large gains.
- **Foster et al. · 30 Nov 2024** · [Theorem 3.2 and proof on pp. 52–54, p. 11](<https://arxiv.org/pdf/2407.15007v2#page=11>) — For a variance budget v between H and H² the lower bound certifies absolute deviations at most v/H. This does not give a uniform constant bound on one-sided losses throughout that range.

The question allows rare actions that improve on the expert by a large amount. An upper bound for another learner would leave this test open. A lower bound covering all learners under the same assumptions would settle it.

## Source

Dylan J. Foster, Adam Block, Dipendra Misra · [Is Behavior Cloning All You Need? Understanding Horizon in Imitation Learning](<https://arxiv.org/pdf/2407.15007v1#page=12>) · arXiv 2407.15007v1 · Section 3.1, footnote 14, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-032) · [All questions](../../../README.md)
