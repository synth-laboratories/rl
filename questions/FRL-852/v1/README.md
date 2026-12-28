# Can expert variance control regret when imitation stops early?

FRL-852 · Revision 1 · Open question · Adapted from the formulation of 9 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-852.html)

Imitation learning › Selective imitation · Transfer under a change of dynamics · Source stops and target regret

When a learner may stop partway through an episode, an expert with low full-episode variance might still have variable costs before stopping. The authors ask whether that full-episode variance can nevertheless improve the stopped-regret bound.

## Formulation

Use two finite-horizon MDPs M and N that share countable states and actions, stage costs in [0,1], horizon H and a known bound Cmax ≥ 1 on cumulative cost. The initial laws and transition kernels can differ arbitrarily. The same possibly stochastic and time-dependent Markov expert belongs to a known finite class Π. The learner receives m independent expert state-action trajectories under M and n independent expert state-only trajectories under N. It has no dynamics model, cost labels, deployment samples beyond that batch or expert-action queries. It outputs a base policy from Π and a rule τ that decides whether to stop after observing the present state and past state-action history. Let αM be the probability the rule stops by H under the learned policy in M. The target stopped regret is the learned policy’s expected cost before τ in N minus the expert’s expected cost before τ in N. Evaluate the same rule on each policy’s own trajectory.

$$
\max\!\left\{\alpha_M(\widehat\pi,\tau),\frac{\operatorname{Regret}_N(\widehat\pi,\tau;c)}{C_{\max}}\right\}\leq K\left[\left(\frac{\bar v L_\delta}{m}\right)^{1/4}+\left(\frac{L_\delta\log(em)}{m}\right)^{1/3}+\sqrt{\frac{L_\delta}{n}}\right]
$$

Is there a proper selective learner and a universal constant K such that the bound holds with probability at least 1−δ over the two samples and the learner’s randomness for every admissible instance? Let Lδ be ceil(log₂(4/δ)) times (log |Π| + log(8/δ)). Allow a supplied upper bound v̄ in [0,1] on the normalized full-horizon expert variance, meaning the sum over target expert steps of the expected squared difference between its value and action value for the original cost, divided by Cmax². The exact order of Corollary 3 and the supplied upper bound specify an editorial test of the authors’ question.

## What the evidence establishes

- **Goel et al. · 30 Nov 2026** · [Section 4, Theorem 2 and Corollary 2, PDF p. 7, p. 7](<https://arxiv.org/pdf/2605.09183v3#page=7>) — SeqRejectron bounds both training abstention and normalized symmetric stopped regret by a variance-independent labeled-sample term of order m⁻¹⁄⁴ and an unlabeled-sample term of order n⁻¹⁄², with class and confidence factors.
- **Goel et al. · 30 Nov 2026** · [Section 4.1, Definition 4, Lemma 2 and Corollary 3, PDF pp. 7–8, p. 8](<https://arxiv.org/pdf/2605.09183v3#page=8>) — The variance-sensitive comparison rate holds when the expert continues from the learner’s stopping point and regret is evaluated on the full episode.
- **Goel et al. · 30 Nov 2026** · [Appendix C.6, Theorem 4, PDF pp. 29–30, p. 29](<https://arxiv.org/pdf/2605.09183v3#page=29>) — In an H = 1 family with known state distributions and constant expert variance, proper learners need order log |Π| times inverse accuracy cubed labeled observations for the expected criterion. The construction applies to both regret metrics.
- **Foster et al. · 30 Nov 2024** · [Section 3, equation (10), Theorem 3.1 and Corollary 3.1, PDF p. 10, p. 10](<https://arxiv.org/pdf/2407.15007v2#page=10>) — Gives a variance-sensitive regret decomposition in terms of Hellinger distance between full-episode trajectory laws. The choice of cost-to-go includes the original continuation.

The source proves this order for expert handoff and a variance-independent order for symmetric stopped regret. The single-step lower bound applies to labeled data and constant expert variance. A standalone lower bound for the unlabeled target sample is a separate question.

## Source

Surbhi Goel, Jonathan Pei, James Wang · [Learning When to Stop: Selective Imitation Learning Under Arbitrary Dynamics Shift](<https://arxiv.org/pdf/2605.09183v3#page=8>) · NeurIPS 2026 · arXiv 2605.09183v3 · Section 4.1, paragraph after Corollary 3, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-852) · [All questions](../../../README.md)
