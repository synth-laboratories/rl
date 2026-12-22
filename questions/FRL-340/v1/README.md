# Can bandits attain the arm-dependent regret–allocation frontier without logarithms?

FRL-340 · Revision 1 · Open question · Posed 7 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-340.html)

Learning theory › Allocation stability · Stochastic multiarmed bandits · Regret and pull-count deviation

A stochastic bandit can distribute its pulls very differently across independent runs of the same problem. How sharply can a learner trade this variability against the reward it forgoes while learning?

## Formulation

Fix positive M and σ and consider K independent stochastic arms with unknown σ-sub-Gaussian reward laws of means in [−M,M]. For K≥2 and T larger than K, a learner selects and observes one arm per round. The expected pseudo-regret on an instance is the sum of the mean gaps times expected pull counts. Define R as its supremum over all such instances with K arms. Define S as the supremum over the same class of the largest armwise standard deviation of the terminal pull counts, with variance over both observations and internal randomization. Preserve the original regularity conditions of equal expected counts for identical laws and expected count at least one per arm. An algorithm may use K,T,M,σ and a target regret scale r.

$$
R_{K,T}=O(r),\qquad S_{K,T}=O(T^{3/2}/r),\qquad \sqrt{KT}\le r\le T.
$$

For every pair of integers K from 2 to T−1 and every scale r in the displayed range, can a learner achieve both bounds with constants depending only on M and σ? The two worst cases may occur on different instances. The target combines the source’s explicit questions about K-dependence and removing logarithmic factors, using a uniform finite-time formulation. The later upper product bound removes the horizon logarithms from the product at fixed K, but has a log K factor and does not establish the two individual guarantees for all r.

## What the evidence establishes

- **Chen & Lu · 7 Feb 2026** · [Theorem 1, p. 9](<https://arxiv.org/pdf/2602.07472v1#page=9>) — For the original bounded-arm-count class and any active-learning algorithm, the worst-case regret times worst-case allocation variability has an asymptotic lower bound proportional to T to the power three-halves.
- **Chen & Lu · 7 Feb 2026** · [Theorem 3 and Corollary 4, p. 12](<https://arxiv.org/pdf/2602.07472v1#page=12>) — The authors' UCB-f family varies the exploration bonus to approach the entire fixed-arm-count frontier up to factors logarithmic in the horizon.
- **Wang et al. · 18 Aug 2026** · [Theorem 3.1, p. 4](<https://arxiv.org/pdf/2608.17841v1#page=4>) — With arbitrary K and T above K, every learner with worst-case regret at most MT/8 has a finite-time product lower bound proportional to T to the power three-halves, with a constant independent of K.
- **Wang et al. · 18 Aug 2026** · [Theorem 3.2, p. 6](<https://arxiv.org/pdf/2608.17841v1#page=6>) — The tunable lower-envelope UCB algorithm bounds the worst-case product by O(T raised to three-halves times log K), with a constant independent of K and T. At its smallest allowed tuning, the proved regret bound still includes logarithms in K and KT.

The two metrics concern expected pseudo-regret and terminal pull-count deviation across repeated experiments. Fixed-instance asymptotic inference and variability of regret itself are different criteria.

## Source

Yilun Chen, Jiaqi Lu · [Bandit Allocational Instability](<https://arxiv.org/pdf/2602.07472v1#page=19>) · arXiv 2602.07472v1 · Section 7, first and third bullets, p. 19.

[Original formulation · February 2026 preprint, p. 19](<https://arxiv.org/pdf/2602.07472v1#page=19>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-340) · [All questions](../../../README.md)
