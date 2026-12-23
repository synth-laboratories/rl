# Can a finite prior be least favorable for three or more Gaussian arms?

FRL-541 · Revision 1 · Conjecture · Adapted from the formulation of 31 Jan 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-541.html)

Learning theory › Bandit theory · Gaussian multi-armed bandits under local asymptotics · Worst-prior limiting Bayes cumulative regret

A least-favorable prior says which hidden reward means make a Bayesian bandit hardest to learn. Can finitely many such mean vectors already attain the worst risk in the diffusion limit?

## Formulation

Fix K ≥ 3 and known positive reward variances. Draw a local mean vector μ in K dimensions from a compactly supported Borel probability law m. In an n-round experiment each pull of arm i gives an independent Gaussian reward with mean μᵢ/√n and the specified variance of arm i, conditional on μ. A policy knows m, n and the variances. It can randomize using past observations. The comparator always plays an arm with highest true mean. Let V*(0,m) be the optimal Bayes risk for cumulative regret in the limiting diffusion experiment. Use the value in equation (2.7) at zero time, zero observations and zero cumulative rewards. The discrete experiment uses expected cumulative regret divided by √n.

$$
\exists\,m_*\in\mathcal P_{\mathrm{fin}}(\mathbb R^K):\qquad V^*(0;m_*)=\sup_{m\in\mathcal P_c(\mathbb R^K)}V^*(0;m)
$$

For every such K and variance vector, does a finitely supported prior attain the supremum over all compactly supported priors? Here the subscript fin denotes finite support and c denotes compact support. The source conjectures discreteness. This formulation takes the support to be discrete in the topological sense and compact as in the Gaussian comparison in equation (5.8). A compact discrete support is finite. A countably atomic law with an accumulation point would fall outside this formulation.

## What the evidence establishes

- **Adusumilli · 3 May 2025** · [Appendix G.1, Theorem 7, and equation (2.7), pp. 9–10, p. 61](<https://arxiv.org/pdf/2112.06363v16#page=61>) — For a specified prior under the stated regularity conditions, the finite Gaussian bandit Bayes risk converges to the viscosity solution. This characterizes policy optimization for a fixed prior.
- **Kolnogorov · 26 Jun 2025** · [Section 6, pp. 14–15 (journal pp. 163–164), p. 14](<https://m.mathnet.ru/php/getFT.phtml?jrnid=timm&paperid=2202&what=fullt&option_lang=rus#page=14>) — For three equal-noise Gaussian arms, a numerical study of 20 batches assumes a symmetric three-point law on centered mean differences. It tests the resulting rule without proving exact attainment in the diffusion limit.
- **Adusumilli · 3 May 2025** · [Section 2.4, one-armed Gaussian experiment and Appendix C equation (C.1) on p. 39, p. 14](<https://arxiv.org/pdf/2112.06363v16#page=14>) — For a single unknown arm and a known zero alternative, numerical optimization suggests two prior atoms. The comparison over compactly supported priors in Appendix C concerns the value of a supremum.
- **Adusumilli · 25 Aug 2022** · [Theorem 1, p. 8](<https://arxiv.org/pdf/2204.05527v7#page=8>) — With two arms, local minimax best-arm identification has a symmetric two-point least-favorable prior. Its loss is the final recommendation gap.
- **Kato · 25 Jul 2026** · [Theorems 6.1–6.2, p. 17, and Corollary 6.3, p. 18, p. 17](<https://arxiv.org/pdf/2506.24007v6#page=17>) — Sequential Gaussian games characterize the asymptotic minimax value for fixed-budget best-arm identification with multiple arms. That objective also measures final recommendation loss.

The target is exact attainment by a single prior for the running cumulative loss in the Gaussian diffusion model. The supporting vectors and weights may depend on K and the variance vector. Neither a prescribed number of atoms nor independence among coordinates of the prior is imposed.

## Source

Karun Adusumilli · [Risk and Optimal Policies in Bandit Experiments](<https://arxiv.org/pdf/2112.06363v16#page=14>) · arXiv 2112.06363v16 · Section 2.4, final paragraph following equations (2.9)–(2.10), with the Gaussian model in Section 2 and Appendix G.1, p. 14.

[Original multi-arm conjecture in the January 2024 revision, p. 14](<https://arxiv.org/pdf/2112.06363v15#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-541) · [All questions](../../../README.md)
