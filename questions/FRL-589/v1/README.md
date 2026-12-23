# How many extra steps does a walk need to visit every site of a square torus twice?

FRL-589 · Revision 1 · Open question · Adapted from the formulation of 1 Mar 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-589.html)

Markov chains › Trajectory coverage · Simple random walk on the square torus · Expected second-cover increment

The last site to be discovered has only one visit when a random walk first covers a square torus. How much longer does the same walk take to visit every site at least twice?

## Formulation

For each integer L ≥ 3, run simple random walk on the square torus (ℤ/Lℤ)² from (0,0). Each transition moves uniformly to one of the four nearest neighbors. Let Nₜ(v) count visits to v from X₀ through Xₜ, including the starting observation. For j equal to one or two, let τⱼ be the first transition count at which every site has at least j visits. Use the same path and cumulative visit counts for both stopping times.

$$
\mathbb E_{(0,0)}[\tau_2-\tau_1],\qquad \tau_j=\inf\left\{t\in\mathbb Z_{\ge0}\mid\min_v N_t(v)\ge j\right\},\quad j\in\{1,2\}
$$

Determine the asymptotic order of the expected increment as L tends to infinity, up to absolute multiplicative constants. The known upper bound is O(L²(log L)³ᐟ²). The expected first cover is asymptotic to (4/π)L²(log L)², so the two total expected cover times already share their leading term.

## What the evidence establishes

- **Ding · 15 May 2026** · [Theorem 3.2.1, Corollary 3.2.2 and Remark 3.2.2.1, PDF p. 69 and printed p. 58. See equation (1.1) for visit counts., p. 69](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2026/EECS-2026-169.pdf#page=69>) — The expected second-cover increment on the square torus is O(L²(log L)³ᐟ²). The continuous-time result counts visits at jumps. Independent mean-one holding times give the same expected increment in jump counts.
- **Abe · 19 Apr 2020** · [Theorem 1.1 on p. 2 and the first-cover background in Section 1 on p. 1, p. 2](<https://arxiv.org/pdf/1709.08151v3#page=2>) — The first-cover time on the same discrete torus has a known second-order term in probability. This result quantifies the time to the first cover.
- **Holmes & Peres · 2 Dec 2026** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2612.04666v1#page=2>) — For a fixed visit quota at every vertex, the expected total time to meet all quotas decreases as the walk's holding probability decreases uniformly.
- **Dembo et al. · Sept 2004** · [Theorem 1.1 and preceding concentration result, p. 2](<https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=2>) — The expected first cover time is asymptotic to (4/π)L²(log L)². The extra time to reach a second visit everywhere depends on which sites still have a single visit at the first cover.
- **Zhou · 1 Oct 2026** · [Introduction, Eq. (Intro.2), and discrete time on p. 5, p. 4](<https://arxiv.org/pdf/2610.01852v1#page=4>) — This preprint reports a first-cover limit law with fluctuations of order L² log L. A limit for the first cover alone does not determine the expected time between covers.

This specializes the authors' torus question to dimension two and counts the initial site as a visit, as in Ding's follow-up. The increment is a passive trajectory coverage statistic for raising a cumulative per-site sampling quota.

## Source

Siu On Chan, Qinghua Ding, Sing Hei Li · [Learning and Testing Irreducible Markov Chains via the k-Cover Time](<https://proceedings.mlr.press/v132/chan21a/chan21a.pdf#page=21>) · ALT 2021 · Section 6, final paragraph, PDF p. 21 and PMLR p. 478. Definition 4 on p. 6 defines the cover stopping time at a fixed visit quota.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-589) · [All questions](../../../README.md)
