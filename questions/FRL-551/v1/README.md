# What does one fixed location cost in a tightly packed bandit?

FRL-551 · Revision 1 · Open question · Adapted from the formulation of 20 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-551.html)

Exploration › Decentralized bandits · One-dimensional rewards with proximity collisions · Projected configuration gap

In a multiplayer bandit with proximity collisions, the value of sampling a location depends on where everyone else can play. For a one-dimensional tent reward, is the cost of using an interior location exactly its distance from the optimal lattice times the reward slope?

## Formulation

Set x₀=1/2 and N=2m+1 for an integer m≥1. Choose positive L and ρ such that Nρ≤min{1/(4L),1/4}. Set μ(z)=max{0,1−L|z−x₀|} on [0,1]. A placement X=(x₁,…,x_N) of N agents is strict if all pairwise distances exceed ρ. Its value is F(X)=∑ᵢμ(xᵢ), and OPT is the supremum of F over strict placements. For ε≥0, let Pε be the closure in [0,1] of all locations appearing in a strict placement of value at least OPT−ε. Define Δproj(x)=inf{ε≥0:x∈Pε}.

$$
\Delta_{\mathrm{proj}}(x)=L\min_{j\in\{-m,\ldots,m\}}|x-x_0-j\rho|\quad\text{if }|x-x_0|<(m+1/2)\rho
$$

Does the stated equality hold for every interior point and every admissible m, L, and ρ? The minimum gives the distance from x to the nearest location in the centered lattice. The authors prove the upper bound in this region. The matching lower bound must account for arbitrary strict placements whose coordinates approach x.

## What the evidence establishes

- **Rege et al. · 20 Dec 2026** · [Example C.6, Benchmark and Points inside the cluster (starting on p. 21), p. 22](<https://arxiv.org/pdf/2612.32709v1#page=22>) — The supremum is N−Lρm(m+1). A translated lattice approached by strict placements gives an upper bound on the infimum defining the gap. Equality would require the matching lower bound.
- **Rege et al. · 20 Dec 2026** · [Lemma C.3, marginal-value lower bound (starts on p. 20), p. 21](<https://arxiv.org/pdf/2612.32709v1#page=21>) — Deleting the forced location gives the lower bound OPT for N agents minus OPT for N−1 agents minus μ(x). This bound can vanish at interior locations a positive distance from the lattice.
- **Rege et al. · 20 Dec 2026** · [Example C.5, N isolated sites, p. 21](<https://arxiv.org/pdf/2612.32709v1#page=21>) — For points within the support of one of N isolated tent peaks, the projected gap equals the slope times the distance to that peak. The proof uses the independent spacing of the support regions.
- **Rege et al. · 20 Dec 2026** · [Theorem 5.2 and Definition 5.1, p. 5](<https://arxiv.org/pdf/2612.32709v1#page=5>) — Under the placement solver and movement assumptions of ConfigZoom, equality would bound the fine-scale covering number in this example. For sufficiently large horizons that would yield a regret upper bound of order √T up to logarithms.

The question concerns the interior of one odd-sized cluster and uses the strict separation benchmark throughout. The centered lattice serves as a limiting placement. The result would determine the fine-scale profile for this example.

## Source

Amit Kiran Rege, Sourav Chakraborty, Lijun Chen · [Decentralized Lipschitz Bandits with Proximity Collisions](<https://arxiv.org/pdf/2612.32709v1#page=23>) · arXiv 2612.32709v1 · Appendix C, Example C.6, final paragraph of Profile and rates (setup pp. 21–22), p. 23.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-551) · [All questions](../../../README.md)
