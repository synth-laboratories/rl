# What is the exact randomized competitive ratio of general-bid AdWords and edge-weighted online bipartite matching with free disposal?

FRL-652 · Revision 1 · Open question · Adapted from the formulation of 5 May 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-652.html)

Planning › Online resource allocation · AdWords and edge-weighted matching · Randomized competitive ratio

Under small bids or vertex weights, online bipartite matching and AdWords have exact optimal competitive ratio 1 − 1/e ≈ 0.6321. Online Correlated Selection broke the greedy 1/2 barrier for both general AdWords (0.5016) and edge-weighted matching with free disposal (0.5368+), yet the tightest upper bound remains 1 − 1/e. Is 1 − 1/e achievable, or is there a strict gap?

## Formulation

In General AdWords, n offline advertisers have budgets B_i greater than 0, online impressions j = 1, …, m arrive adversarially revealing arbitrary bids b_{ij} in [0, B_i] (no small-bids restriction), and each impression is allocated irrevocably to at most one advertiser earning min(b_{ij}, remaining budget). In Edge-Weighted Online Bipartite Matching with Free Disposal, each offline vertex holds at most one edge and may freely replace its current edge with a heavier arriving edge w_{ij}. Write α_AdWords^* and α_EW^* for their optimal randomized competitive ratios.

$$
0.5016 \le \alpha_{\mathrm{AdWords}}^* \le 1 - e^{-1},\qquad 0.5368 \le \alpha_{\mathrm{EW}}^* \le 1 - e^{-1}.
$$

Determine the exact optimal randomized competitive ratios α_AdWords^* and α_EW^* for general-bid AdWords and edge-weighted online bipartite matching with free disposal, and in particular decide whether either equals 1 − 1/e or is strictly below 1 − 1/e.

## What the evidence establishes

- **Fahrbach et al. · 5 May 2020** · [Section 1, p. 3, and Section 6, p. 25, p. 3](<https://arxiv.org/pdf/2005.01929v1#page=3>) — Introduces Online Correlated Selection (OCS) and breaks the 1/2 greedy barrier for edge-weighted online bipartite matching with free disposal to 0.5086.
- **Huang et al. · 9 Sept 2020** · [Abstract and Section 1, pp. 1–4, p. 1](<https://arxiv.org/pdf/2009.04114v1#page=1>) — Breaks the 1/2 greedy barrier for general-bid AdWords via OCS primal-dual analysis, achieving 0.5016 against the 1 − 1/e upper bound.
- **Blanc & Charikar · 10 Jun 2021** · [Abstract and Section 1, pp. 1–2, p. 2](<https://arxiv.org/pdf/2106.05579v1#page=2>) — Introduces multiway OCS to raise edge-weighted online bipartite matching to 0.5368 while showing oblivious multiway OCS alone stays strictly below 1 − 1/e.

Small-bid AdWords (max b_{ij}/B_i → 0) and vertex-weighted matching are already settled at 1 − 1/e. Random-order arrivals and known-i.i.d. stochastic arrivals are separate models.

## Source

Matthew Fahrbach, Zhiyi Huang, Runzhou Tao, Morteza Zadimoghaddam · [Edge-Weighted Online Bipartite Matching](<https://arxiv.org/pdf/2005.01929v1#page=3>) · arXiv 2005.01929v1 · Section 1, p. 3, and Section 6, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-652) · [All questions](../../../README.md)
