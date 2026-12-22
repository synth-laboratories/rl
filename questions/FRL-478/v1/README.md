# Can randomization halve worst-case expert mistakes to within a square-root error?

FRL-478 · Revision 1 · Open question · Posed 27 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-478.html)

Learning theory › Sequential expert prediction · Full-information binary predictions · Worst-case expected mistakes

When the best of a set of binary predictors makes at most a specified number of mistakes, an unrestricted randomized learner needs asymptotically half the mistakes of the best deterministic learner. Can this comparison be sharpened uniformly to a square-root additive error?

## Formulation

Fix integers n≥2 and k≥0 known to the learner. In every round the adversary first supplies all n binary expert predictions. The learner sees them and past labels and chooses any probability pₜ of label 1, after which the adversary supplies the true binary label yₜ. The learner incurs expected mistake loss |pₜ−yₜ|. The resulting sequence must have some fixed expert wrong at most k times. There is no preset horizon. Let M(n,k) be the infimum over probability-valued prediction rules of worst-case cumulative expected mistake loss over all admissible finite sequences. Let M_D(n,k) denote the same optimum with pₜ restricted to {0,1}.

$$
M(n,k)\le\tfrac12M_D(n,k)+C\sqrt{M_D(n,k)}
$$

Does a single finite constant C make this inequality hold for all n≥2 and k≥0? The one-expert case is excluded because M(1,k)=M_D(1,k)=k (Theorem 9.3). The Binomial Weights bound D(n,k) is the largest integer m with 2^m≤nΣ_{j=0}^k binom(m,j), using binomial coefficients zero when j exceeds m. It is an upper bound for M_D(n,k). The question uses the actual optimal values in both terms and does not replace M_D by D.

## What the evidence establishes

- **Filmus et al. · 17 Dec 2025** · [Theorem 2.6, p. 7](<https://arxiv.org/pdf/2302.13849v4#page=7>) — Writing D for the Binomial Weights mistake bound, the authors prove M≤D/2+O(√D). For two experts the actual deterministic optimum equals D=2k+1 (see §9.1), and the square-root correction is necessary.
- **Filmus et al. · 17 Dec 2025** · [Corollary 2.7, p. 8](<https://arxiv.org/pdf/2302.13849v4#page=8>) — The optimal randomized value is one half of the actual deterministic value up to a relative error tending to zero as n+k tends to infinity.
- **Abernethy et al. · Jun 2006** · [Section 3.5, Binning and Binomial Weighting, p. 11](<https://mwarmuth.bitbucket.io/pubs/C73.pdf#page=11>) — Binning achieves half the Binomial Weights bound plus a universal constant for each fixed k and sufficiently large n. The required n depends on k.
- **Cesa-Bianchi et al. · Oct 1996** · [Theorem 5, p. 15](<https://link.springer.com/content/pdf/10.1023/A%3A1018348209754.pdf#page=15>) — For each fixed mistake budget k and sufficiently many experts, the Binomial Weights bound is within one mistake of the deterministic optimum. The required expert-count threshold depends on k.

Requiring the learner to commit weights over experts before seeing the current advice defines the proper Hedge game, with a different minimax value.

## Source

Yuval Filmus, Steve Hanneke, Idan Mehalel, Shay Moran · [Optimal Prediction Using Expert Advice and Randomized Littlestone Dimension](<https://arxiv.org/pdf/2302.13849v4#page=40>) · arXiv 2302.13849v4 · Section 10, Quantitative bounds; for the restriction n≥2 see Theorem 9.3 on p. 35, p. 40.

[Earliest verified formulation · February 2023 preprint, p. 39](<https://arxiv.org/pdf/2302.13849v1#page=39>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-478) · [All questions](../../../README.md)
