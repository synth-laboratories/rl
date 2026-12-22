# Can information-directed top-two sampling attain the optimal best-set sample rate?

FRL-350 · Revision 1 · Open question · Posed 11 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-350.html)

Exploration › Pure exploration · Gaussian bandits · Fixed-confidence sample count

The top-two rule can adapt how it chooses between a pair of contested arms according to their sampling effort. Does that single-arm result carry over to identifying the full set of best arms?

## Formulation

There are K independent Gaussian arms with known common variance σ², distinct unknown means θᵢ and target size k from 2 to K−1. Let pᵢ(t) and θ̂ᵢ(t) be empirical sampling proportions and means. Initialize with one observation per arm and independent flat priors. In TTTS-IDS draw a posterior top-k set S, then draw until a different set U appears. Take i∈S∖U and j∈U∖S by choosing the smallest index of each difference. Pull i with probability pⱼ(t)/(pᵢ(t)+pⱼ(t)) and j otherwise. Stop when t times the smallest Cᵢⱼ(p(t),θ̂(t)) across the empirical top-k set and its complement exceeds log(Ct^α/δ), α above one. Here Cᵢⱼ(p,θ)=(θᵢ−θⱼ)²pᵢpⱼ/[2σ²(pᵢ+pⱼ)], interpreted as zero when both proportions vanish. Recommend the empirical top-k set at stopping.

$$
\limsup_{\delta\downarrow0}\frac{\mathbb E_\theta[\tau_\delta]}{\log(1/\delta)}\le\frac1{\max_{p\in\Delta_K}\min_{i\in S^*,j\notin S^*}C_{ij}(p,\theta)}
$$

Here S* is the true top-k set and Δ_K is the probability simplex. Fix α above one and a sufficiently large constant C=C(α,K) as in Wang et al. (2022), Lemma 4.1. The question concerns the expected stopping coefficient for every distinct-mean instance, with probability of correct termination at least 1−δ. The empirical top-set ties use arm index. Taking the lowest-index pair is an editorial instantiation of the arbitrary pair choice allowed by Algorithm 3.

## What the evidence establishes

- **You et al. · 17 Jul 2023** · [Theorem 1 and Lemma 2, p. 4](<https://arxiv.org/pdf/2205.12086v3#page=4>) — The reciprocal of the maximin information quantity is the asymptotic fixed-confidence complexity for top-k identification. The optimal sampling allocation is unique.
- **Wang et al. · 24 May 2022** · [Lemma 4.1 and Theorem 4.2, p. 8](<https://arxiv.org/pdf/2205.12086v1#page=8>) — The logarithmic threshold controls wrong recommendations at finite stopping for any sampling rule for general top-k. The FWGA tracking algorithm attains a stopping coefficient at most α times the information lower bound, with tunable α just above one.
- **You et al. · 17 Jul 2023** · [Theorem 6, Gaussian best-arm identification, p. 9](<https://arxiv.org/pdf/2205.12086v3#page=9>) — For one best arm, the proposed adaptive top-two selection rule attains the sharp expected sample coefficient with the logarithmic stopping rule.
- **Qin & You · 27 May 2025** · [Theorem 5, Section 3.6; Section 5, pp. 25–26, p. 22](<https://arxiv.org/pdf/2310.19319v3#page=22>) — The later operations-research article establishes strong convergence of TTTS-IDS allocations for Gaussian single-best-arm identification and supplies a sufficient condition for general pure-exploration queries. The top-k rule is evaluated numerically.

Directly optimizing and tracking an allocation, or proving a posterior convergence rate alone, would change the requested sampling rule or guarantee.

## Source

Wei You, Chao Qin, Zihao Wang, Shuoguang Yang · [Information-Directed Selection for Top-Two Algorithms](<https://arxiv.org/pdf/2205.12086v3#page=12>) · arXiv 2205.12086v3 (COLT 2023 full version) · Section 6, Conclusion, extending Theorem 6 from k=1 to k larger than one, p. 12.

[Original formulation · February 2023 preprint, p. 10](<https://arxiv.org/pdf/2205.12086v2#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-350) · [All questions](../../../README.md)
