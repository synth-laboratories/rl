# What is the exact randomized competitive ratio of online minimum-cost metric matching on general metrics between Ω(log n) and O(log^2 n), and on the line between Ω(√log n) and O(log n)?

FRL-710 · Revision 1 · Open question · Adapted from the formulation of 21 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-710.html)

Planning › Online metric bipartite matching · General n-point metrics and the 1D line against oblivious adversaries · Competitive ratio

After more than three decades, online minimum-cost metric matching against an oblivious adversary remains stuck between Ω(log n) and O(log^2 n) on general n-point metrics and between Ω(√log n) and O(log n) on the real line, while deterministic general-metric matching remains stuck at 2n − 1.

## Formulation

Let (M, d) be a metric space with n fixed servers S = {s_1, ..., s_n} ⊆ M. Requests R = (r_1, ..., r_n) arrive one by one online; upon arrival of r_t, the algorithm must immediately and irrevocably match r_t to an unmatched server π(t) in S at cost d(r_t, π(t)). Let OPT(S, R) be the offline minimum-cost perfect matching, and let c_rand(n), c_det(n), and c_rand^line(n) denote worst-case oblivious-adversary randomized, deterministic, and 1D-line randomized competitive ratios.

$$
\Omega(\log n)\ \le\ c_{\mathrm{rand}}(n)\ \le\ O(\log^2 n),\qquad \Omega\!\bigl(\sqrt{\log n}\bigr)\ \le\ c_{\mathrm{rand}}^{\mathrm{line}}(n)\ \le\ O(\log n).
$$

Does general-metric randomized online matching admit an O(log n)-competitive algorithm bypassing hierarchical tree-embedding distortion, or does an Ω(log^2 n) lower bound hold? On the real line, what is the tight rate between Ω(√log n) and O(log n), and does any deterministic algorithm achieve o(n) competitiveness on general metrics?

## What the evidence establishes

- **Raghvendra · 20 Mar 2018** · [Abstract, p. 1, and Section 1, pp. 2–3, p. 1](<https://arxiv.org/pdf/1803.07206v1#page=1>) — Tightens the analysis of the deterministic Robust Matching Algorithm on the real line to Θ(log n), setting the standing upper bound on line metrics.
- **Gupta et al. · 19 Apr 2019** · [Section 1, p. 1, and Section 5, p. 12, p. 12](<https://arxiv.org/pdf/1904.09284v1#page=12>) — Achieves O((log log log n)^2) competitiveness under i.i.d. stochastic arrivals while highlighting the long-standing adversarial O(log n) general-metric conjecture.
- **Peserico & Scquizzato · 31 Dec 2020** · [Abstract, p. 1, and Section 2, p. 2, p. 2](<https://arxiv.org/pdf/2012.15593v1#page=2>) — Proves the first super-constant Ω(√log n) randomized oblivious-adversary lower bound for online metric matching on the real line.
- **Gor et al. · 21 Sept 2026** · [Section 1, pp. 2–3, and Theorem 1, p. 3, p. 2](<https://arxiv.org/pdf/2609.25292v1#page=2>) — Achieves O(log Δ log log Δ) competitiveness on Δ-ary HSTs in the reassignment framework while confirming that O(log^2 n) versus Ω(log n) remains open on general metrics.

Stochastic i.i.d. arrival models, restricted Δ-ary HST metrics without general-metric embedding loss, or reassignment models that allow revoking prior matches do not close the adversarial online metric matching gaps.

## Source

Parth Gor, Sourya Roy, Kasturi Varadarajan · [Near-Optimal Online Metric Matching on Δ-ary HST](<https://arxiv.org/pdf/2609.25292v1#page=2>) · arXiv 2609.25292v1 · Section 1, pp. 2–3, and Theorem 1, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-710) · [All questions](../../../README.md)
