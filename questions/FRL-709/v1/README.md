# Does the weighted k-server problem admit an f(k)-competitive algorithm on general metric spaces for k ≥ 3, and what is the exact randomized exponential rate on uniform metrics?

FRL-709 · Revision 1 · Open question · Adapted from the formulation of 16 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-709.html)

Planning › Weighted k-server online algorithms · General and uniform metric spaces with heterogeneous server weights · Competitive ratio

With unweighted deterministic and randomized k-server now resolved, weighted k-server stands as the flagship unsolved online metric problem. On general metrics for k ≥ 3 no f(k)-competitive algorithm is known at all, and on uniform metrics the randomized competitive ratio still spans Ω(2^k) to exp(O(k^2)).

## Formulation

Let (M, d) be a metric space and let k ≥ 2 servers have positive weights w_1, ..., w_k strictly above 0, starting at s_1^(0), ..., s_k^(0) in M. At each step t = 1, ..., T, an adversary requests a point r_t in M and the online algorithm moves some server j_t in {1, ..., k} to r_t at cost w_{j_t} d(s_{j_t}^(t-1), r_t). An algorithm is c-competitive against an oblivious adversary if its expected total cost is at most c OPT(σ) + b for every request sequence σ, with additive constant b independent of σ.

$$
\Omega(2^k)\ \le\ c_{\mathrm{rand}}^{\mathrm{unif}}(k)\ \le\ \exp\bigl(O(k^2)\bigr),\qquad c^{\mathrm{gen}}(k)\ \le\ f(k)\text{ for }k\ge 3.
$$

For every integer k ≥ 3, does there exist any finite function f(k) independent of |M| and weight ratios such that weighted k-server admits an f(k)-competitive deterministic or randomized algorithm on every metric space (or even on trees and the line)? On uniform metrics, is the optimal randomized competitive ratio 2^(Θ(k)) or 2^(ω(k)), closing Ω(2^k) against exp(O(k^2))?

## What the evidence establishes

- **Bansal et al. · 11 Apr 2017** · [Section 1, p. 6, Theorem 3.5, p. 12, and Section 7, p. 31, p. 6](<https://arxiv.org/pdf/1704.03318v1#page=6>) — Proves a doubly exponential 2^(2^(k-O(1))) lower bound for deterministic weighted k-server on uniform metrics matching upper bounds, while highlighting general metrics for k at least 3 as a major open problem.
- **Ayyadevara et al. · 9 Oct 2024** · [Section 1, Theorems 1–3, pp. 3–4, and Section 5, p. 13, p. 13](<https://arxiv.org/pdf/2410.06485v1#page=13>) — Introduces the WkS-SPC and WkS-RSP decomposition on uniform metrics, proves an Ω(2^k) randomized lower bound with an exp(O(k^2)) algorithm for one relaxation, and leaves closing the exponential gap open.
- **Bijoy et al. · 16 Jul 2025** · [Section 1, Theorem 1, p. 3, and Section 7, p. 13, p. 13](<https://arxiv.org/pdf/2507.12130v1#page=13>) — Breaks the doubly exponential barrier on uniform metrics with an exp(O(k^2))-competitive randomized algorithm, leaving the gap to Ω(2^k) and general metric spaces for k at least 3 open.

Constant-competitive algorithms restricted to k = 2 servers, resource-augmentation bounds giving the online algorithm extra servers or reduced weights, or competitive ratios growing with |M| or the maximum weight ratio do not resolve the problem.

## Source

Adithya Bijoy, Ankit Mondal, Ashish Chiplunkar · [Weighted k-Server Admits an Exponentially Competitive Algorithm](<https://arxiv.org/pdf/2507.12130v1#page=13>) · arXiv 2507.12130v1 · Section 1, p. 3, and Section 7, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-709) · [All questions](../../../README.md)
