# Can an oracle-efficient online algorithm achieve the minimax Õ(T^(2/3)) cumulative ℓ1-multicalibration error, closing the gap from Õ(T^(3/4))?

FRL-699 · Revision 1 · Open question · Adapted from the formulation of 23 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-699.html)

Learning theory › Online multicalibration · Adversarial binary forecasting with offline ERM oracle · Oracle-efficient cumulative l1-multicalibration error

Information-theoretic online ℓ1-multicalibration is pinned at Θ̃(T^(2/3)), and offline deterministic multicalibration is settled at Õ(ε^{−3}). Yet oracle-efficient online ℓ1-multicalibration over large or infinite group classes H currently reaches only Õ(T^(3/4)), leaving an unresolved computational–statistical gap.

## Formulation

Over T adversarial rounds, an adversary selects a context x_t in X, a randomized learner outputs a forecast p_t in [0, 1], and the adversary reveals y_t in {0, 1}. Given a (possibly exponentially large or infinite) class H ⊆ [−1, 1]^X of group weight functions, define cumulative ℓ1-multicalibration error MC_{ℓ1}(T; H) = sup_{h in H} ∑_v |∑_{t=1}^T 1{p_t = v} h(x_t)(y_t − p_t)|. An algorithm is oracle-efficient if each round makes at most poly(T, log |H|) (or poly(T, d)) calls to an offline weighted optimization oracle arg max_{h in H} ∑_{s=1}^t w_s h(x_s).

$$
\mathrm{MC}_{\ell_1}(T;\mathcal{H}):=\sup_{h\in\mathcal{H}}\sum_{v}\left|\sum_{t=1}^{T}\mathbf{1}\{p_t=v\}\,h(x_t)(y_t-p_t)\right|\le \widetilde{O}\bigl(T^{2/3}\mathrm{polylog}|\mathcal{H}|\bigr).
$$

Does there exist an oracle-efficient online algorithm making poly(T) calls per round to an offline optimization oracle over H that attains expected cumulative ℓ1-multicalibration error Õ(T^(2/3) polylog |H|), matching the information-theoretic Θ̃(T^(2/3)) rate? Or does any poly(T)-oracle algorithm suffer an unavoidable Ω(T^{2/3 + c}) (for instance Ω(T^(3/4))) oracle-complexity lower bound?

## What the evidence establishes

- **Garg et al. · 18 Jul 2023** · [Section 1, Theorem 1.1, p. 4, and Section 3, p. 20, p. 20](<https://arxiv.org/pdf/2307.08999v1#page=20>) — Initiates oracle-efficient online multicalibration and omniprediction for large function classes, obtaining initial oracle-efficient bounds and posing optimal oracle-efficient rates as open.
- **Ghuge et al. · 23 May 2025** · [Section 1, Theorems 1.1–1.2, pp. 3–4, and Section 6, p. 21, p. 21](<https://arxiv.org/pdf/2505.17365v1#page=21>) — Directly targets ℓ1-multicalibration to attain Õ(T^(2/3)) via enumeration and Õ(T^(3/4)) via an offline optimization oracle, explicitly highlighting the rate discrepancy between inefficient and oracle-efficient algorithms.
- **Collina et al. · 8 Jan 2026** · [Section 3, Theorem 1, p. 13, and Section 5, p. 48, p. 13](<https://arxiv.org/pdf/2601.05245v1#page=13>) — Proves tight Ω(T^(2/3)) and Ω̃(T^(2/3)) information-theoretic lower bounds for online multicalibration, pinning the statistical benchmark at Θ̃(T^(2/3)) and separating it from marginal calibration.
- **Noarov & Roth · 18 Jun 2026** · [Abstract, p. 1, and Section 3, Theorem 3.1, p. 12, p. 12](<https://arxiv.org/pdf/2606.20557v1#page=12>) — Resolves the deterministic batch multicalibration and omniprediction rate at Õ(ε^{−3}), leaving the online oracle-efficient Õ(T^(3/4)) vs. Θ̃(T^(2/3)) gap open.

Inefficient group-enumeration algorithms achieving Õ(T^(2/3)), batch or deterministic offline algorithms, and oracle-efficient online omniprediction algorithms that bypass ℓ1-multicalibration do not resolve oracle-efficient online ℓ1-multicalibration.

## Source

Rohan Ghuge, Vidya Muthukumar, Sahil Singla · [Improved and Oracle-Efficient Online ℓ1-Multicalibration](<https://arxiv.org/pdf/2505.17365v1#page=21>) · arXiv 2505.17365v1 · Section 1, Theorems 1.1–1.2, pp. 3–4, and Section 6, p. 21.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-699) · [All questions](../../../README.md)
