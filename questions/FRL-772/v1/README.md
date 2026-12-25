# Does Value-Equivalent Sampling admit a prior-independent uniform information-ratio bound, and what minimal policy set suffices for capacity-limited Proper Value Equivalence?

FRL-772 · Revision 1 · Open question · Adapted from the formulation of 4 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-772.html)

Learning theory › Information ratios and minimal policy sets for Value-Equivalent world models · Capacity-limited episodic model-based RL under rate-distortion and Proper Value Equivalence · Uniform information-ratio bound Γ_k ≤ Γ and minimal sufficient policy set |Π| ≪ |Π_det|

Capacity-limited model-based RL via Value-Equivalent Sampling (VSRL) achieves rate-distortion Bayesian regret bounds contingent on an unproved uniform upper bound Γ_k ≤ Γ on the episodic information ratio, while Proper Value Equivalence currently certifies optimal planning only when enforced over all |A|^(|S|) deterministic policies. Establishing unconditional uniform information-ratio bounds and minimal sufficient policy sets Π ≪ Π_det remains open.

## Formulation

When the true MDP M* exceeds an agent's representational capacity R bits, Proper Value Equivalence (PVE) defines a surrogate M̃ satisfying V_{M̃}^π = V_{M*}^π for all π in Π, certifying optimal planning when Π = Π_det. At episode k, VSRL targets a lossy compressed model M̃_k minimizing mutual information I_k(M*; M̃) subject to value-equivalence distortion E_k[d_{Π,V}(M*, M̃)] ≤ D (or distortion-rate D_1(R) under R bits), achieving Bayesian regret √(Γ K R_1^{Π,V}(D)) + 2 K H √D under an assumed uniform bound Γ_k ≤ Γ on the episodic information ratio Γ_k := E_k[V*_{M̃_k,1} − V^{π^(k)}_{M̃_k,1}]^2 / I_k(M̃_k; H_{k+1} | H_k).

$$
\mathrm{BayesRegret}(K)\le\sqrt{\Gamma K R_1^{\Pi,\mathcal{V}}(D)}+2KH\sqrt{D},\qquad \Gamma_k\le\Gamma\ (\Gamma\lesssim H^2)\ \text{and }|\Pi|\ll|\Pi_{\mathrm{det}}|.
$$

First, prove an unconditional prior-independent uniform upper bound Γ_k ≤ Γ on the VSRL episodic information ratio across episodes (conjectured Γ ≲ H^2 for the Q*-distortion bottleneck in tabular MDPs) and extend it beyond tabular priors. Second, characterize the minimal (possibly adaptively collected) policy set Π ≪ Π_det of size poly(|S|) or poly(d) that preserves ε-optimal planning under approximate Proper Value Equivalence.

## What the evidence establishes

- **Arumugam & Van Roy · 30 Oct 2022** · [Theorems 2–5, Corollaries 1–4, pp. 8–10, and Section 6, p. 11, p. 11](<https://arxiv.org/pdf/2206.02072v2#page=11>) — Derives rate-distortion and capacity-limited Bayesian regret bounds for VSRL (including the d_{Q*} tightening in Theorem 5) while explicitly leaving uniform bounds Γ_k ≤ Γ on the information ratio open.
- **Grimm et al. · 13 Dec 2021** · [Corollary 1, p. 4, Section 5, p. 9, and Section 7, p. 10, p. 10](<https://arxiv.org/pdf/2106.10316v2#page=10>) — Eliminates value-class specification via Proper Value Equivalence on Π_det and explicitly leaves performance guarantees for smaller policy sets Π and approximate PVE open.
- **Grimm et al. · Dec 2020** · [Proposition 2, p. 5, and Section 7, p. 9, p. 9](<https://papers.nips.cc/paper/2020/file/3bb585ea00014b0e3ebe4c6dd165a358-Paper.pdf#page=9>) — Introduces order-one value equivalence and raises how capacity-limited value-equivalent objectives interact with learned state representations.
- **Arumugam & Van Roy · 4 Jun 2022** · [Sections 3–4, pp. 3–5, p. 4](<https://arxiv.org/pdf/2206.02025v1#page=4>) — Connects rate-distortion theory to value-equivalence distortion functions without proving unconditional episodic information-ratio bounds.

Uncompressed posterior-sampling information-ratio bounds (D = 0), exact PVE guarantees requiring the full deterministic policy class Π_det, or approximate value-equivalence tolerances for fixed unadapted (Π, V) pairs do not resolve uniform VSRL information ratios or minimal sufficient policy sets.

## Source

Dilip Arumugam, Benjamin Van Roy · [Deciding What to Model: Value-Equivalent Sampling for Reinforcement Learning](<https://arxiv.org/pdf/2206.02072v2#page=11>) · NeurIPS 2022 · arXiv 2206.02072v2 · Sections 5.1–5.3, Theorems 2–5 and Corollaries 1–4, pp. 8–10, and Section 6, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-772) · [All questions](../../../README.md)
