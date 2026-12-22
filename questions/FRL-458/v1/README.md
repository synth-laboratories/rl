# Can gain-dropping time replace transient time in average-reward sample complexity?

FRL-458 · Revision 1 · Open question · Posed 26 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-458.html)

Learning theory › Average-reward learning · General MDP simulator · Sample complexity

General average-reward MDPs may require navigation to the best recurrent class before any reward optimization matters. Gain-dropping time measures the occasions when a policy risks moving away from the optimal gain, while transient time also counts delays that may be harmless.

## Formulation

Consider finite MDPs with S states, A actions per state, known deterministic r(s,a) in [0,1], and a simulator returning fresh independent draws from any requested transition row Psa. Let ρ^π be the statewise expected long-run gain and ρ* its optimum. Let h* be the canonical bias of a Blackwell-optimal policy, obtained as lim_{γ↑1}(V*γ−ρ*/(1−γ)), and let ||h*||span=max_s h*(s)−min_s h*(s). Set Tdrop=max_{s,π} E_s^π Σ_{t≥0} 1{P_{sₜ,aₜ}ρ* strictly below ρ*(sₜ)}, over deterministic stationary policies. Given upper bounds H≥||h*||span and τ≥Tdrop and ε,δ in (0,1), the learner must return a deterministic stationary policy with ||ρ*−ρ^π||∞≤ε with probability ≥1−δ.

$$
N_{\mathrm{samples}}=\widetilde O\left(\frac{SA(1+H+\tau)}{\varepsilon^2}\right)
$$

Is this worst-case total number of simulator calls sufficient uniformly over all stated finite MDPs, hiding only universal constants and logarithmic factors in S, A, 1+H+τ, 1/ε and 1/δ? The authors proposed replacing the earlier transient-time parameter B with Tdrop. The target isolates the upper-bound half of that question. The additive 1 and supplied parameter bounds are explicit editorial choices.

## What the evidence establishes

- **Zurek & Chen · Dec 2024** · [Theorem 8, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/3acbe9dc3a1e8d48a57b16e9aef91879-Paper-Conference.pdf#page=9>) — Empirical discounted planning achieves a total sample bound of order SA(B+H)/ε² up to logarithms, given a bound on the optimal bias span and maximum expected transient time B.
- **Zurek & Chen · Dec 2024** · [Theorem 4, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/3acbe9dc3a1e8d48a57b16e9aef91879-Paper-Conference.pdf#page=8>) — There are general MDPs with zero Blackwell bias span for which sample complexity has linear dependence on the prescribed maximum transient time B. The lower bound is expressed through B, leaving the proposed sharper parameter to be examined.
- **Zurek & Chen · Dec 2025** · [Corollary 2.2 and discussion, p. 5](<https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf#page=5>) — For exact known dynamics, the new gain-dropping time enters a policy-loss bound and satisfies Tdrop≤B. The sharper parameter vanishes at constant gain even where B is large.
- **Zurek & Chen · 14 Nov 2026** · [Theorem 4.2, p. 7](<https://arxiv.org/pdf/2611.19566v1#page=7>) — For weakly communicating MDPs, the empirical discounted approach attains order SAH/ε² times log(SA/δ) for a supplied positive H bounding the optimal bias span, in the theorem’s precision regime. Its hypothesis implies a constant optimal gain.

This question uses a simulator. Online interaction from a single initial state gives a different access model.

## Source

Matthew Zurek, Yudong Chen · [Faster Fixed-Point Methods for Multichain MDPs](<https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf#page=13>) · NeurIPS 2025 · Appendix B, paragraph on average-reward-to-discounted reductions, p. 13.

[Original formulation · June 2025 preprint, p. 13](<https://arxiv.org/pdf/2506.20910v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-458) · [All questions](../../../README.md)
