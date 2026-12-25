# Can local policy optimization under unknown transitions achieve first-order best-of-both-worlds regret and eliminate the comparator corruption penalty C(π)?

FRL-837 · Revision 1 · Open question · Adapted from the formulation of 18 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-837.html)

Exploration › First-order best-of-both-worlds policy optimization · Episodic tabular MDPs with unknown transitions and bandit loss feedback · Simultaneous √(L*(π)) adversarial and C(π)-free corrupted-stochastic PO regret

Under known transitions, log-barrier policy optimization attains simultaneous first-order √(H^2 S A L*(π)) adversarial regret and clean Õ(U + √(U C)) corrupted-stochastic regret. Under unknown transitions, best-of-both-worlds policy optimization drops to worst-case √(H^4 S^2 A T) adversarial regret and incurs an extra comparator-dependent corruption term C(π)—leaving both gaps explicitly open.

## Formulation

Consider an episodic tabular MDP (S, A, H, P, {ℓ_t}_{t=1}^T) with unknown fixed transition kernel P and bandit-feedback losses ℓ_t : S × A → [0, 1]. Policy optimization performs state-wise regularized local policy updates rather than global occupancy-measure convex optimization. Under the self-bounding corruption model V^π(s_0; ℓ_t) − V^{π*}(s_0; ℓ_t) = ∑_{s, a ≠ π*(s)} μ^π(s, a) Δ(s, a) − λ_t(π), define learner corruption C = [∑_t λ_t(π_t)]_+, comparator corruption C(π) = [∑_t λ_t(π)]_+, and comparator cumulative loss L*(π) = ∑_t V^π(s_0; ℓ_t).

$$
\mathrm{Reg}_T(\pi)\le\widetilde{O}\bigl(\mathrm{poly}(H,S,A)\sqrt{L^*(\pi)}\bigr)\ \text{(adv.)}\ \wedge\ \widetilde{O}\bigl(U+\sqrt{U C}\bigr)\ \text{(stoch., no }C(\pi)\text{)}\ \text{via PO, unknown }P.
$$

First, can a local policy optimization algorithm under unknown transitions simultaneously attain a first-order adversarial bound scaling as √(L*(π)) and logarithmic corrupted-stochastic regret? Second, under unknown transitions, can best-of-both-worlds policy optimization eliminate the extra comparator-dependent corruption term C(π) from Õ(U + √(U (C + C(π)))) (and recover fine-grained per-state gap sums instead of Δ_min^(−1)) to match the known-transition guarantee?

## What the evidence establishes

- **Jin et al. · Dec 2021** · [Section 2, p. 2, and Theorem 4.1.2, p. 8, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2021/file/abb9d15b3293a96a3ea116867b2b16d5-Paper.pdf#page=8>) — Establishes best-of-both-worlds regret in unknown-transition episodic MDPs for π = π* using global occupancy-measure FTRL rather than local state-wise policy optimization.
- **Luo et al. · 18 Jul 2021** · [Theorem 1, pp. 2–4, p. 3](<https://arxiv.org/pdf/2107.08346v1#page=3>) — Introduces dilated exploration bonuses to achieve √T adversarial policy-optimization regret under unknown transitions, without stochastic gap adaptivity or first-order loss dependence.
- **Dann et al. · 18 Feb 2023** · [Section 2, p. 2, and Section 4, Theorems 2–3 and Eqs. (3)–(4), p. 5, p. 5](<https://arxiv.org/pdf/2302.09408v1#page=5>) — Proves the first best-of-both-worlds policy optimization bounds and known-transition first-order BoBW PO via log-barrier regularization, explicitly leaving unknown-transition first-order BoBW PO and removal of C(π) open.
- **Ito et al. · 27 Oct 2025** · [Theorem 3, p. 9, p. 9](<https://arxiv.org/pdf/2510.17103v2#page=9>) — Extends stochastic-versus-adversarial adaptivity to episodic MDPs with aggregate bandit feedback, without closing first-order unknown-transition BoBW policy optimization or eliminating C(π).

Global occupancy-measure convex solvers, known-transition first-order policy optimization, purely adversarial unknown-transition bounds without stochastic adaptivity, or bounds restricted to π = π* with worst-case √T scaling do not resolve either open question.

## Source

Christoph Dann, Chen-Yu Wei, Julian Zimmert · [Best of Both Worlds Policy Optimization](<https://arxiv.org/pdf/2302.09408v1#page=5>) · ICML 2023 · arXiv 2302.09408v1 · Section 2, p. 2, and Section 4, Theorem 2 and Eq. (4), p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-837) · [All questions](../../../README.md)
