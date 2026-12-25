# Can agnostic policy learning in rank-d Low-Rank MDPs under hybrid resets achieve poly(d) sample complexity via policy emulators?

FRL-731 · Revision 1 · Open question · Adapted from the formulation of 7 Apr 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-731.html)

Exploration › Agnostic RL in Low-Rank MDPs under hybrid resets · Rank-d Low-Rank MDPs with μ-resets plus local simulator · Agnostic sample complexity in poly(d)

Agnostic policy learning in rank-d Low-Rank MDPs requires exp(Ω(d)) online episodes, whereas hybrid resets (exploratory μ-resets plus local-simulator resets) achieve poly(S) sample complexity in Block MDPs via policy emulators. Although compact policy emulators exist for all pushforward-coverable MDPs including Low-Rank MDPs, whether an algorithm can learn them in poly(d) samples remains open.

## Formulation

Consider an episodic finite-horizon rank-d Low-Rank MDP M = (X, A, P, R, H, d_1) with unknown feature factorization P_h(x' | x, a) = ⟨φ_h*(x, a), μ_h*(x')⟩ and an arbitrary finite policy class Π (agnostic setting: π* need not lie in Π). Under hybrid reset access, the learner can both roll out from an exploratory distribution μ = {μ_h}_{h=1}^H with bounded pushforward concentrability C_push(μ; M) = max_{h, x, a, x'} P_{h-1}(x' | x, a) / μ_h(x') and reset to any previously visited state x in X. The goal is to return π̂ with V^M(π̂) ≥ max_{π in Π} V^M(π) − ε with probability at least 1 − δ.

$$
N_{\mathrm{agnostic}}^{\mathrm{hybrid}}(\varepsilon,\delta)\le \mathrm{poly}\bigl(d,|\mathcal{A}|,H,C_{\mathrm{push}}(\mu;M),\log|\Pi|,\varepsilon^{-1},\log(\delta^{-1})\bigr).
$$

Can an algorithm with hybrid reset access construct a compact policy emulator and achieve poly(d, |A|, H, C_push, log |Π|, ε^(−1), log(1/δ)) sample complexity for agnostic policy learning in general rank-d Low-Rank MDPs, extending Block-MDP emulator learning beyond disjoint latent emission supports?

## What the evidence establishes

- **Dann et al. · 22 Jun 2021** · [Section 3, Theorems 1–2, pp. 7–8, p. 7](<https://arxiv.org/pdf/2106.11519v1#page=7>) — Proves agnostic RL in rank-d Low-Rank MDPs under standard online access requires exp(Ω(d)) episodes and is achievable in exp(O(d)).
- **Jia et al. · 9 Oct 2023** · [Section 3, Theorem 1, p. 8, p. 8](<https://arxiv.org/pdf/2310.06113v1#page=8>) — Characterizes agnostic RL with a generative model via spanning capacity, which can be arbitrarily larger than rank d and pushforward concentrability.
- **Krishnamurthy et al. · 7 Apr 2025** · [Theorems 2–4, pp. 7–9, Section 7, p. 22, and Appendix C, p. 36, p. 22](<https://arxiv.org/pdf/2504.05405v1#page=22>) — Proves hybrid resets yield poly(S, A, H, C_push, log |Π|, ε^(−1)) agnostic learning in Block MDPs via policy emulators, proves compact emulators exist for pushforward-coverable MDPs, and leaves poly(d) Low-Rank MDP learning open.
- **Li · 7 Aug 2026** · [Theorems 1–3, pp. 2–3, p. 2](<https://arxiv.org/pdf/2608.07772v1#page=2>) — Proves μ-resets alone suffer exp(Ω(H)) or exp(Θ(√H)) lower bounds even under policy realizability, confirming hybrid resets as the remaining candidate protocol to beat exponential barriers.

Algorithms restricted to Block MDPs with disjoint latent supports, realizable value- or model-class assumptions, generative-model bounds scaling with spanning capacity rather than d, or exp(O(d)) online algorithms do not resolve poly(d) hybrid-reset agnostic RL in Low-Rank MDPs.

## Source

Akshay Krishnamurthy, Gene Li, Ayush Sekhari · [The Role of Environment Access in Agnostic Reinforcement Learning](<https://arxiv.org/pdf/2504.05405v1#page=22>) · arXiv 2504.05405v1 · Section 7, p. 22, and Appendix C, p. 36.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-731) · [All questions](../../../README.md)
