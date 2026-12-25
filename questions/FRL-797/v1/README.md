# What structural conditions are necessary for pretrained value adaptation, and can online adaptation avoid linear misspecification regret and close the dH scaling gap?

FRL-797 · Revision 1 · Open question · Adapted from the formulation of Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-797.html)

Learning theory › Pretrained value adaptation without offline data retention · Dataset-free offline-to-online RL with Bellman-complete general function approximation · Necessary transfer conditions, o(H K τ) misspecification robustness and sharp dH scaling

In dataset-free offline-to-online value adaptation with general function approximation, uniform accuracy of a pretrained Q-function cannot beat learning from scratch, whereas β-separable value gaps allow O2O-LSVI to scale with the inaccuracy occupancy ρ—at the cost of a linear Õ(H K τ) misspecification floor and an extra Õ(d H) gap. Necessary conditions, misspecification robustness, and sharp horizon–dimension scaling remain open.

## Formulation

A learner receives only an imperfect pretrained value function Q̃_ref without retaining the offline dataset, and adapts over K online episodes in a Bellman-complete class F with generalized Eluder dimension d_F. Under β-separable gaps |Q*_h(s, a) − Q_{ref, h}(s, a)| in {0} ∪ [β, H], inaccuracy occupancy ρ = sup_{π, h} P_{d_h^π}(Q_{ref, h} ≠ Q*_h), and uniform misspecification |Q̃_ref − Q_ref| ≤ τ ≤ β/2, O2O-LSVI attains regret Õ(min{H^4 d_F log(N_F N_B)/β + H^2 √(ρ K d_F log(N_F N_B)), H^2 √(K d_F log(N_F N_B))} + H K τ), leaving an Õ(d H) gap against Ω(H^3 d^2 / ε^2) and a linear H K τ floor.

$$
\mathrm{Reg}(K)=\widetilde{O}\Bigl(\min\Bigl\{\frac{\mathrm{poly}(H,d_{\mathcal{F}})}{\beta}+\sqrt{\rho H^3 d^2 K}+o(HK\tau),\ \sqrt{H^3 d^2 K}\Bigr\}\Bigr)\quad\text{for unknown }\tau>0.
$$

Resolve three open gaps for dataset-free pretrained value adaptation: (1) characterize necessary and sufficient structural conditions on (Q̃_ref, Q*) that beat the pure-online Ω(H^3 d^2 / ε^2) lower bound beyond exact β-separability; (2) for unknown small misspecification τ strictly above 0, avoid the linear Õ(H K τ) regret floor and gracefully revert to pure-online Õ(√(H^3 d^2 K)) regret; and (3) close the remaining Õ(d H) horizon-and-dimension gap via variance-aware value adaptation.

## What the evidence establishes

- **Wagenmaker & Pacchiano · 9 Nov 2022** · [Sections 3–4, pp. 5–10, p. 6](<https://arxiv.org/pdf/2211.04974v1#page=6>) — Analyzes leveraging offline datasets in online RL through dataset-retained exploration costs rather than dataset-free pretrained value functions.
- **Li et al. · Dec 2023** · [Theorems 1–2, pp. 4–8, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2023/file/ade04fd4f26263f86b47ffb535c4cafb-Paper-Conference.pdf#page=5>) — Proves tabular reward-agnostic hybrid RL speedups when offline data are retained, without addressing general function-approximation value adaptation.
- **Nakamoto et al. · 20 Jan 2024** · [Theorem 6.1, pp. 5–7, p. 6](<https://arxiv.org/pdf/2303.05479v4#page=6>) — Studies calibrated Q-function pretraining for online fine-tuning while retaining offline data and assuming offline-calibrated value bounds.
- **Li & Zhang · 7 Oct 2026** · [Theorem 4.1, p. 6, Theorem 6.2 and Remarks 6.4–6.5, pp. 11–12, and Theorem A.2, p. 18, p. 11](<https://arxiv.org/pdf/2604.13966v2#page=11>) — Proves uniform accuracy cannot beat pure online RL, establishes O2O-LSVI under β-separable gaps, and explicitly leaves necessary transfer conditions, removing the Õ(H K τ) floor, and closing the Õ(d H) gap open.

Hard-switching certification intervals that permanently lock into Õ(H K τ) bias for 0 strictly below τ ≤ β/2, algorithms requiring retained offline replay datasets, or tabular dynamics-transfer bounds do not resolve dataset-free general-function-approximation value adaptation.

## Source

Shangzhe Li, Weitong Zhang · [Provably Efficient Offline-to-Online Value Adaptation with General Function Approximation](<https://arxiv.org/pdf/2604.13966v2#page=18>) · arXiv 2604.13966v2 · Appendix A, Theorem A.2 and Remarks A.3–A.4, p. 18, and Section 6.1, Remarks 6.4–6.5, pp. 11–12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-797) · [All questions](../../../README.md)
