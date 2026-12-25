# What is the sharp minimax sample complexity of Λ_B-stable low-rank PSRs, and is polynomial-sample online PSR learning possible without prior knowledge of core test sets?

FRL-741 · Revision 1 · Open question · Adapted from the formulation of 29 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-741.html)

Partial observability › Minimax PSR sample complexity and core-test discovery · Episodic Λ_B-stable rank-d_PSR Predictive State Representations · Minimax episode complexity with known and unknown core tests

Under Λ_B-stability and known core test sets {U_h}, OMLE and Explorative E2D learn rank-d_PSR Predictive State Representations in Õ(d_PSR A U_A H^2 Λ_B^2 log N_Θ / ε^2) episodes. Yet matching PSR minimax lower bounds in (d_PSR, U_A, Λ_B) are unknown—and every online PSR algorithm assumes core test sets {U_h} are handed to the learner a priori.

## Formulation

Consider an episodic finite-horizon rank-d_PSR Predictive State Representation class Θ over horizon H, actions A, and observations O with core test sets {U_h}_{h=1}^H (having action-sequence counts U_A = max_h |U_{A,h}| and test length at most m), optimistic covering number N_Θ, total reward in [0, 1], and Λ_B-stable B-operators satisfying ‖B_{H:h} v‖_Π ≤ Λ_B ‖v‖_1 for all v in the predictive-state span. The learner interacts online to output an ε-optimal policy.

$$
T^*_{\mathrm{PSR}}=\widetilde{\Theta}\!\left(d_{\mathrm{PSR}}^{\alpha_1}A^{\alpha_2}U_A^{\alpha_3}H^{\alpha_4}\Lambda_B^{\alpha_5}(\log\mathcal{N}_{\Theta})^{\alpha_6}\varepsilon^{-2}\right),\quad \text{unknown }\{U_h\}.
$$

First, with known {U_h}, what are the exact minimax exponents (α_1, ..., α_6) in (d_PSR, A, U_A, H, Λ_B, log N_Θ)—specifically, are the quadratic Λ_B^2 and multiplicative d_PSR U_A log N_Θ factors tight for general non-POMDP PSRs? Second, when core test sets {U_h} are unknown (only rank, U_A, test length m, and Λ_B-stability hold), can online exploration learn an ε-optimal policy in poly(d_PSR, A, U_A, Λ_B, H, log N_Θ, ε^(−1)) episodes without A^m test enumeration?

## What the evidence establishes

- **Zhan et al. · 13 Aug 2022** · [Section 2.1.1, p. 8, and Section 3, p. 8](<https://arxiv.org/pdf/2207.05738v3#page=8>) — Proves the first polynomial PAC bound for α_psr-regular PSRs via CRANE with large polynomial exponents, explicitly assuming core test sets U_h are known in advance.
- **Liu et al. · 23 Nov 2022** · [Section 1, Challenge 2, p. 5, and Section 4, p. 5](<https://arxiv.org/pdf/2209.14997v3#page=5>) — Establishes OMLE sample complexity for well-conditioned PSRs under the SAIL condition using known core tests, without matching minimax PSR lower bounds.
- **Chen et al. · 16 Dec 2022** · [Table 1, p. 2, and Section 4, Theorems 9–10, pp. 9–11, p. 9](<https://arxiv.org/pdf/2209.14990v2#page=9>) — Introduces Λ_B-stability and sharpens known-core-test PSR sample complexity to Õ(d_PSR A U_A H^2 Λ_B^2 log N_Θ / ε^2) via OMLE, E2D, and MOPS, without matching PSR lower bounds or unknown-core-test discovery.
- **Huang et al. · May 2024** · [Section 4, Remark 1 and Theorem 1, p. 7, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2024/file/cbfa01fae7875353d954429795d954f5-Paper-Conference.pdf#page=7>) — Develops UCB-type online and offline PSR algorithms with last-iterate guarantees, still requiring known core test sets and leaving sharp minimax lower bounds open.

Lower bounds restricted to tabular weakly-revealing POMDPs rather than general Λ_B-stable PSRs, oracle-free runtime questions for fixed known core tests, or algorithms that enumerate all A^m length-m tests do not resolve these questions.

## Source

Fan Chen, Yu Bai, Song Mei · [Partially Observable RL with B-Stability: Unified Structural Condition and Sharp Sample-Efficient Algorithms](<https://arxiv.org/pdf/2209.14990v2#page=9>) · arXiv 2209.14990v2 · Table 1, p. 2, and Section 4, Theorems 9–10, pp. 9–11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-741) · [All questions](../../../README.md)
