# What is the best regret rate for kernel MDPs with trajectory comparisons?

FRL-850 · Revision 1 · Open question · Adapted from the formulation of 22 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-850.html)

Learning theory › Trajectory preferences · Smooth reward and transition models · Minimax regret exponent

PROSTO attains sublinear regret for polynomial eigendecay. The authors ask whether order-optimal regret is achievable under trajectory-only comparisons.

## Formulation

Fix H ≥ 2, a compact product state–action domain and a Matérn kernel satisfying the source assumptions. The class ℳ_k has a stage-homogeneous reward and potentially stage-dependent transition densities. The reward and each transition density as a function of the current state and action lie in the unit RKHS ball, as in Eq. (4). In each of K rounds, the learner sees the common start state and executes two policies from it. It observes both trajectories and one Bradley–Terry comparison on the difference of their latent cumulative rewards. No numerical reward is observed. Init ranges over the source’s admissible choices of start states. Weak regret sums optimal value minus the average of the two executed policy values at each start.

$$
\inf_{\mathcal A}\sup_{M\in\mathcal M_k}\sup_{\mathsf{Init}}\mathbb E[\mathfrak R_K(\mathcal A,M,\mathsf{Init})]=\widetilde\Theta(K^{\rho_{\mathrm{pref}}})
$$

Identify the power ρ_pref of the number of comparison rounds up to logarithms by matching upper and lower bounds. An algorithm may differ from PROSTO. Keep horizon, domain dimensions, smoothness, RKHS and link parameters fixed while K grows. The expected minimax formulation and Matérn specialization are editorial choices. The source specifies no conjectured exponent.

## What the evidence establishes

- **Pavlovic et al. · 25 May 2026** · [Section 4, Theorem 4.1 and Eq. (10), p. 7](<https://arxiv.org/pdf/2605.23650v2#page=7>) — PROSTO gives a high-probability cumulative weak-regret upper bound depending on kernel eigendecay, horizon and link conditioning. The paper supplies no matching minimax lower bound.
- **Hu & Simchi-Levi · 7 Nov 2026** · [Section 7, Theorems 7.1–7.2, pp. 28–30, p. 28](<https://arxiv.org/pdf/2610.34045v2#page=28>) — Identifies a matching episode exponent for a Sobolev MDP model with numerical per-step rewards. The upper bound uses those rewards directly.
- **Pásztor et al. · Dec 2024** · [Section 5, Theorem 6, PDF p. 8, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/1646e34971facbcda3727d1dc28ab635-Paper-Conference.pdf#page=8>) — Provides kernelized preference-learning guarantees at one step. The observation model omits a multi-step controlled transition process.
- **Mao et al. · Jul 2026** · [Section 2, comparison protocol, PDF p. 3, and Section 4, Theorem 4.1 and Proposition 4.2, PDF p. 8, p. 8](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/mao26a/mao26a.pdf#page=8>) — Gives general trajectory-comparison regret controlled by the dual episodic eluder dimension under realizability, completeness and link assumptions, with a linear MDP specialization. It compares against an earlier executed trajectory.

The matching exponent for Sobolev MDPs uses numerical per-step rewards. Kernel dueling bandits omit the transition process. Neither supplies the exponent under the two-trajectory oracle.

## Source

Nikola Pavlovic, Sattar Vakili, Qing Zhao · [Learning Kernel-Based MDPs from Episodic Preferential Feedback](<https://arxiv.org/pdf/2605.23650v2#page=9>) · arXiv 2605.23650v2 · Section 5, final paragraph, PDF and printed p. 9. Section 2 and Theorem 4.1.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-850) · [All questions](../../../README.md)
