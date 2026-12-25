# What is the sharp statistical separation between explicit global reward modeling plus RL and Direct Preference Optimization under the generation–verification gap?

FRL-759 · Revision 1 · Open question · Adapted from the formulation of 3 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-759.html)

Learning theory › Explicit reward modeling versus DPO separation · Multi-step preference fine-tuning under general function approximation · Minimax suboptimality ratio under the generation–verification gap

Despite the exact KL-regularized bijection between rewards and soft-Q policies, explicit global reward modeling plus online RL empirically and structurally beats Direct Preference Optimization whenever verification is simpler than multi-step generation—and even achieves higher in-distribution validation likelihood under shared backbones. A sharp minimax separation for general function classes and stochastic MDPs remains open.

## Formulation

Consider a horizon-H autoregressive or stochastic MDP with reference policy π_ref, positive KL temperature β, reward class R, and policy class Π. Under Bradley–Terry preferences with r* in R, optimal KL-regularized policies induce soft-Q functions Q*_r in Q*_R = {Q*_r : r in R}. Given n offline preference pairs D_n, compare two-stage explicit RM+RL (fitting a global trajectory reward r̂ in R then optimizing J_{r̂, β}(π) with online rollouts) against direct or k-round iterative DPO (fitting token-level policies π̂ in Π via contrastive MLE).

$$
\frac{\mathcal{R}_{\mathrm{DPO}}}{\mathcal{R}_{\mathrm{RLHF}}}\ge\Omega\bigl(\sqrt{\mathrm{comp}(\mathcal{Q}_{\mathcal{R}}^*,H)/\mathrm{comp}(\mathcal{R})}\bigr),\quad \mathbb{E}[\mathcal{L}(\hat{r}_{\mathrm{g}})-\mathcal{L}(\hat{r}_{\mathrm{l}})]<0.
$$

Characterize the sharp minimax statistical separation—in terms of horizon H, the complexity gap between verifier class R and soft-Q generator class Q*_R, approximation error ε_app, and online rounds k—between two-stage explicit RM+RL and single-stage or iterative DPO for nonlinear function approximation and stochastic-transition MDPs, and explain theoretically why global RMs generalize better in-distribution than token-wise local DPO RMs under identical backbones.

## What the evidence establishes

- **Nika et al. · 5 Jun 2024** · [Theorems 6.1–6.2 and 7.1–7.2, pp. 8–10, and Section 8, p. 10, p. 10](<https://arxiv.org/pdf/2403.01857v2#page=10>) — Compares linear-reward RLHF against log-linear DPO in deterministic occupancy MDPs via dimension and misspecification tradeoffs, explicitly leaving general function approximation and stochastic MDPs open.
- **Xie et al. · 31 May 2024** · [Section 4, p. 12, p. 12](<https://arxiv.org/pdf/2405.21046v1#page=12>) — Analyzes online implicit-Q* preference optimization in deterministic contextual MDPs while leaving stochastic-transition MDPs open.
- **Song et al. · 16 Jul 2024** · [Section 4, pp. 5–8, and Section 7, p. 13, p. 13](<https://arxiv.org/pdf/2406.01462v2#page=13>) — Separates offline DPO from online RLHF by data coverage while noting that hybrid preference optimization still trails explicit RM+RL due to unexplained RM generalization advantages.
- **Swamy et al. · 17 Oct 2025** · [Section 4, pp. 9–11, and Appendix A.5, pp. 19–20, p. 20](<https://arxiv.org/pdf/2503.01067v2#page=20>) — Frames the generation–verification circuit-complexity gap between R and Q*_R and isolates the in-distribution global-vs-local RM likelihood gap, noting its root theoretical cause remains open.

Coverage-only separations between offline DPO and online RLHF, linear-feature deterministic-MDP comparisons without nonlinear generation–verification gaps, or purely empirical global-vs-local RM observations do not establish a general minimax separation theory.

## Source

Gokul Swamy, Sanjiban Choudhury, Wen Sun, Zhiwei Steven Wu, J. Andrew Bagnell · [All Roads Lead to Likelihood: The Value of Reinforcement Learning in Fine-Tuning](<https://arxiv.org/pdf/2503.01067v2#page=20>) · arXiv 2503.01067v2 · Section 4, pp. 9–11, and Appendix A.5, pp. 19–20, p. 20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-759) · [All questions](../../../README.md)
