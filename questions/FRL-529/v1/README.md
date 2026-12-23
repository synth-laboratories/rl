# Can source data scale quadratically with a state-dependent task shift?

FRL-529 · Revision 1 · Open question · Adapted from the formulation of 29 May 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-529.html)

Representation learning › Transfer learning · A shared low-rank representation with state-dependent shifts · Source sample count and online target regret

A target task can reuse representations from earlier tasks even if a different source task explains each possible next state. The known guarantee pays cubically in the largest coefficient in these state-specific linear combinations before the learner starts collecting target experience.

## Formulation

Use Assumptions 2.1–2.2 and 3.1–3.3 of Agarwal et al. The learner faces K source MDPs and a target MDP on common layered state spaces, a finite action set of size A and horizon H. Their unknown transition kernels factor as φ_h(s,a)ᵀμ_{k,h}(s′) with a common d-dimensional feature map and separate transition measures. Source features and measures lie in the stated normalized, finite realizable classes Φ and Υ_k. In every source and at each stage, a policy reaches a feature covariance with minimum eigenvalue at least ψ. The target reward is supplied and bounded in [0,1]. For each stage and next state s′, target μ_{target,h}(s′) is a signed linear combination of source μ_{k,h}(s′) with coefficients α_{k,h}(s′). Write α_max for the maximum absolute coefficient and ᾱ for max_h ∑_k max_{s′}|α_{k,h}(s′)|. Use simultaneous public upper bounds a ≥ max(1,α_max) and b ≥ max(1,ᾱ) for one common set of coefficients. First the learner may query independent next states in source simulators at state-action-stage triples and collect source episodes as in the original pretraining protocol. It then learns through T ordinary target episodes and has no further source access.

$$
N_{\rm per\ source}\le\widetilde O\!\left(A^4a^2d^5H^7K^2T\psi^{-2}\,[\log(|\Phi|/\delta)+K\log|\Upsilon|]\right),\qquad R_{\rm target}(T)\le\widetilde O\!\left(bH^2d^{3/2}\sqrt{T\log(1/\delta)}\right)
$$

Is there one algorithm with both bounds for all such inputs and δ in (0,1/2), measuring regret against a target-optimal policy with probability at least 1−δ? Here |Υ| is the largest transition-measure class size among the sources. Count each source reset query at one stage as a call. A separate allowance of Õ(A⁹d¹⁶H²²ψ⁻⁴ log(|Φ||Υ|/δ)) exploratory episodes per source is available for the initial reward-free learning phase. After that phase charge every transition, including those used to reach a state before a reset, to the displayed budget of its source.

## What the evidence establishes

- **Agarwal et al. · Jul 2023** · [Theorem 3 and its proof on pp. 54–55, p. 8](<https://proceedings.mlr.press/v195/agarwal23b/agarwal23b.pdf#page=8>) — Theorem 3 states the target regret with cubic dependence on the largest coefficient, using the paper’s count of generative accesses per source. Appendix I describes the separate exploratory policy phase and the cross-source queries.
- **Sam et al. · Dec 2024** · [Appendix G, Assumption 8 and Theorem 12, p. 33](<https://proceedings.neurips.cc/paper_files/paper/2024/file/c3fa3a7d50b34732c6d08f6f66380d75-Paper-Conference.pdf#page=33>) — For the pointwise span model, the authors show that distinguishing two source instances and identifying their differing target feature representations can require quadratically many source samples. This does not establish sufficiency at the stated target regret.
- **Sam et al. · Dec 2024** · [Appendix G, Theorem 14, with Definition 5 on p. 35, p. 37](<https://proceedings.neurips.cc/paper_files/paper/2024/file/c3fa3a7d50b34732c6d08f6f66380d75-Paper-Conference.pdf#page=37>) — A quadratic dependence is possible for a different coefficient defined using bases of subspaces. The algorithm estimates individual state–action pairs in a tabular model and relies on spectral regularity.
- **Agarwal et al. · Jul 2023** · [Theorem 7, Assumptions 4.1–4.2 and detailed bound in the proof on pp. 55–56, p. 11](<https://proceedings.mlr.press/v195/agarwal23b/agarwal23b.pdf#page=11>) — With positive raw-state occupancy in every source and bounded target occupancy density, the authors’ online-source bound has a quadratic coefficient term and an additional inverse raw-reachability factor. The target question keeps the weaker source feature-covariance assumption.
- **Bose et al. · 19 Feb 2024** · [Theorem 1 and Algorithm 1, p. 7](<https://arxiv.org/pdf/2402.12570v1#page=7>) — An offline source transfer error bound varies with the effective occupancy density of fixed data. This bound leaves the source design and online target regret tradeoff in the question unspecified.

The authors ask for matching structural dependence. This version targets a quadratic factor in a, under explicit per-transition accounting. The paper states the comparison in generative accesses and describes collecting samples across pairs of sources. It does not separately itemize all the steps needed to reach the sampled states. The original preprint asks the general question. The cubic comparison is from the revised result.

## Source

Alekh Agarwal, Yuda Song, Wen Sun, Kaiwen Wang, Mengdi Wang, Xuezhou Zhang · [Provable Benefits of Representational Transfer in Reinforcement Learning](<https://proceedings.mlr.press/v195/agarwal23b/agarwal23b.pdf#page=8>) · COLT 2023 · Section 3.2, discussion after Theorem 3, with the span condition on p. 5 and simulator access on p. 6, p. 8.

[Original formulation · May 2022 preprint, p. 8](<https://arxiv.org/pdf/2205.14571v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-529) · [All questions](../../../README.md)
