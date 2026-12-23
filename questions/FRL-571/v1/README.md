# Does coverage of short histories make passive evaluation stable?

FRL-571 · Revision 1 · Open question · Adapted from the formulation of 3 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-571.html)

Partial observability › Off-policy evaluation · Shared dynamics and a hidden reward context · Trajectory total variation

The logger can react to past rewards. If its data cover every short selection of steps, can we reliably estimate the trajectory law of another policy from that log?

## Formulation

Take two H-stage tabular models θ₀ and θ₁ with the same S observed states, A actions, and known initial law and transition kernel. This one initial law and kernel apply in every context of both models. At the start of each episode, the model independently draws one of M≥2 contexts with positive weights and holds it fixed. At each step, given the context and current state and action, the model samples a reward from a known finite alphabet of size Z in [−1,1] and independently draws the next state. The mixing weights and reward kernels may differ between models. Both policies observe the states, actions and rewards and may depend on the whole observed history. Fix a target policy π and a logger ψ, with the same rules in both models. At each history and time the logger gives every action probability at least λ/A, where λ is positive and at most one. Write Pᵢ^κ for the observable full-trajectory law under policy κ in θᵢ. Let Xₕ=(sₕ,aₕ,rₕ,sₕ₊₁), including the terminal next-state draw. Put d=min(2M−1,H). Assume that in each model and conditional on each context, for every index set I⊆{1,…,H} of size between 1 and d, the target probability of every atom of (Xₕ)ₕ∈I is at most C≥1 times its probability under the logger.

$$
\operatorname{TV}(P_0^\pi,P_1^\pi)\le K_M\left(\frac{SAHZC}{\lambda}\right)^{p_M}\operatorname{TV}(P_0^\psi,P_1^\psi).
$$

Fix M≥2. Do a finite positive constant K(M) and a finite exponent p(M)≥0 depending only on M make this inequality hold for every admitted choice of sizes, coverage parameters, models and policies? TV denotes total variation of the full observable trajectory. Only the unmodified logger supplies data. The question asks for polynomial control of error, even when exact reweighting is possible in the infinite-data limit.

## What the evidence establishes

- **Kwon et al. · Dec 2024** · [Definition 4.1 and Lemma 4.2, pp. 7–8, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/96bbdd0ed2a9e7cd2fb7caf2fae15f3d-Paper-Conference.pdf#page=8>) — With coverage under segmented policies, the authors bound target trajectory total variation by partial-trajectory total variations under those policies. The segmented experiments can reset policy memory at checkpoints and randomize an action there.
- **Kwon et al. · Jul 2023** · [Section 3 and Lemma 4.1, p. 6](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=6>) — With common dynamics, appropriate moment estimates through order min(2M−1,H) control trajectory error. The algorithm can choose actions at checkpoints during data collection.
- **Jajoo · 16 Sept 2026** · [Theorem 4.1 and Corollary 4.2, pp. 4–5, p. 4](<https://arxiv.org/pdf/2609.19135v1#page=4>) — A known history-dependent logger can require exponentially many episodes in a partially observed model with hidden transitions. This lower bound allows the latent physical state to evolve differently in the two models.
- **Luo et al. · 4 Oct 2026** · [Theorem 1 and the model in Section 3, pp. 3–4, p. 4](<https://arxiv.org/pdf/2610.05063v1#page=4>) — Known history-dependent logging with positive action overlap can require exponentially many samples in the horizon for passive evaluation in a more general POMDP. Its latent physical state can be changed by actions, and it uses different coverage conditions.
- **Zhang & Jiang · Apr 2025** · [Theorems 4–5, pp. 7–8, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2025/file/64ae05e3f1a88ebac7f9263b69f4e702-Paper-Conference.pdf#page=7>) — Single-step revealing under their coverage and realizability assumptions permits polynomial model-based evaluation with a history-dependent logger. Their multi-step result uses a memoryless logger. Neither statement assumes only the short-tuple coverage in this question.

Only reward laws and weights can vary with hidden context. The common dynamics are supplied. Coverage is a population assumption within each model, and contexts and their probabilities conditioned on histories need not be observed. The question asks for statistical stability of the full law at fixed context count and places no computational constraint.

## Source

Jeongyeol Kwon, Shie Mannor, Constantine Caramanis, Yonathan Efroni · [RL in Latent MDPs is Tractable: Online Guarantees via Off-Policy Evaluation](<https://proceedings.neurips.cc/paper_files/paper/2024/file/96bbdd0ed2a9e7cd2fb7caf2fae15f3d-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 5, General OPE Lemma and Regret Guarantees for LMDPs, p. 10. Definition 4.1 and Lemma 4.2, pp. 7–8, give the comparison using segmented policies., p. 10.

[Evaluation without intervention · arXiv v1, Section 7, p. 13](<https://arxiv.org/pdf/2406.01389v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-571) · [All questions](../../../README.md)
