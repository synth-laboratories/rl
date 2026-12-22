# Can online RL learn efficiently when every policy has linear action values?

FRL-191 · Revision 2 · Preprint claim · Posed 11 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-191.html)

Learning theory › Value function approximation · Online episodic RL · Time and interactions

When every policy has linear action values, online learning needs only polynomially many observations. Can the learner also compute a near-optimal policy in polynomial time when transitions are stochastic?

## Formulation

An unknown H-step MDP with A actions starts at the fixed state s₁ in every episode. The stage-dependent transition law may be stochastic, and rewards lie in [0,1]. The learner can evaluate known d-dimensional features for actions at its current state, take one action, and see the reward and successor. It can reset only after H steps. For every stochastic Markov policy π and each stage h, a single coefficient vector of Euclidean norm at most L₂ represents qᵖⁱ(s,a) as an inner product with the feature vector at every state-action pair at that stage. Feature norms are at most L₁. The learner must return a policy within ε of optimal expected return from s₁ with probability at least 1−δ.

$$
V^*(s_1)-V^{\widehat\pi}(s_1)\le\varepsilon,\quad N_{\mathrm{steps}},\ T_{\mathrm{compute}}\le\operatorname{poly}(A,d,H,\varepsilon^{-1},\log\delta^{-1},\log(2+L_1),\log(2+L_2))
$$

This takes the exact-realizability case of the source question and permits polynomial action-count dependence in both budgets. The computation budget excludes an external optimization oracle and is independent of the number of states. As an editorial convention, count arithmetic and feature evaluations, with each feature evaluation assumed to cost polynomial time in d.

## What the evidence establishes

- **Weisz et al. · Dec 2023** · [Theorem 4.1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2023/file/b973a107336177a274069cefb011244c-Paper-Conference.pdf#page=6>) — SkippyEleanor finds a near-optimal policy in roughly H¹¹d⁷/ε² interaction steps up to logarithmic factors, without an action-count factor. Its global optimization subproblem has no known polynomial implementation in this setting.
- **Mhammedi · 2 Jul 2025** · [Theorem 3.1 and Section 3, Oracle complexity, p. 9](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/mhammedi25b/mhammedi25b.pdf#page=9>) — Optimistic-PSDP uses polynomially many ordinary episodes and cost-sensitive classification calls. The oracle is efficient at fixed feature dimension and NP-hard in general.
- **Ke et al. · Apr 2026** · [Theorem 1 and Time and Space Complexity, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2026/file/1fd79230a683f2c70b07cac5ad704f21-Paper-Conference.pdf#page=7>) — Frozen Policy Iteration gives a polynomial-time online PAC guarantee when transitions are deterministic. It permits stochastic rewards and initial states.
- **Fan · 5 Dec 2026** · [Theorem 1.1 and Definition 2.1 on p. 4, p. 2](<https://arxiv.org/pdf/2612.08768v1#page=2>) — A December 2026 preprint gives an online algorithm polynomial in the action count with no planning oracle and possibly stochastic transitions. It requires uniformly bounded representations of Bellman backups, even for linear functions outside the class of policy values.
- **Yang · 21 Dec 2026** · [Theorem 1 and Corollary 1, p. 2](<https://zenodo.org/records/25391303/files/Oracle-Free%20Online%20Reinforcement%20Learning%20with%20Linear%20Action%20Values%20for%20All%20Policies.pdf#page=2>) — Yes. Yang reports a polynomial-time algorithm using complete episodes and no optimization oracle when every Markov policy has exactly linear action values. The bound is independent of the number of states.

A simulator that can start from a previously visited state, or a logged batch guaranteed to cover every policy, changes how the learner obtains data.

## Source

Gellért Weisz, András György, Csaba Szepesvári · [Online RL in Linearly qπ-Realizable MDPs Is as Easy as in Linear MDPs If You Learn What to Ignore](<https://proceedings.neurips.cc/paper_files/paper/2023/file/b973a107336177a274069cefb011244c-Paper-Conference.pdf#page=10>) · NeurIPS 2023 · Section 6, referring to Problem 3.3, p. 10.

[Original formulation · October 2023 preprint, p. 10](<https://arxiv.org/pdf/2310.07811v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-191) · [All questions](../../../README.md)
