# Can a learner reconsider its task after every step and keep the regret bound?

FRL-027 · Revision 1 · Open question · Author response 20 Nov 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-027.html)

Successor representations › Online transfer · Linear rewards · Expected regret

An agent infers which pretrained policy to use from the rewards it observes. Its guarantee assumes it commits to one policy per episode. The experiments favor more frequent updates.

## Formulation

Use assumptions A1–A4 of Rupf and coauthors. Each H-step episode starts independently from μ₀. The current state reward is a bounded d-dimensional feature dotted with a fixed bounded vector zᵣ in the task set Z, plus independent, identically distributed mean-zero noise. Assume the σ-sub-Gaussian bound holds conditionally on the pre-reward history including the current feature. Each stationary policy π_z is greedy for z using exact successor features. At every decision use a full H-step prediction under the candidate policy starting at the current state, including that state and excluding resets. Maximize Equation 10 exactly over tasks z in Z and weights w in the confidence ellipsoid separately. Sample an action from π_z, observe the reward and update Equation 8. Keep the estimate across resets.

$$
R_n=\mathbb E\!\left[\sum_{k=1}^n(G_k^{\pi_{z_r}}-G_k)\right]\le\widetilde O(d\sqrt n)
$$

Does this uniform upper bound hold for n ≥ 2 episodes? Compare the discounted H-step returns of π indexed by the true task with the returns the learner actually earns, starting from the same distribution. Fix the horizon, discount, norm and noise bounds and regularization.

## What the evidence establishes

- **Rupf et al. · Apr 2026** · [Proposition 5 and Appendix A, p. 16](<https://proceedings.iclr.cc/paper_files/paper/2026/file/6a616eeef41984f3bb23f81c3b9cb689-Paper-Conference.pdf#page=16>) — The proposition states the displayed expected regret rate for n episodes when the task is selected once at the start of each episode.
- **Rupf et al. · Apr 2026** · [Algorithm 1 and §3.3, p. 5](<https://proceedings.iclr.cc/paper_files/paper/2026/file/6a616eeef41984f3bb23f81c3b9cb689-Paper-Conference.pdf#page=5>) — The algorithm updates after each reward. The assumptions include exact maximization over both the task family and the reward confidence set.
- **Bagot et al. · 30 Jun 2026** · [Lemma 3.1, Equations 1–6 on pp. 4–5, p. 5](<https://arxiv.org/pdf/2606.29980v2#page=5>) — On its confidence event a related rule bounds a sum of policy-value gaps at visited states by successor-feature confidence widths. It evaluates each candidate as if followed onward with next-state rewards and infinite horizon.

We read Algorithm 1 literally with a fresh full horizon at each decision. A prediction for just the steps remaining would give a different rule. Use no prior data, fixed positive regularization, Equation 41 with confidence parameter 1/n at every step, all earlier observations and any fixed measurable rule to break ties. The benchmark always follows the true task policy.

## Source

Thomas Rupf, Marco Bagatella, Marin Vlastelica, Andreas Krause · [Optimistic Task Inference for Behavior Foundation Models](<https://arxiv.org/pdf/2510.20264v2#page=10>) · arXiv 2510.20264v2 · Section 7, following the authors’ November 2025 ICLR response, p. 10.

[ICLR author response](<https://openreview.net/forum?id=m5byThUSNE&noteId=7rwhwOf2HO>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-027) · [All questions](../../../README.md)
