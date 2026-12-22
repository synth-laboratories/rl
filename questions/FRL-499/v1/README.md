# Can we guarantee improvement after one hindsight-based greedy update?

FRL-499 · Revision 1 · Open question · Author response 16 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-499.html)

Learning theory › Goal-conditioned reinforcement learning · Posterior-averaged hindsight relabeling · Expected discounted kernel reward

A robot learns about goals it passed on the way to a different destination. If it chooses actions using that hindsight, must its average return across the original goals stay at least as high?

## Formulation

Consider a finite continuing MDP with nonempty state and action spaces S and A, goal-independent transition probabilities P and discount γ∈(0,1). Let G be a nonempty finite subset of Euclidean space and φ:S→G be onto. Use a Gaussian kernel k(x,y)=exp(−‖x−y‖²/(2σ²)) with positive σ. Choose independent initial state S₀∼p₀ and command C∼p_g, where p₀ has full support on S and p_g has full support on G. Collect trajectories under a stationary policy π_C(a|s)=π(a|s,C), keeping the command fixed throughout each trajectory and assuming strictly positive π_c(a|s) everywhere. Select a replay pair (S_I,A_I) at an independent time I with Pr(I=i)=(1−γ)γⁱ for nonnegative integers i. Let wπ(c|s,a)=Pr(C=c|S_I=s,A_I=a). For each desired goal g use the normalized current-state reward r_g(s)=(1−γ)k(φ(s),g). Let Q^{π_c}_{r_g}(s,a) denote the expected discounted sum of r_g from time zero given initial state s and first action a, following π_c thereafter. The exact inner-product critic is Kπ(s,a,g)=∑_c wπ(c|s,a)Q^{π_c}_{r_g}(s,a). Define π⁺ to be a new stationary goal-conditioned policy whose action distribution at every (s,g) is supported on the maximizers of Kπ(s,·,g), with any mixing at ties. Define J(η)=∑_{s,g}p₀(s)p_g(g)V^{η_g}_{r_g}(s), where V is the expected discounted sum of the same reward from time zero under η_g.

$$
J(\pi^+)\ge J(\pi)
$$

Does the inequality hold for every admissible instance and every maximizing policy π⁺? Nguimatsia Tiofack, Le Hellard, Schramm and Carpentier identified the broader policy-improvement direction in their November 16, 2026 response, documented by a public reproduction of the OpenReview discussion, and in Section 6 of their December manuscript. We make this direction precise here. It combines the score from Eq. (9) and Proposition 4.1 with the discounted replay distribution used in Appendix D and specializes to a finite model, a single Gaussian bandwidth, full support for the collector and one unregularized, exact greedy update at every state–goal pair. On October 25, reviewer hztU had reported numerical evidence of poor route selection in delta-kernel epsilon-greedy iterations and suboptimal fixed points for the MMD score. The one-step aggregate-return comparison under the specified Gaussian score is a distinct exact question.

## What the evidence establishes

- **Barreto et al. · Dec 2017** · [Theorem 1, generalized policy improvement, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2017/file/350db081a661525235354dd3e19b8c05-Paper.pdf#page=5>) — Greedy action selection using the maximum of a family of exact value functions improves on every policy in that family. The hindsight critic instead takes an action-dependent posterior average.
- **Eysenbach et al. · 19 Apr 2021** · [Appendix E.3, Lemma 5, p. 17](<https://arxiv.org/pdf/2011.08909v2#page=17>) — Recursive C-learning gives a tabular policy-improvement result when the estimated future-state density is the correct density for the goal-conditioned policy.
- **Eysenbach et al. · Dec 2022** · [Section 3.2, Eq. (4) p. 4, and Section 3.3, Propositions 3.3–3.5, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2022/file/284afdc2309f9667d2d4fb9290235b0c-Paper-Conference.pdf#page=5>) — Outcome-conditioned behavioral cloning can lower returns after one update and during repeated updates. Its new policy reweights the behavioral action probabilities by an outcome score. The present question uses greedy action maximization and a Gaussian state reward.
- **Eysenbach et al. · Dec 2022** · [Sections 3 and 4.2–4.5, Lemmas 4.1 and 4.2 (pp. 4–6), p. 6](<https://proceedings.neurips.cc/paper/2022/file/e7663e974c4ee7a2b475a4775201ce1f-Paper-Conference.pdf#page=6>) — Contrastive RL already used a posterior average of future-state occupancies for point goals. Lemma 4.2 gives approximate policy improvement for tabular Bayes-optimal critics with explicit trajectory-likelihood filtering. Kerl challenges the state-wise average policy correspondence used in Lemma 4.1.
- **Zheng et al. · Apr 2026** · [Section 4.5, Theorem 1, p. 6](<https://proceedings.iclr.cc/paper_files/paper/2026/file/eddc0fab5a42f8d8de6eb5566cd9f1d3-Paper-Conference.pdf#page=6>) — The tabular multistep quasimetric method establishes policy improvement for its own goal-reaching critic and extraction procedure under full behavior support.
- **Nguimatsia Tiofack et al. · 18 Dec 2026** · [Theorem 3.1 and Proposition 3.1 p. 6, Proposition 4.1 pp. 6–7, Appendix B.5 p. 25 and Appendix D p. 29, p. 6](<https://arxiv.org/pdf/2612.31531v1#page=6>) — For a nonzero population ranking margin, the finite-feature approximation has a quantified pairwise misranking probability. Proposition 4.1 relates the exact score to posterior-averaged values. Appendix B.5 gives the Bellman consistency condition for the state-wise average policy, and Appendix D specifies the discounted replay posterior.

The guarantee concerns the original mean discounted kernel reward after one inner-product actor update. The actor can choose greedily even at a state–goal pair absent from the relabeled training support. Separate guarantees would be needed for MMD, entropy regularization, sampled critics, parametric optimization and repeated updates.

## Source

Franki Nguimatsia Tiofack, Theotime Le Hellard, Fabian Schramm, Justin Carpentier · [What goals are ahead? Kerl: Kernel Mean Embedding to scale RL](<https://arxiv.org/pdf/2612.31531v1#page=10>) · arXiv 2612.31531v1, accepted at ICLR 2027 · Section 6, limitations, and November 16 author response on OpenReview, p. 10.

[Author response · 16 November 2026 · Discussion reproduced publicly](<https://openreview.net/forum?id=Xcu7bWY6eD&noteId=lANZwpn3B0>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-499) · [All questions](../../../README.md)
