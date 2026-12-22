# What is the optimal number of single-state expert labels for imitation?

FRL-495 · Revision 1 · Open question · Posed 9 Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-495.html)

Learning theory › Imitation learning · Reward-free on-policy rollouts with one selected state annotation per episode · Minimax expected-return imitation gap

Online imitation learners can query an expert on selected visited states. How many individual action labels are necessary when each episode provides only one label and the return lost from one mistaken action is bounded by μ?

## Formulation

Let N,H≥1 and B≥2 be integers and let μ∈[1,H]. Consider finite H-step MDPs with unknown fixed initial and stationary transition laws and unknown deterministic stationary rewards in [0,1]. The learner knows H, B, μ, the finite state and action sets and a supplied class ℬ of B stationary deterministic policies containing the unknown expert πᴱ. Let J be expected undiscounted H-step return. For every state s, action a and time h, impose reward recoverability V_h^E(s)−Q_h^E(s,a)≤μ, where V^E is the remaining expected return of the expert and Q^E uses action a once before following the expert. In each of N rounds, choose any randomized behavior policy using all past observations, which may also depend on the current within-episode state-action history. Execute one fresh H-step rollout conditional on the chosen policy and past training history. After the rollout, select any one visited time index and receive the expert action at that state. Only learner actions affect the transitions. The learner observes no rewards, receives no expert actions before the end of each rollout and has no offline expert dataset or additional unlabeled rollouts. The final output may be a randomized time-dependent Markov policy or an episode-start mixture of Markov policies. Computation is unrestricted.

$$
\mathcal R(N,H,B,\mu)=\inf_{\mathrm{Alg}}\sup_{M,\,\mathcal B,\,\pi^E}\mathbb E\!\left[J(\pi^E)-J(\widehat\pi_{\mathrm{Alg}})\right].
$$

Determine the sharp minimax rate of the displayed risk, up to logarithmic factors, as a joint function of N, H, B and μ. The supremum ranges over the admissible models and experts, with the class supplied to each learner, and the expectation averages all training randomness and new-episode deployment randomness in the value. The authors initially asked for general state-wise lower bounds in 2024 and explicitly included general recoverability constants in their revised paper. The reward convention V−Q≤μ is the conventional expert-loss inequality used here to clarify the reversed sign printed in their later definition. The protocol and minimax functional are editorial specializations. One annotation after one fresh rollout is the unit of sample cost as in STAGGER, while the choice of the visited state is unrestricted. The case μ=1 and B=2 already has sharp horizon dependence. The unresolved target includes the general dependence on μ, class size and saturation across parameter regimes.

## What the evidence establishes

- **Ross et al. · Apr 2011** · [Theorems 4.1 and 4.2, p. 5](<https://proceedings.mlr.press/v15/ross11a/ross11a.pdf#page=5>) — No-regret interactive imitation can control the cost of the policy by the expert's recovery cost and on-policy disagreement.
- **Judah et al. · Dec 2014** · [Section 4.2, Theorem 2 and label-complexity discussion, p. 12](<https://jmlr.org/papers/volume15/judah14a/judah14a.pdf#page=12>) — Active imitation learning can reduce the number of expert labels by using a simulator and reductions to active i.i.d. learning. That model permits additional unlabeled samples, and its guarantees depend on the active learner’s classification complexity.
- **Rajaraman et al. · Dec 2021** · [Theorem 2, p. 6](<https://proceedings.neurips.cc/paper/2021/file/09dbc1177211571ef3e1ca961cc39363-Paper.pdf#page=6>) — For active tabular learners with N≥|S|H and recoverability μ, the expected imitation-gap lower bound is of order min(μ, μ|S|H/N). The model permits complete trajectory feedback and uses a tabular policy class.
- **Foster et al. · 30 Nov 2024** · [Theorem 2.2 on pp. 8–9 and Appendix G.1, Theorem G.1 on p. 58, p. 8](<https://arxiv.org/pdf/2407.15007v2#page=8>) — Theorem 2.2 proves the expected-gap lower bound Ω(H/N) for B=2 and μ=1, with known dynamics and feedback along whole trajectories. Theorem G.1 gives a related lower bound Ω(H/m) for a class of order m, μ=1 and expected budget of order m episodes containing expert queries, permitting extra unlabeled interaction.
- **Li & Zhang · 13 Jan 2026** · [Theorem 3, pp. 4–5, and Appendix A lower-bound discussion, p. 16, p. 5](<https://arxiv.org/pdf/2412.07057v3#page=5>) — Under the intended reward recoverability sign, STAGGER achieves μH(log B + 2 log(1/δ))/N with probability at least 1−δ using one uniform state-time label per rollout. This yields an expected-gap upper benchmark O(min(H, μH(log B+1)/N)). The authors also identify the known μ=1 absorbing-state lower bound.

This is a one-rollout-per-label benchmark with reward-free trajectory access. The broader query-only problem with free additional interaction, trajectory annotations, noisy expert labels and a value-based expert oracle have different information budgets.

## Source

Yichen Li, Chicheng Zhang · [Interactive and Hybrid Imitation Learning: Provably Beating Behavior Cloning](<https://arxiv.org/pdf/2412.07057v3#page=16>) · NeurIPS 2025, arXiv 2412.07057v3 · Appendix A, Information-theoretic lower bounds, final paragraph, p. 16.

[Earlier broad state-wise lower-bound question · December 2024 preprint, p. 7](<https://arxiv.org/pdf/2412.07057v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-495) · [All questions](../../../README.md)
