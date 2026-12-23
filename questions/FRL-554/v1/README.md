# Is the lower bound for horizon-free tabular regret sharp?

FRL-554 · Revision 1 · Open question · Adapted from the formulation of 14 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-554.html)

Learning theory › Horizon-free reinforcement learning · Homogeneous tabular MDPs with bounded episode returns · Expected online regret

When total episode reward is bounded by one, the best leading regret bounds for tabular learning are within logarithmic factors of the contextual-bandit rate. A lower bound shows that the leading term must grow faster than that rate by at least the square root of a triple logarithm on some instances.

## Formulation

Consider an episodic tabular MDP with S states, A actions and horizon H. The transition kernel is unknown and shared across stages. The nonnegative deterministic reward table is known and shared across stages. Every possible episode under every policy has total reward at most one. The learner knows S, A, H, the episode budget K and the initial-state law. Before each episode it chooses a policy using its own randomness and the previous episodes. The episode starts with an independent draw from that law. The policy may use the current state and within-episode history. Let R_K sum the differences between optimal expected return and the return expected under each selected policy on a fresh episode, averaging each over the initial law. The outer expectation averages over the training data and learner randomness. With natural logarithms set L(S) = max{1, log log log max{3,S}}.

$$
\mathbb E[R_K]\le C\sqrt{SAK\,L(S)}+q(S,A)
$$

Can one algorithm achieve the bound for all S, A, H, K and all admitted MDPs, for a universal constant C and a fixed polynomial q independent of H and K? The additive allowance isolates the leading regret term. This is the upper-bound direction of the authors’ question about the sharp rate, on the known-reward case that already exhibits their lower bound.

## What the evidence establishes

- **Chen · 15 Dec 2026** · [Theorem 1.2, interpretation on p. 3, and Section 8 on p. 20, p. 2](<https://arxiv.org/pdf/2612.21737v2#page=2>) — For each power of two m ≥ 2²⁰, Chen gives S and H with H⁸ ≤ S such that for every A ≥ 2, every sufficiently large K depending on m and A, and every learner, some instance forces regret of order at least √(SAK log log log S). It has a deterministic start and at most one payment per episode.
- **Sun · 16 Dec 2026** · [Theorem 1, Equation (2), p. 2](<https://zenodo.org/records/25289152/files/horizon-free.pdf#page=2>) — The preprint reports a high-probability bound with no polynomial additive cost for known deterministic rewards. Its upper bound multiplies √(SAK) by the twentieth power of a logarithm that depends on S, A, K and confidence.
- **Zhou et al. · 22 Jul 2026** · [Theorem 3, with assumptions repeated in Appendix D on p. 31, p. 15](<https://arxiv.org/pdf/2607.19854v1#page=15>) — The theorem states an upper bound with a logarithm outside √(SAK) and a squared logarithm multiplying S⁸A³. It assumes S ≥ 200, A ≥ 8 and a divisor m of H with H/m ≥ 440 S log S. The proof setup additionally uses H ≥ K.
- **Zamir et al. · 29 Oct 2026** · [Theorem 6.1, p. 7](<https://arxiv.org/pdf/2610.40165v1#page=7>) — For stage-dependent transitions and per-step bounded rewards, the leading term has no logarithmic factor and has polynomial dependence on H. This uses a different model and reward normalization.

The objective is expected regret with an episode-wide reward bound. The target asks how small the logarithmic overhead can be in the leading term, with any fixed polynomial startup allowance in S and A and a bound uniform over H.

## Source

Yuanlong Chen · [Horizon-free tabular reinforcement learning is harder than contextual bandits](<https://arxiv.org/pdf/2612.21737v2#page=20>) · arXiv 2612.21737v2 · Section 8, Discussion, with Theorem 1.2 on pp. 2–3, p. 20.

[Original sharp-rate question · December 2026 preprint v1, p. 18](<https://arxiv.org/pdf/2612.21737v1#page=18>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-554) · [All questions](../../../README.md)
