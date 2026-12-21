# Can minimax imitation of an optimal expert scale linearly with horizon?

FRL-224 · Revision 1 · Conjecture · Posed 15 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-224.html)

Imitation learning › Minimax imitation · Known dynamics, optimal expert · Expected return gap

When the expert is optimal, its chosen actions rule out some hidden reward functions. Can a learner use that information to imitate it at a rate that scales linearly with the horizon?

## Formulation

Take a finite tabular H-step MDP with known initial law and known stage-dependent transitions. The stage rewards r lie in [0,1] and are hidden. The learner sees only N independent full state-action trajectories D from a deterministic Markov expert optimal for r. Let B(D) contain the deterministic Markov policies matching every demonstrated action at its state and stage. Let R(D) contain every bounded stage-reward table for which some policy in B(D) attains the optimal return from the initial law. Algorithm 5 chooses a policy in B(D) minimizing its worst-case shortfall from the optimal return over R(D). Use J_r for expected cumulative reward under the true reward table.

$$
\mathbb E_D[J_r(\pi_E)-J_r(\widehat\pi_D)]\le\widetilde O_{|\mathcal S|,|\mathcal A|}(H/N)
$$

Does the displayed expected gap hold for Algorithm 5 on all such MDPs? The expectation is over the demonstrations at a fixed true reward. The bound holds the state and action counts fixed and allows logarithmic factors in H and N. A fixed deterministic rule for choosing among minimizers makes the policy output explicit.

## What the evidence establishes

- **Rajaraman · 17 Jul 2025** · [Theorem 4.3.1, p. 56](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-142.pdf#page=56>) — The dissertation establishes this rate for the four-state family in Figure 4.1, where the sole branching decision has two actions and the following states each have one.
- **Rajaraman et al. · 25 Feb 2021** · [Theorem 4 and Corollary 1, p. 10](<https://arxiv.org/pdf/2102.12948v1#page=10>) — Specialized learners give a near-linear horizon bound on the original four-state family and a horizon-independent bound with three states and terminal rewards.
- **Rajaraman et al. · Dec 2020** · [Theorems 4.1–4.2, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2020/file/1e7875cf32d306989d80c14308f3a099-Paper.pdf#page=8>) — Mimic-MD obtains a worst-case bound of order H to the three-halves over N at fixed state count with known transitions and arbitrary deterministic experts.
- **Schlaginhaufen & Kamgarpour · 6 Aug 2026** · [Theorem 4.4, p. 7](<https://arxiv.org/pdf/2605.14599v2#page=7>) — With entropy regularization and a linear reward model, an inverse learner attains an inverse-sample excess trajectory KL bound under curvature and moment assumptions.

The learner observes all states and actions in each demonstration, begins with known dynamics and returns a deterministic policy.

## Source

Nived Rajaraman · [Bridging Demonstrations and Decisions: Theory and Algorithms for Provable Imitation Learning](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-142.pdf#page=55>) · UC Berkeley dissertation, 2025 · Section 4.3, Equations (4.7)–(4.8) and Algorithm 5 on p. 56, p. 55.

[Original formulation · July 15, 2025 dissertation, p. 54](<https://escholarship.org/content/qt0dv6h80k/qt0dv6h80k.pdf#page=54>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-224) · [All questions](../../../README.md)
