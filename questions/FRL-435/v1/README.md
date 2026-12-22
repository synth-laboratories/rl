# Can a goal-conditioned hierarchy attain the proposed episode rate?

FRL-435 · Revision 1 · Open question · Posed Jul 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-435.html)

Learning theory › Hierarchical sample complexity · Two-level tabular MDP · Expected episodes

A high-level policy chooses subgoals while a low-level policy learns how to reach them. The authors ask for an episode bound governed by the harder of the two learning problems, although their published lower-bound argument leaves a gap.

## Formulation

Use the goal-conditioned hierarchical decomposition in Section 2.2 of a finite episodic MDP, with unknown transitions, known goal rewards r(s,g) in [−a,b], a,b≥0, a+b≤1, and initial law p₀. As in Section 2.1, each step before reaching the designated terminal goal incurs a penalty and completion yields bonus b. An original episode stops at that goal or its horizon cap. Every state is determined by a pair in Sₗ×Sₕ. The high level chooses an attainable subgoal from the supplied high-level-state-dependent allowed subset of Aₕ; the low level sees the low-level state and subgoal, takes primitive actions in A, and executes until reaching the subgoal or its cap Hₗ. There are at most Hₕ high-level choices, H=HₕHₗ. Use the source's projected low-level dynamics, policy-dependent high-level kernel, reconstructed low-level reward rₗ=2r, and high-level reward given by the sum of the low-level subepisode rewards. The learner receives the decomposition and observes online episodes with feedback at both levels. It must return a deterministic hierarchical policy pair, allowing the respective local time arguments, within ε of the best such pair's expected original-episode return.

$$
\mathbb E N= \widetilde O\!\left(\frac{|A_h|\max\{|S_l||A|H_l^2,\ |S_h|H_h^2\}}{\epsilon^2}\right)
$$

For every fixed sufficiently small failure probability δ strictly positive, does one algorithm attain this bound on expected original episodes N until it stops and returns an ε-optimal hierarchical pair with probability at least 1−δ, uniformly over the stated class and ε in (0,1]? The authors ask for an algorithm matching the numerical benchmark in Theorem 3.1. Here the question is the attainability of that benchmark. Fixed confidence, stopping, normalized per-step rewards and comparison with the best deterministic hierarchical pair specify the editorial interpretation.

## What the evidence establishes

- **Robert et al. · Dec 2023** · [Theorem 3.1, Equation (3), p. 6](<https://proceedings.neurips.cc/paper_files/paper/2023/file/c5ed2c8acda8c3716b1b6f9c6c713aaa-Paper-Conference.pdf#page=6>) — Theorem 3.1 states a lower-bound benchmark involving the larger of the low-level and high-level learning costs. Appendix A.1 uses two componentwise sufficient accuracy requirements; its inference of a general lower bound for the joint policy needs separate justification. The authors explicitly ask whether the stated numerical benchmark is achievable.
- **Robert et al. · Dec 2023** · [Algorithm 1, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2023/file/c5ed2c8acda8c3716b1b6f9c6c713aaa-Paper-Conference.pdf#page=8>) — Stationary Hierarchical Q-learning updates its high level from successful subepisodes. The paper tests the method but does not establish a matching episode guarantee.
- **Drappo et al. · May 2025** · [Theorem 4.1, p. 7](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/drappo25a/drappo25a.pdf#page=7>) — An optimistic low-level learner controls the regret of a joint hierarchy in a sparse-reward model with a known map of successful subgoals to next high-level states.
- **Jonsson et al. · 31 Jul 2026** · [Theorems 4.1–4.2; comparison on p. 8, p. 7](<https://arxiv.org/pdf/2607.29294v1#page=7>) — HBPI-UCRL has explicit episode upper bounds with shared subproblem transitions and a regularity condition relating local optimality to high-level dynamics. Its authors distinguish their setting from the lower-bound model.

Assuming a shared primitive transition law across all subgoals and known successful high-level transitions can remove part of the learning burden considered here.

## Source

Arnaud Robert, Ciara Pike-Burke, A. Aldo Faisal · [Sample Complexity of Goal-Conditioned Hierarchical Reinforcement Learning](<https://proceedings.neurips.cc/paper_files/paper/2023/file/c5ed2c8acda8c3716b1b6f9c6c713aaa-Paper-Conference.pdf#page=10>) · NeurIPS 2023 · Section 6, open question (ii), and Section 3.1, footnote 1, p. 10.

[Earlier formulation · ICML 2023 workshop, p. 6, footnote 1](<https://openreview.net/pdf?id=LS95K4eGHL#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-435) · [All questions](../../../README.md)
