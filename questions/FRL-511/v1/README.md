# Can robust policy comparison scale with feature dimension?

FRL-511 · Revision 1 · Open question · Adapted from the formulation of Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-511.html)

Imitation learning › Reward learning under partial identifiability · Linear MDPs with mixed policy and trajectory feedback · Worst-case absolute error in a policy value difference

If several rewards agree with all the feedback, they can still disagree about which policy is better. Can a learner estimate the value difference and its unavoidable ambiguity with data and computation that depend on feature dimension?

## Formulation

Consider finite-horizon MDPs with H stages, a common finite state space, A actions and a known feature map φ into the d-dimensional Euclidean unit ball. For each environment and stage, the transition law at a state–action pair is the inner product of φ with an unknown vector of signed measures. The vector of their total variation masses has Euclidean norm at most √d. The common reward is linear in φ, with a coefficient vector in the Euclidean unit ball at each stage. Feedback gives weak inequalities between undiscounted cumulative returns of pairs of recorded trajectories, between expected returns of pairs of policies, or on an expert’s gap. For each expert item i, the optimal expected return minus the expert’s expected return must be at most a supplied tᵢ in [0,H]. Both returns use the same start and environment. Each item specifies its environment and each environment has a fixed start state. Let R denote the set of rewards consistent with all inequalities. One reward satisfies all inequalities simultaneously with slack at least ξ for a supplied positive ξ. The target is the difference Δ(r) between the expected cumulative returns of two designated policies under reward r in one target environment. The learner gets independent trajectory batches from the designated, compared and expert policies in their respective environments. These policies and the transition laws are unknown. It can also collect new trajectories from the start state of any environment by choosing its own actions.

$$
I=\inf_{x\in\mathbb R}\sup_{r\in R}|x-\Delta(r)|,\quad |\hat I-I|\le\epsilon,\quad\sup_{r\in R}|\hat x-\Delta(r)|\le I+\epsilon
$$

Can a learner produce x̂ and Î satisfying both inequalities simultaneously with probability at least 1−δ? The total number of trajectories, counting both supplied batches and new episodes, and the running time should be polynomial in d, A, H, 1/ξ, 1/ε, log(1/δ) and the number of feedback items, independently of the number of states. Count arithmetic operations and pointwise feature evaluations at unit cost. This specializes the authors’ extension to arbitrary finite state spaces, stagewise unit-ball reward coefficients and a supplied slack lower bound.

## What the evidence establishes

- **Lazzati & Metelli · Apr 2026** · [Proof of Theorem 5.3, pp. 25–26, with Assumption 5.1 and statement on p. 8, p. 26](<https://proceedings.iclr.cc/paper_files/paper/2026/file/af179b3066cae40d9e57241a75b9db2c-Paper-Conference.pdf#page=26>) — In a tabular MDP the theorem bounds the error for the latent reward and for the ambiguity radius. Its proof also controls the maximum loss over all compatible rewards. The trajectory and iteration bounds depend on the number of states.
- **Wagenmaker et al. · Jul 2022** · [Definition 3.1 and Theorem 1 on pp. 4–5, p. 4](<https://proceedings.mlr.press/v162/wagenmaker22b/wagenmaker22b.pdf#page=4>) — Reward-free exploration yields a planning procedure that returns a near-optimal policy for any supplied linear reward, with state-size-independent sample complexity. The robust preference objective ranges over rewards satisfying joint feedback constraints and evaluates two fixed policies.
- **Lazzati et al. · Nov 2026** · [Theorem 4 on pp. 22–23, p. 22](<https://www.jmlr.org/papers/volume27/25-0105/25-0105.pdf#page=22>) — In online linear MDPs, the authors estimate expert optimality gaps for a class of supplied linear rewards. Here the learner estimates a worst-case error and a value difference over all rewards consistent with several types of feedback.

Comparisons are hard constraints and expert tolerances are supplied. Forward exploration starts at each environment’s fixed start state. The guarantee covers the numerical value difference and ambiguity radius at the stated tolerance.

## Source

Filippo Lazzati, Alberto Maria Metelli · [Robustness in the Face of Partial Identifiability in Reward Learning](<https://proceedings.iclr.cc/paper_files/paper/2026/file/af179b3066cae40d9e57241a75b9db2c-Paper-Conference.pdf#page=33>) · ICLR 2026 · Appendix E.5, extension to continuous environments, p. 33.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-511) · [All questions](../../../README.md)
