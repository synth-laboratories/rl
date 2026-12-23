# How fast can regret grow when terminal rewards are hidden?

FRL-509 · Revision 1 · Open question · Adapted from the formulation of 9 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-509.html)

Learning theory › Interaction-grounded learning · Contextual episodic MDP with personalized terminal signals · Minimax expected regret

An agent can see the states it visits and receive feedback at the end of an episode, while the reward itself remains hidden. How much regret is unavoidable when feedback depends on the context and the final state?

## Formulation

Run T episodes of a layered MDP with H≥2 steps, finitely many states and K actions, a fixed start and unknown transitions shared across contexts. At the start of each episode observe a fresh context x from an unknown i.i.d. law. Observe the trajectory and terminal signal y. The hidden terminal reward r is Bernoulli with mean f*(x,s,a), where s and a are the final state and action. Given x, s and r, y is independent of the earlier trajectory and a. The supplied finite classes F and Φₛ contain the unknown f* and state-specific decoders that recover r from (x,y) almost surely, respectively. For each (x,s), either all K action means equal a known c, or their sum is at most M and their maximum is at least θ. The supplied constant c is in [0,1], M is strictly between 0 and K/2, θ is strictly between 0 and 1, and θ(K−M)/M exceeds 1. To specify the source's proxy realizability condition, let h be the true posterior on the final action given (x,s,y) under a uniform draw of that action. Set ξ=(θ/M−1/(K−M))/2. The proxy equals c when h is uniform and otherwise is (hₐ−θ/M+ξ)/ξ clipped to [0,1]. Its conditional mean given (x,s,a) also belongs to F. Retain the paper's online squared-loss oracle guarantee, which allows regret of order log |F| for a finite F.

$$
\mathfrak{R}_T=\inf_{\mathcal A}\sup_{I\in\mathcal I}\left[T V_I^*-\mathbb E_I\left[\sum_{t=1}^T V_I(\pi_t)\right]\right]
$$

For each fixed H≥2, what is the smallest exponent of T that bounds this minimax expected regret up to logarithms for every fixed choice of instance-size limits? For instance I, V_I(π) averages the true terminal reward over a fresh context and the trajectory under contextual Markov policy π. V_I* is the maximum over these policies. The learner uses a policy πₜ chosen from past history and evaluated at the observed context. The outer expectation includes learning randomness and observations. Fix upper bounds on the state, action and supplied class sizes and fix the supplied identifiability constants as T grows. Let ℐ contain all instances subject to those limits. A lower bound can use any one fixed admissible choice of these bounds and constants at that horizon. The focus on the episode exponent at fixed problem complexity is an editorial specialization. Computation is unrestricted.

## What the evidence establishes

- **Zhang et al. · 9 Feb 2026** · [Theorem 4.3 and Appendix B.3 (p. 24), p. 9](<https://arxiv.org/pdf/2602.08307v1#page=9>) — The authors give expected regret of order T raised to the three-quarter power up to logarithms at fixed model and class sizes. They leave the minimax order as a separate question.
- **Zhang et al. · Dec 2024** · [Theorem 2, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2024/file/db48d94a42706019262ed8304fa658c5-Paper-Conference.pdf#page=7>) — With one decision per context, exact reward decoding, separation and the paper’s realizability conditions, the personalized-feedback bound has episode exponent two thirds up to logs for fixed finite classes. The learner can sample any terminal action directly.
- **Levy et al. · Jul 2023** · [Theorem 5 and Corollary 6, p. 5](<https://proceedings.mlr.press/v202/levy23a/levy23a.pdf#page=5>) — With directly observed rewards and finite realizable reward and dynamics classes, contextual MDP regret can scale as the square root of the number of episodes up to logarithms at fixed problem complexity.
- **Xie et al. · Jul 2021** · [Section 6, Theorem 6, p. 7](<https://proceedings.mlr.press/v139/xie21e/xie21e.pdf#page=7>) — The original single-step model identifies an ambiguity for unsupervised reward preprocessing using data from a fixed behavior policy. The restriction leaves open the price of feedback decoding for online learners that choose their trajectories.

The signal is available after every episode. The model places exact realizability and separation conditions on how feedback can encode the latent binary reward.

## Source

Mengxiao Zhang, Yuheng Zhang, Haipeng Luo, Paul Mineiro · [Interaction-Grounded Learning for Contextual Markov Decision Processes with Personalized Feedback](<https://arxiv.org/pdf/2602.08307v1#page=9>) · arXiv 2602.08307v1 · Section 4, paragraph after Theorem 4.3, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-509) · [All questions](../../../README.md)
