# Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?

FRL-594 · Revision 1 · Conjecture · Adapted from the formulation of 4 Mar 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-594.html)

Learning theory › Policy gradient · Tabular MDP with episode-total feedback · Episodes to near-optimality

A learner observes each path through an environment and receives one total score at the end. Can a REINFORCE update using that score and an exploration bonus learn a near-optimal policy efficiently?

## Formulation

Take a finite episodic tabular MDP with S states, A actions, horizon H and a fixed known start. Transitions and local reward laws are unknown and time-independent. Each reward lies in [0,1] and is sampled afresh from its state and action law, independently of the successor given that pair. The learner sees states as it acts, the terminal successor and only the sum Y of the episode's rewards. It resets only between episodes. Start with zero logits, one per stage, state and action. Before each batch, choose a nonnegative bonus table, a finite nonnegative scalar step size and a positive integer batch size Bₖ, or stop. These decisions may use only S, A, H, ε, the known start, a private seed independent of the MDP and its randomness, and prior state and action paths. Every bonus entry is bounded by a single polynomial in S, A, H and 1/ε for every history. Freeze the actor and bonus table during each batch. Each episode contributes the sum of its log-policy gradients at the deployed logits, multiplied by Y plus the sum of the table bonuses along its path. The actor changes only by adding the batch mean of those vectors times the chosen step size to its logits. From the training transcript and its seed the learner chooses mixture weights over the trained iterates. At evaluation, draw one iterate according to these weights per episode and use it throughout that episode.

$$
\sum_k B_k\le P(S,A,H,1/\varepsilon),\qquad \Pr_M\!\left(J^\star-J(\widehat\pi)\le\varepsilon\right)\ge 2/3.
$$

For expected unbonused return J from the fixed start and optimal value J⋆, does one rule and one polynomial P satisfy the displayed guarantees for every admitted MDP M and every ε∈(0,1)? The episode cap holds almost surely. Output selection uses the training transcript and no extra episodes.

## What the evidence establishes

- **Efroni et al. · 4 Mar 2021** · [Section 5.2, Algorithm 3 and Theorem 5, p. 6](<https://arxiv.org/pdf/2008.06036v2#page=6>) — UCBVI-TS achieves polynomial regret from episode totals by fitting rewards, estimating transitions and planning in the empirical MDP.
- **Cassel et al. · 14 May 2024** · [Appendix C.1, Algorithm 4 and Theorem 20, p. 26](<https://arxiv.org/pdf/2405.07637v2#page=26>) — Tabular REPO gives a polynomial regret guarantee from episode totals using reward regression, estimated dynamics, perturbed values and mirror descent on an ensemble of policies.
- **Lancewicki & Mansour · Jul 2025** · [Section 5, Algorithm 2 and Theorem 5.1, p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/lancewicki25a/lancewicki25a.pdf#page=7>) — The policy optimization method for unknown transitions gives polynomial regret from aggregate losses. It uses occupancy-normalized loss estimates, an estimated bonus-to-go and a multiplicative-weights update.
- **Robertson et al. · Dec 2025** · [Theorem 5.2, p. 9, Algorithm 2 and equation (15), p. 8, and Appendix E, Theorem E.3, p. 34, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/17a84369cf6e2803101294b5d74dd92c-Paper-Conference.pdf#page=9>) — Finite-horizon REINFORCE with observed rewards-to-go converges almost surely. Its average suboptimality bound applies to the tail after a sufficiently large time without a uniform polynomial episode budget.

The adaptation specifies a fixed starting state, observation of the final successor, the Euclidean logit update, available inputs to the bonus and schedule, and the probability of near-optimality. Prior returns may influence later paths through changes in the actor. The total episode budget is uniform, including in MDPs with small gaps or rare transitions. The question concerns the specified full-score update and leaves computation between batches unrestricted.

## Source

Yonathan Efroni, Nadav Merlis, Shie Mannor · [Reinforcement Learning with Trajectory Feedback](<https://arxiv.org/pdf/2008.06036v2#page=4>) · arXiv 2008.06036v2 · Section 3, Policy Gradient Approach for RL with Trajectory Feedback, final paragraph, p. 4. Section 2, equation (2), defines the feedback.

[Related analysis · REINFORCE with reward to go, Theorem 5.1](<https://api2.openreview.net/notes/attachment?id=vXGcU6mvA0&name=pdf#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-594) · [All questions](../../../README.md)
