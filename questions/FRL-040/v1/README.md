# How fast do skill values converge when updates are uneven?

FRL-040 · Revision 1 · Open question · Posed 14 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-040.html)

Optimization › Q-learning with options · Average reward · Mean squared span error

A skill can last a random number of moves. Updating the value of every skill at every state in each training round gives a rate. What survives when each round updates just part of the table?

## Formulation

Use a finite state space and a fixed set of options available everywhere. A policy chooses options to maximize long-run reward per primitive step. Rewards lie in [0,1] and durations have bounded second moments. Keep the paper’s single recurrent class and positivity conditions for the chosen multi-step update. Allow only some state-option pairs to receive fresh estimates each round.

$$
\mathbb E\!\left[\mathrm{sp}(Q_k-Q^*)^2\right]=\widetilde O(1/k)
$$

The authors ask for an asynchronous analysis. Can the synchronous rate above be retained? Here sp is the largest entry minus the smallest, so a common shift has no cost. Specify coverage of the pairs, step sizes and how k rounds translate to simulator calls and primitive steps.

## What the evidence establishes

- **Saha et al. · 15 Dec 2026** · [Theorems 5.1 and 5.2, p. 9](<https://arxiv.org/pdf/2610.20347v2#page=9>) — Multi-step inter-option and intra-option algorithms have inverse-linear mean squared span error up to logarithms with synchronous updates.
- **Wan et al. · 29 Aug 2024** · [Theorem 4.2, p. 27](<https://arxiv.org/pdf/2408.16262v1#page=27>) — An inter-option algorithm has an almost-sure convergence guarantee. That guarantee gives no finite-time error rate.
- **Chen et al. · 29 Jan 2026** · [Section 1, asynchronous lazy Q-learning, p. 2](<https://arxiv.org/pdf/2601.21301v1#page=2>) — A finite-time result treats single-trajectory updates in an ordinary average-reward decision process with additional self-loops.
- **Saha et al. · 15 Dec 2026** · [Section 8, p. 12](<https://arxiv.org/pdf/2610.20347v2#page=12>) — The revised paper retains the question of updating only a subset of estimates per iteration.

The rate shown is a benchmark for the authors’ question. Without a coverage condition an entry may never change. The duration of a skill also separates iterations from the actual cost in environment steps.

## Source

Kintan Saha, Ahana Deb, Anders Jonsson, Debabrota Basu · [Non-asymptotic Convergence of Average-reward Q-learning with Options](<https://arxiv.org/pdf/2610.20347v1#page=12>) · arXiv 2610.20347v1 · Section 8, asynchronous updates, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-040) · [All questions](../../../README.md)
