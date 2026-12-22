# Does the Bayesian regret game have a value for Dirichlet-product priors?

FRL-484 · Revision 1 · Open question · Posed 20 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-484.html)

Learning theory › Minimax-Bayes reinforcement learning · Finite MDPs with unknown transition law · Bayesian regret minimax gap

An environment designer may draw transition dynamics from an independent-row Dirichlet prior. Does the supremum of the optimal Bayesian regret over such priors equal the best worst-prior regret of one adaptive policy chosen without knowing the prior?

## Formulation

Fix nonempty finite state and action sets S and A, a known initial state s₀, a known deterministic reward function ρ(s,a) in [0,1], and a positive integer horizon H. Let M consist of all time-homogeneous MDPs with these common specifications and arbitrary transition kernels P. Let Π contain all randomized history-dependent policies, with access to the current state and preceding states, actions and rewards. To evaluate a pair (π,β), draw one kernel P from β before a single H-decision episode and use π throughout the episode. The kernel remains fixed. Neither β nor P is supplied to the executing policy, which can adapt to the history it observes. Write U(π,P) for its expected undiscounted cumulative reward over the H decisions and U*(P) for the maximum expected cumulative reward over the same horizon when the policy may be chosen with knowledge of P. Define L(π,β) = E_{P∼β}[U*(P)−U(π,P)]. Let D be the family of priors in which every transition row P(·|s,a) has a Dirichlet distribution with its own arbitrary strictly positive concentration parameters indexed by S, independently across all state-action pairs. For a one-element state set, a Dirichlet row denotes the point mass on its unique probability vector. Nature chooses one β in D, with no further mix over such priors. The two players have common knowledge of the state and action sets, initial state, reward function and horizon. In the simultaneous game neither observes the other player’s chosen strategy.

$$
\sup_{\beta\in D}\inf_{\pi\in\Pi} L(\pi,\beta) \;=\; \inf_{\pi\in\Pi}\sup_{\beta\in D} L(\pi,\beta)
$$

Is the displayed equality true for every choice of the finite model specifications? A negative answer may give one finite specification with a strict gap. The left side allows a policy to be optimized separately for each proposed prior even though the kernel drawn from it stays hidden, while the right side uses one adaptive policy robust to all admissible priors. The comparator knows the true kernel. This specifies the Bayesian regret half of the authors’ question, taking a common deterministic initial state as in Section 6.2. The infimum and supremum distinguish equality of numerical values from attainment in the positive concentration parameter space.

## What the evidence establishes

- **Sion · Mar 1958** · [Theorem 3.4 and Corollary 3.5, printed p. 174, p. 5](<https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-s.pdf#page=5>) — The classical minimax theorem gives value equality under convex strategy-space and suitable compactness and semicontinuity assumptions. The family D excludes arbitrary mixtures of joint transition priors.
- **Lattimore & Szepesvári · Jun 2019** · [Theorem 1, p. 5](<https://proceedings.mlr.press/v99/lattimore19a/lattimore19a.pdf#page=5>) — Minimax equality holds in the finite-action partial-monitoring model even for general signal and adversary spaces, with nature allowed all finitely supported environment priors.
- **Kleine Buening et al. · 25 Apr 2023** · [Corollary 2, Eq. (7), and Section 6.3 on PDF pp. 8–9, p. 4](<https://proceedings.mlr.press/v206/buening23a/buening23a.pdf#page=4>) — The authors prove equality for a finite MDP family with all priors on that family and unrestricted stochastic policies. For Dirichlet-product priors they give empirical robustness comparisons with optimized policy and prior parameters.
- **Bongole et al. · 21 Oct 2024** · [Section IV.A, Theorem 1 and Corollary 1, p. 3](<https://arxiv.org/pdf/2410.16013v1#page=3>) — A later minimax duality theorem allows a compact metric environment parameter space and a metric policy space when regret is bounded and continuous in the environment parameter for each policy. It allows all Borel probability measures over parameters and policies and does not establish that restricting the prior supremum to D preserves equality.

The question concerns numerical equality of game values. Attainment in the parametrized prior family, convergence of gradient updates, arbitrary mixtures of admissible priors, and the distinct comparator that knows β but does not know the actual kernel are separate questions.

## Source

Thomas Kleine Buening, Christos Dimitrakakis, Hannes Eriksson, Divya Grover, Emilio Jorge · [Minimax-Bayes Reinforcement Learning](<https://proceedings.mlr.press/v206/buening23a/buening23a.pdf#page=5>) · AISTATS 2023 · Section 4, paragraph headed Open questions, with equation (7) on PDF p. 4 and Appendix A.2 equation (26) on PDF p. 12, p. 5.

[Original formulation · EWRL 2022, p. 6](<https://ewrl.wordpress.com/wp-content/uploads/2022/09/minimax-brl-ewrl.pdf#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-484) · [All questions](../../../README.md)
