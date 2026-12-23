# Can transfer of both state and action features beat a quartic source cost?

FRL-530 · Revision 1 · Open question · Adapted from the formulation of 28 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-530.html)

Representation learning › Transfer learning · Tucker-factorized dynamics with source simulators · Source queries at a fixed target regret guarantee

A policy can learn a new task without paying for every state and action in that task if earlier tasks reveal useful low-rank features. For dynamics that factor separately across states and actions, the available transfer bound pays the fourth power of a coefficient that measures how hard those features are to recover from earlier tasks.

## Formulation

Use the finite-horizon transfer protocol of Sam, Chen and Yu. There are M source MDPs and one target MDP with common finite state set of size S, action set of size A and horizon H. First the learner may query source simulators at arbitrary state-action-stage triples for the deterministic stage reward and an independent next-state sample. The learner then plays K ordinary episodes, totaling T=KH steps, in the target without further source queries. Impose Assumptions 3, 11 and 12. Source transitions have Tucker rank (d,d,d) over next state, current state and action, while target transitions have ranks (d,d′,d′), with d′ ≤ dM. Reward matrices use the same current-state and action factors as their transitions. The source optimal Q-matrices have rank d and an entry bounded away from zero. As in Theorem 15, require all the stated source Q-matrices for policies within ε of optimal in value uniformly over states and stages, for every positive ε below √(H/T), to have rank d, incoherence bounded by μ and condition number bounded by κ. Each target current-state factor and each target action factor is a linear combination of the corresponding source factors with the common stage convention in Assumption 12. Let α be Definition 6’s larger of the two minimized maximum absolute coefficients, for current-state and action factors, with each minimization over admissible orthonormal bases and coefficient arrays. The learner is given an upper bound ᾱ ≥ α. Restrict to α ≥ 1 and T ≥ H/α².

$$
N_{\rm source}\le\widetilde O\!\left(d^{10}\mu^5\kappa^4(S+A)M^2H^4\bar\alpha^{4-\eta}T\right),\qquad R_{\rm target}(T)\le\widetilde O\!\left(d^3M^3H^{3/2}\sqrt T\right)
$$

For some universal η in (0,1), can one algorithm achieve both bounds throughout this family, with probability at least 1−δ for each δ in (0,1/2)? Count source queries across all sources. Target regret sums the expected value gaps against the target-optimal policy at the starting states of the K episodes. Permit logarithmic factors in the parameters and inverse confidence level.

## What the evidence establishes

- **Sam et al. · Dec 2024** · [Theorem 15 and Definition 6 on p. 39, p. 40](<https://proceedings.neurips.cc/paper_files/paper/2024/file/c3fa3a7d50b34732c6d08f6f66380d75-Paper-Conference.pdf#page=40>) — Theorem 15 states this target regret with a total source budget proportional to the displayed expression with exponent four. Its proof starts with a budget per source.
- **Sam et al. · Dec 2024** · [Section 6, with Theorems 2 and 10, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/c3fa3a7d50b34732c6d08f6f66380d75-Paper-Conference.pdf#page=9>) — One-mode transfer can use a quadratic coefficient dependence, but its target regret retains a polynomial dependence on either state count or action count. The authors distinguish those rates from the question where target regret avoids both.
- **Sam et al. · Dec 2024** · [Theorem 13, with Assumptions 9–10 and Definition 5, p. 35](<https://proceedings.neurips.cc/paper_files/paper/2024/file/c3fa3a7d50b34732c6d08f6f66380d75-Paper-Conference.pdf#page=35>) — For a joint state-action feature and a different coefficient, two source instances require quadratically many source samples to distinguish. This does not give a quartic end-to-end lower bound for the two separately transferred factor spaces.
- **Agarwal et al. · Jul 2023** · [Theorem 3, with Assumptions 2.1–2.2 on pp. 4–5, p. 8](<https://proceedings.mlr.press/v195/agarwal23b/agarwal23b.pdf#page=8>) — A shared joint feature and a pointwise span condition on transition measures give a different source-budget and target-regret tradeoff. Its two coefficient summaries do not quantify transfer of separate orthonormal state and action factors.

The authors ask about a quartic lower bound. This version tests whether a fixed power can be saved while retaining the stated target regret, with α at least one so both horizon conditions in the statement and proof apply. A negative answer would leave room for smaller improvements. A reduction that introduces polynomial dependence on S or A into target regret falls outside this comparison.

## Source

Tyler Sam, Yudong Chen, Christina Lee Yu · [The Limits of Transfer Reinforcement Learning with Latent Low-rank Structure](<https://proceedings.neurips.cc/paper_files/paper/2024/file/c3fa3a7d50b34732c6d08f6f66380d75-Paper-Conference.pdf#page=9>) · NeurIPS 2024 proceedings (December 2024) · Section 6, discussion of the fully factorized Tucker-rank case, with Definition 6 and Theorem 15 on pp. 39–40, p. 9.

[Preprint formulation · October 2024, p. 9](<https://arxiv.org/pdf/2410.21601v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-530) · [All questions](../../../README.md)
