# Can posterior sampling keep policy regret low against an adapting opponent?

FRL-215 · Revision 1 · Open question · Posed 1 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-215.html)

Partial observability › Policy regret · Partially observable opponent learning · Bayesian policy regret

An opponent can react to the learner's choice of policy. Can the learner explore by sampling models of the world and the opponent while still competing with the best policy under the reaction it would have elicited?

## Formulation

Take an H-step finite partially observable Markov game. The learner sees only its own observation-action history and earns a stage reward in [0,1] determined by its observation. Fix a learner policy class Π. The opponent uses a time-invariant response to the last m deployed policies, including the current one. Use Arora’s Assumptions 2.3, 2.4 and 3.1. Draw the true world and stationary response jointly from any known prior on a finite regular model class Ξ. At each epoch sample a joint model from the posterior based on earlier stabilized episodes and deploy a policy optimal in that model. Use m−1 warm-up episodes and a cap of 2^e further episodes in epoch e, with data-dependent stopping allowed below the cap.

$$
\mathbb E[\operatorname{PR}(T)]\le\widetilde O\!\left(H\sqrt{\bar\beta_T d_E T}+mH\right)
$$

Does a stopping rule give the displayed Bayesian expected bound uniformly over such priors and compatible opponent responses, counting every episode? Policy regret compares expected returns against the actual responses to those of the best fixed policy against its own stationary response. The finite prior and Bayesian expectation specify a version of Arora’s proposed analogue. Let d_E be the worst channel-sum aggregate Eluder dimension over true models in Ξ at scale 1/(2T). Set β̄_T=H(1+log|Ξ|+mB₀), with B₀ the uniform log-likelihood-ratio bound.

## What the evidence establishes

- **Arora · Jul 2026** · [Theorem 3.3 and Proposition D.5 on p. 29, p. 7](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/arora26b/arora26b.pdf#page=7>) — Optimistic joint maximum likelihood with adaptive epoch termination attains this statistical scale with high probability. Running that optimistic algorithm for the full epoch caps can give linear policy regret.
- **Qiu et al. · Dec 2023** · [Theorem 2, p. 8](<https://papers.neurips.cc/paper_files/paper/2023/file/545a674417b8c4bcae96eceffad1c4f0-Paper-Conference.pdf#page=8>) — A value-tilted posterior over models gives square-root expected regret in partially observable zero-sum games under its complexity and prior conditions. Its comparator is the game’s Nash value.
- **Nguyen-Tang & Arora · Jul 2025** · [Theorem 1, p. 8](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/nguyen-tang25a/nguyen-tang25a.pdf#page=8>) — For fully observable Markov games with function approximation, batch optimistic learning achieves a square-root policy-regret bound under its memory, response and Eluder-type conditions.

The fixed comparison policy induces its own opponent response. Only stabilized episodes contribute to the posterior, while all episodes count toward regret.

## Source

Raman Arora · [Minimax-Optimal Policy Regret in Partially Observable Markov Games](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/arora26b/arora26b.pdf#page=9>) · ICML 2026 · Section 5.4, Computational Considerations, p. 9.

[Original formulation · June 2026 preprint, p. 9](<https://arxiv.org/pdf/2606.02363v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-215) · [All questions](../../../README.md)
