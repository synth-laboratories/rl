# Can one agent learn periodic control without resets?

FRL-110 · Revision 1 · Open question · Posed 12 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-110.html)

Exploration › Reset-free learning · Tabular MDPs · Periodic regret

A periodic policy brings a system back to the same distribution at the end of each block. Can one continuing trajectory suffice to compete with the best periodic policy in hindsight?

## Formulation

Use a finite tabular MDP with unknown stage-dependent transitions repeated in N-step blocks. One agent starts from a prescribed state–action law ρ, follows a randomized Markov policy πₜ each block and carries its terminal pair forward. At block start the learner is given the law ρₜ obtained by propagating ρ through its previous policies. At block end it sees its trajectory and the full loss Fₜ, a sum of convex ℓ-Lipschitz functions of the stage occupancy laws. A periodic policy fixes ρ under its N-step kernel. Assume such a policy exists and every periodic policy's kernel contracts ℓ₁ by a common factor α below one. Periodic regret after T blocks compares total loss with a fixed periodic policy and adds γ times the sum of ℓ₁ deviations of the starting laws from ρ, for fixed positive γ.

$$
\Pr\!\left[\sup_{\pi:\,\rho P^\pi=\rho}R_T(\pi)\le b_T\right]\ge1-\delta,\quad b_T=o(T)
$$

For every confidence level and fixed problem parameters, can a single learner guarantee a uniform sublinear upper bound over the allowed transition models and loss sequences? This formalizes the single-agent question within Framework 1. The given starting law is the distribution propagated through the chosen policy sequence. Its definition uses the full law even though the observed boundary pair determines the actual next start.

## What the evidence establishes

- **Moreno et al. · Feb 2026** · [Theorem 4, p. 10](<https://raw.githubusercontent.com/mlresearch/v313/main/assets/moreno26a/moreno26a.pdf#page=10>) — With a known law at each block boundary and multiple agents, the reset-free algorithm achieves a high-probability periodic regret bound of order T to the three-quarter power up to logs, with a lower-order square-root term.
- **Moreno et al. · Feb 2026** · [Theorem 8, p. 12](<https://raw.githubusercontent.com/mlresearch/v313/main/assets/moreno26a/moreno26a.pdf#page=12>) — When the current law is unknown, the authors get the same leading exponent with stronger contraction and permission to reset one of the agents at each block boundary.
- **Chandrasekaran & Tewari · Jul 2023** · [Theorem 5.6, p. 7](<https://proceedings.mlr.press/v216/chandrasekaran23a/chandrasekaran23a.pdf#page=7>) — With known dynamics, full loss feedback and a suitable stay action, one continuing agent achieves square-root expected regret against a stationary policy in a communicating MDP. The comparator has no terminal law constraint.
- **Lee et al. · 15 Jun 2026** · [Theorem 3.3, p. 7](<https://arxiv.org/pdf/2606.16729v1#page=7>) — A single trajectory of a fixed behavior policy in a weakly communicating MDP suffices to learn an approximately optimal average-reward policy for a fixed reward. Periodic regret compares with a hindsight policy under changing losses.

The question concerns a single continuing trajectory and nonlinear losses of the induced laws, with an exact terminal law constraint on the comparator.

## Source

Bianca Marin Moreno, Margaux Brégère, Pierre Gaillard, Nadia Oudjane · [Online Markov Decision Processes with Terminal Law Constraints](<https://raw.githubusercontent.com/mlresearch/v313/main/assets/moreno26a/moreno26a.pdf#page=6>) · ALT 2026 · PMLR 313 · Section 2.3, Learning frameworks, p. 6.

[Original formulation · January 2026 preprint, p. 6](<https://arxiv.org/pdf/2601.07492v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-110) · [All questions](../../../README.md)
