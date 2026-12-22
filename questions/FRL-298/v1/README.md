# Can a fixed critic budget keep policy mirror descent stable?

FRL-298 · Revision 1 · Open question · Posed 11 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-298.html)

Optimization › Actor–critic stability · General action spaces · Critic norm and policy KL

Each policy update can follow several value updates. Can the actor use the same number of critic updates throughout training and keep both iterates stable?

## Formulation

Take a discounted Markov decision process on Polish state and action spaces with bounded cost c and a positive Kullback–Leibler (KL) penalty weight τ relative to an action law μ. Unit-bounded features ϕ represent each regularized action-value function for policies whose log densities relative to μ are uniformly bounded across states and actions. Let b be the positive smallest eigenvalue of E_β[ϕϕᵀ] for a fixed state-action law β, and Γ=(1−γ)(1−√γ)b. Start from any such policy and a finite critic vector θ. Algorithm 2 takes M(n) exact temporal-difference steps θ←θ−hE[(Q−T_πQ)ϕ], with Q=θᵀϕ, T_π the regularized Bellman operator and expectation under the current policy's discounted state-action occupancy initialized at β. It then minimizes the candidate action law's expected updated soft advantage plus λ⁻¹ times KL to the current law, separately at each state. Use fixed h in (0, Γ/[6(1+γ)²]] and τλ in (0,1).

$$
\sup_{n\ge0}\left(\|\theta_n\|_2+\sup_{s\in\mathcal S}\mathrm{KL}(\pi_n(\cdot\mid s)\|\mu)\right)<\infty
$$

For every such instance with γ in (0,1), eligible initialization and pair of step sizes, can one integer m ≥ 1 chosen before training make M(n) = m satisfy the displayed bound? Both m and the bound may depend on the instance and initialization. This isolates the constant-schedule case of the authors’ minimum-budget question and uses the critic step range of the supporting stability lemma.

## What the evidence establishes

- **Zorba et al. · 11 Feb 2026** · [Theorems 4.2 and 4.4, p. 6](<https://arxiv.org/pdf/2602.10838v1#page=6>) — The critic contracts toward the current policy’s value for a fixed actor. A schedule that grows logarithmically with the number of policy updates guarantees stability for every discount.
- **Zorba et al. · 11 Feb 2026** · [Theorem 3.4 and Corollary 3.2 on p. 4, p. 5](<https://arxiv.org/pdf/2602.10838v1#page=5>) — A single critic step guarantees stability in the small-discount regime subject to the theorem’s step-size conditions. It also suffices with finitely many actions and a full-support reference law.
- **Zorba et al. · 1 Jun 2026** · [Corollaries 5.1 and 5.2 and Theorem 6.3 on p. 7, p. 6](<https://arxiv.org/pdf/2510.14898v2#page=6>) — The continuous-time dynamics avoid finite-time blow-up under a timescale condition. An exponentially increasing critic timescale gives an exponential bound on the best value along the flow.
- **Zorba & Valko · 28 Sept 2026** · [Assumption 1 and Theorem 1 on p. 7, p. 6](<https://arxiv.org/pdf/2609.35466v1#page=6>) — A projected Gaussian actor can track mirror-descent targets with one actor gradient step under curvature conditions and a uniformly accurate critic oracle.

Each TD update uses exact expectations under the specified occupancy law. The same stability question for sampled trajectories concerns a different iteration.

## Source

Denis Zorba, David Šiška, Lukasz Szpruch · [Mirror descent actor-critic methods for entropy regularised MDPs in general spaces: stability and convergence](<https://arxiv.org/pdf/2602.10838v1#page=6>) · arXiv 2602.10838v1 · Section 4, February 2026 preprint, question following Algorithm 2, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-298) · [All questions](../../../README.md)
