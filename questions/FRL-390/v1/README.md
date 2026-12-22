# Can every deployed policy meet a horizon-free learning rate?

FRL-390 · Revision 1 · Open question · Posed 31 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-390.html)

Exploration › Episodic exploration · Homogeneous tabular MDP · Uniform policy gap

A low cumulative regret can hide the occasional use of a poor policy very late in training. Can the quality of the policy used in every episode improve at a predictable rate, even when the episodes are arbitrarily long?

## Formulation

Consider an episodic MDP with S states, A actions and known horizon H. A fixed unknown transition kernel and a known nonnegative deterministic reward function are time-homogeneous. Every episode starts at a known state s₀ and total reward is at most one almost surely under every policy. Before episode t, the learner selects a possibly randomized stage-dependent Markov policy πₜ using past observations and private randomness. It executes that policy for one trajectory and observes states, actions and rewards. Let Δₜ = V₁*(s₀) − V₁^{πₜ}(s₀) be the expected-return gap of this selected policy. The learner knows S,A,H and δ, and has no simulator.

$$
\Pr\!\left(\forall t\ge1:\ \Delta_t\le\frac{C(SA)^c\log^c(eSAHt/\delta)}{\sqrt{t}}\right)\ge1-\delta
$$

Do there exist an algorithm and universal constants C,c greater than zero for all models, positive integer sizes and horizons, and δ in (0,1)? The same confidence event controls every deployed policy. Its value integrates the selected policy’s stagewise randomization, conditional on that policy itself. The homogeneous model, unit total-return bound, fixed start and unrestricted computation specify a statistical version of the authors’ question.

## What the evidence establishes

- **Liu et al. · Dec 2024** · [Theorem 5.1, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/f15cc4c30e8e5116e1e874e4895b74d0-Paper-Conference.pdf#page=9>) — Policy elimination achieves an inverse-square-root episode rate in the general model with stage-dependent dynamics and a prefactor S^{3/2} A^{1/2} H^{5/2} before logarithms.
- **Zhang et al. · Jun 2022** · [Theorem 1, p. 2](<https://proceedings.mlr.press/v178/zhang22a/zhang22a.pdf#page=2>) — Stationary-policy exploration achieves cumulative regret of order √(S⁹A³K) up to logarithms without dependence on H in the normalized model.
- **Zhou et al. · 22 Jul 2026** · [Theorem 3, p. 15](<https://arxiv.org/pdf/2607.19854v1#page=15>) — In the theorem’s stated large-dimension and horizon-divisibility regime, cumulative regret is of order √(SAK) + S⁸A³ up to logarithms independent of H. The proof works in a long-horizon regime.
- **Chen · 15 Dec 2026** · [Theorem 1.2, p. 2](<https://arxiv.org/pdf/2612.21737v2#page=2>) — Theorem 1.2 constructs normalized-return MDPs requiring regret above the log-free contextual-bandit scale by a factor of order √log m, where m is the construction parameter. The paper expresses the resulting separation in terms of the state count as order √log log log S. This is a cumulative-regret lower bound.

A guarantee for a separately returned recommendation or a sum of episode gaps leaves the instantaneous gap of each selected Markov policy uncontrolled.

## Source

Junyan Liu, Yunfan Li, Ruosong Wang, Lin F. Yang · [Uniform Last-Iterate Guarantee for Bandits and Reinforcement Learning](<https://proceedings.neurips.cc/paper_files/paper/2024/file/f15cc4c30e8e5116e1e874e4895b74d0-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 6, second research direction, p. 10.

[First explicit horizon-free question · arXiv v2, p. 10](<https://arxiv.org/pdf/2402.12711v2#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-390) · [All questions](../../../README.md)
