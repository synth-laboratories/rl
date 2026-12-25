# Can a polynomial-time algorithm beat the 2-approximation barrier for heterogeneous monotone restless multi-armed bandits?

FRL-628 · Revision 1 · Open question · Adapted from the formulation of 25 Nov 2007 · [FrontierRL](https://frontierrltheory.com/questions/frl-628.html)

Planning › Restless bandits · Heterogeneous monotone arms · Polynomial-time approximation ratio

General restless bandits are PSPACE-hard to approximate, whereas heterogeneous monotone and two-state feedback restless bandits admit a polynomial-time 2-approximation via the Whittle linear relaxation. Can any polynomial-time algorithm strictly beat factor 2, or is a constant barrier inherent?

## Formulation

A heterogeneous finite-state monotone restless multi-armed bandit consists of N independent Markovian arms i in [N] with finite state spaces S_i, active and passive transition matrices P_i^(1) and P_i^(0), nonnegative rewards r_i(s), and activation budget B = 1 (or general B in [N]) per step. In the monotone and two-state feedback subclasses, each arm's belief or reward state satisfies stochastic monotonicity under passive evolution and resets upon observation. Let OPT be the optimal infinite-horizon average (or discounted) expected reward across all coupled policies.

$$
\mathrm{ALG}(\mathcal{I}) \ge \left(\frac{1}{2} + c\right)\mathrm{OPT}(\mathcal{I}) \qquad \text{in }\operatorname{poly}\!\Bigl(\sum_{i=1}^{N}|S_i|\Bigr)\text{ time, } c > 0.
$$

Does there exist a universal constant c greater than 0 and a polynomial-time algorithm achieving a (2 − c')-approximation (or a PTAS) for all heterogeneous finite-N monotone or two-state feedback restless bandits, or are these subclasses APX-hard with an exact integrality or computational barrier at 2?

## What the evidence establishes

- **Guha et al. · 25 Nov 2007** · [Sections 3–5, pp. 4–11, p. 11](<https://arxiv.org/pdf/0711.3861v1#page=11>) — Proves a polynomial-time 2-approximation for monotone restless bandits and a (2+ε)-approximation for feedback restless bandits via Lagrangian relaxation, leaving beating factor 2 open.
- **Narasimha & Gast · 1 Sept 2026** · [Theorem 5, p. 13, p. 13](<https://arxiv.org/pdf/2511.08097v2#page=13>) — Establishes vanishing per-arm optimality loss O(τ/√N) in large-N regimes via receding-horizon fluid control, leaving worst-case finite-N heterogeneous approximation ratios at 2.

Asymptotic N-to-infinity optimality for homogeneous populations with linear budget B = αN does not resolve finite-N heterogeneous worst-case approximation. General non-monotone restless bandits are already PSPACE-hard to approximate.

## Source

Sudipto Guha, Kamesh Munagala, Peng Shi · [Approximation Algorithms for Restless Bandit Problems](<https://arxiv.org/pdf/0711.3861v1#page=11>) · arXiv 0711.3861v1 · Section 5, Further Results and Open Questions, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-628) · [All questions](../../../README.md)
