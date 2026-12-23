# Can we compute the farthest compatible reward score efficiently?

FRL-562 · Revision 1 · Open question · Adapted from the formulation of 30 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-562.html)

Imitation learning › Inverse reinforcement learning · Known discounted tabular MDP with a fully observed optimal demonstrator · Maximum distance to a compatible unit-span reward

Two rewards can make the same demonstration optimal. How far could the demonstrator’s actual reward be from an estimate, after removing arbitrary scale?

## Formulation

Take a known finite tabular discounted MDP with rational transition probabilities, a rational initial-state distribution, a rational discount β∈[0,1), and a rational feature map φ(s,a)∈ℝᵈ. For any real coefficient vector θ∈ℝᵈ let J_θ(σ) be expected discounted return from the given initial distribution under policy σ and reward φ(s,a)ᵀθ. Write ‖θ‖_D=max_σ J_θ(σ)−min_σ J_θ(σ). The input includes a deterministic stationary expert policy π, a rational center c with ‖c‖_D=1, and a rational threshold b∈[0,2]. Let K(π) consist of all θ for which π is optimal from every state, with ties permitted. Promise that K(π) contains a vector of positive span. The rational tables, policy, dimension, center and threshold are supplied in binary. The center need not make the expert optimal.

$$
s_{\max}(\pi,c)=\max_{\theta\in K(\pi):\,\|\theta\|_D=1}\|\theta-c\|_D,\qquad s_{\max}(\pi,c)\ge b.
$$

Is there a deterministic algorithm that decides the displayed inequality on every promised input in time polynomial in its total bit length, with d part of the input? Equality counts as yes. This is a rational threshold version of Chi’s general complexity question.

## What the evidence establishes

- **Chi · Dec 2026** · [Proposition 5, with §4.2 on p. 4 and Theorem 1 on p. 5, p. 9](<https://chi-shan0707.github.io/cp-irl/paper/main_full9_revised.pdf#page=9>) — A linear program computes the minimum distance to the unnormalized compatible cone. With a supplied width bound on the normalized compatible set, Theorem 1 converts a calibrated radius into a containment guarantee under its assumptions.
- **Chi · 6 Oct 2026** · [Appendix D, pp. 14–16, and Section 6 on p. 8, p. 14](<https://chi-shan0707.github.io/cp-irl/paper/main.pdf#page=14>) — The author revision computes the exact farthest score in a one-state self-loop example with two reward features. The normalized compatible set is a line segment in that example.
- **Lin et al. · Dec 2024** · [Theorems 2–3 and Assumption 2 on p. 3, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7423902b5534e2b267438c85444a54b1-Paper-Conference.pdf#page=7>) — For a general inverse optimization model, a conformal set intersects the compatible objectives with the stated coverage. A supplied Euclidean diameter bound yields a decision-quality guarantee.

The reward directions that add the same value to every policy have zero span. All policy comparisons in the objective share the supplied initial distribution. The expert is supplied as a complete policy and its optimality constraints range over every state. The required decision is deterministic and exact.

## Source

Yuhan Chi · [Calibrating What Behavior Can Identify: Conformal Reward Sets for Inverse Reinforcement Learning](<https://chi-shan0707.github.io/cp-irl/paper/main_full9_revised.pdf#page=7>) · NeurIPS 2026 PUDM workshop · accepted manuscript · Section 6, discussion of computational complexity. Section 4.3, pp. 4–5, defines the normalized set and displays the maximum on p. 5., p. 7.

[Camera-ready formulation · September 2026, p. 7](<https://raw.githubusercontent.com/Chi-Shan0707/cp-irl/4553b426876222a6b16cd0029bf954425a806bd0/paper/main.pdf#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-562) · [All questions](../../../README.md)
