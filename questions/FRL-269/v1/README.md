# Can a learner efficiently match return distributions without knowing the reward?

FRL-269 · Revision 1 · Open question · Posed 15 Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-269.html)

Imitation learning › Distributional imitation · Known dynamics · Worst-case Wasserstein error

The same demonstrations can be scored under many possible rewards. Can a learner efficiently find one policy whose return distribution matches the demonstrations across all of them?

## Formulation

Consider a finite-horizon tabular MDP with known rational transitions, state set S, action set A, horizon H, and a fixed initial state. The input includes N independent reward-free expert trajectories and a rational resolution θ in (0,1]. For each time-indexed reward table r in [0,1], let ηᵣ(π) be the law of its unrounded undiscounted total under policy π. Let η̂ᵣ be the empirical law on the demonstrations after rounding each entry of r to the nearest nonnegative multiple of θ at most 1, with a fixed tie rule. One reward-independent policy is compared with all randomized history-dependent policies. Use one-dimensional Wasserstein-1 distance.

$$
F(\widehat\pi)\le\inf_{\pi\in\Pi_{\rm NM}}F(\pi)+\alpha,\quad F(\pi)=\sup_{r\in[0,1]^{S\times A\times H}}W_1(\eta_r^\pi,\widehat\eta_r)
$$

The authors ask for efficient optimization of Equation (12). Here the editorial convention requires an additive tolerance α in (0,H], runtime polynomial in the input length, 1/θ and 1/α, and polynomial-time evaluation of next-action probabilities. A supremum handles boundaries where rounding makes the objective discontinuous.

## What the evidence establishes

- **Lazzati & Metelli · Apr 2026** · [Section 5, Theorems 5.1 and 5.2, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2026/file/83ae75c127e2a3ea3315379020f8c19f-Paper-Conference.pdf#page=7>) — The same demonstrations estimate expert return laws uniformly over reward tables. A solution of Equation (12) then transfers the empirical guarantee to the true expert laws.
- **Lazzati & Metelli · Apr 2026** · [Section 4.3, Theorem 4.4 and Equation (10) on p. 7, p. 6](<https://proceedings.iclr.cc/paper_files/paper/2026/file/83ae75c127e2a3ea3315379020f8c19f-Paper-Conference.pdf#page=6>) — For a known reward, RS-KT solves a polynomial-size linear program that tracks its discretized cumulative total as part of the state.
- **Lazzati & Metelli · Apr 2026** · [Appendix C.4, Algorithm 4 and Equation (24), p. 37](<https://proceedings.iclr.cc/paper_files/paper/2026/file/83ae75c127e2a3ea3315379020f8c19f-Paper-Conference.pdf#page=37>) — A finite specified menu has a linear program tracking one rounded total per reward. The product state space is exponential in the menu size.
- **Nietert et al. · Nov 2022** · [Section 5.2, Proposition 6 and Remark 10, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2022/file/b4bc180bf09d513c34ecf66e53101595-Paper-Conference.pdf#page=8>) — For two fixed distributions, subgradient search for a maximum projected Wasserstein-2 distance gives a local guarantee. Their global search can require exponentially many evaluations in dimension.

Knowing the reward before policy construction allows the policy to summarize its history by accumulating that reward.

## Source

Filippo Lazzati, Alberto Maria Metelli · [Imitation Learning as Return Distribution Matching](<https://proceedings.iclr.cc/paper_files/paper/2026/file/83ae75c127e2a3ea3315379020f8c19f-Paper-Conference.pdf#page=8>) · ICLR 2026 · Section 5, question following Theorem 5.2 and Equation (12), p. 8.

[Original formulation · September 2025 preprint, p. 8](<https://arxiv.org/pdf/2509.12026v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-269) · [All questions](../../../README.md)
