# Can reward-free exploration cover a Block MDP with fewer episodes?

FRL-222 · Revision 1 · Open question · Posed 12 Apr 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-222.html)

Exploration › Block MDP exploration · Reward-free episodes · Episodes to cover latent states

A policy cover offers a way to reach each hidden state that an agent can reach reliably. Can an efficient learner build such a cover with better dependence on the number of states, actions or stages?

## Formulation

Use an unknown H-stage layered Block MDP with S latent states in total and A actions. Distinct latent states have disjoint observation supports. A supplied finite class Φ contains the true decoder. The learner collects episodes from the initial law and observes actions and observations. Rewards and latent states are hidden. Allow the log-loss oracle in MusIK that fits a decoder and a conditional distribution of action and policy index from a pair of observations. With probability at least 1−δ, return one policy collection per stage. Each latent state whose best reach probability under a policy using only the current observation is at least ε must have a cover policy reaching it with at least one-quarter of that probability. Cover policies may use observation histories.

$$
N=\widetilde O\!\left(A^{2-\eta_A}S^{10-\eta_S}H^{4-\eta_H}\frac{AS^3+\log(|\Phi|H^2/\delta)}{\epsilon^2}\right),\quad \eta_A+\eta_S+\eta_H>0
$$

The authors ask for better dependence on S, A or H while retaining computational efficiency. One precise target is to reduce at least one leading power by a fixed positive amount with no increase in the others, keeping the same inverse-square cutoff dependence and the same cover guarantee. The nonnegative improvements in the formula specify that benchmark.

## What the evidence establishes

- **Mhammedi et al. · Jul 2023** · [Theorem 3.2 and Equation (3), p. 6](<https://proceedings.mlr.press/v202/mhammedi23a/mhammedi23a.pdf#page=6>) — MusIK learns a quarter-factor cover using an inverse-square dependence on the cutoff. Its episode bound has leading factors A²S¹⁰H⁴ and an additional term that contains AS³.
- **Amortila et al. · Jul 2024** · [Theorem E.1 and Example E.2, p. 28](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/amortila24a/amortila24a.pdf#page=28>) — The Block MDP specialization gives better state dependence for a pushforward coverage objective. It uses occupancy mixtures and has inverse-fifth-power accuracy dependence.
- **Zhang et al. · Jul 2022** · [Theorem 4.1 and Figure 1 on p. 2, p. 6](<https://proceedings.mlr.press/v162/zhang22aa/zhang22aa.pdf#page=6>) — BRIEE attains near-optimal reward-directed control without a minimum reachability assumption. Its accuracy dependence is inverse fourth power.

Access to a simulator that can restart from a previously observed state changes the sampling model.

## Source

Zakaria Mhammedi, Dylan J. Foster, Alexander Rakhlin · [Representation Learning with Multi-Step Inverse Kinematics: An Efficient and Optimal Approach to Rich-Observation RL](<https://proceedings.mlr.press/v202/mhammedi23a/mhammedi23a.pdf#page=7>) · ICML 2023 · Section 3.3, paragraph after Theorem 3.2 beginning on p. 6, p. 7.

[Original formulation · April 2023 preprint, p. 9](<https://arxiv.org/pdf/2304.05889v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-222) · [All questions](../../../README.md)
