# Can the latent state count disappear from the episode bound?

FRL-020 · Revision 1 · Open question · Posed 23 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-020.html)

Exploration › Representation learning · Latent dynamics · Episodes

Even when all successor distributions are covered, the known episode bound still depends weakly on the size of the hidden world.

## Formulation

Start with a finite class of H-step MDPs on latent states S. Rewards are nonnegative and total reward is at most one per episode. Each hidden state emits a rich observation, with disjoint supports for distinct states. A known finite decoder class Φ contains the true map back to latent states. The learner sees only observations, actions and rewards in ordinary episodes. It receives no state labels or intermediate resets. In every base model the one-step transition to each layer is dominated by a distribution over that layer, uniformly over predecessor states and actions. Use the initial law at the first layer.

$$
C_{\rm push}=\max_h\inf_{\mu_h}\sup_{s,a,s^\prime}\frac{P_{h-1}(s^\prime\mid s,a)}{\mu_h(s^\prime)}
$$

Can the episode count be polynomial in C_push, the action count, H, the logarithms of the model and decoder counts, 1/ε and log(1/δ), with no further dependence on |S|? The target is ε-optimality with probability at least 1 − δ.

## What the evidence establishes

- **Amortila et al. · 23 Oct 2024** · [Theorem 3.2 · part 1, p. 7](<https://arxiv.org/pdf/2410.17904v1#page=7>) — For the base models, direct latent-state observations give a sample bound without an extra state count.
- **Amortila et al. · 23 Oct 2024** · [Theorem 3.2 · part 2, p. 7](<https://arxiv.org/pdf/2410.17904v1#page=7>) — With an unknown decoder the proved polynomial bound also takes log log |S| as an argument. Appendix E.1 gives the proof.

This question keeps the stronger one-step condition fixed. Weakening that condition to occupancy coverage poses a separate question.

## Source

Philip Amortila, Dylan J. Foster, Nan Jiang, Akshay Krishnamurthy, Zakaria Mhammedi · [Reinforcement Learning under Latent Dynamics: Toward Statistical and Algorithmic Modularity](<https://arxiv.org/pdf/2410.17904v1#page=7>) · arXiv 2410.17904v1 · Discussion after Theorem 3.2, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-020) · [All questions](../../../README.md)
