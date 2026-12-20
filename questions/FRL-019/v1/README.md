# Is latent coverage enough to learn from rich observations?

FRL-019 · Revision 1 · Open question · Posed 23 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-019.html)

Exploration › Representation learning · Latent dynamics · Episodes

An agent can represent the hidden state, but has to discover the right decoder. Does coverage of every latent policy control the extra data it needs?

## Formulation

Start with a finite class of H-step MDPs on latent states S. Rewards are nonnegative and total reward is at most one per episode. Each hidden state emits a rich observation, with disjoint supports for distinct states. A known finite decoder class Φ contains the true map back to latent states. The learner sees only observations, actions and rewards in ordinary episodes. It receives no state labels or intermediate resets. In each base model, dₕ is the latent state-action distribution for any stochastic Markov policy π. The reference distributions μₕ may depend on the model.

$$
C_{\rm cov}=\inf_{\mu_1,\ldots,\mu_H}\sup_{h,\pi}\left\|d_h^\pi/\mu_h\right\|_\infty
$$

If this coefficient is uniformly bounded, can a learner find an ε-optimal policy with probability at least 1 − δ using polynomially many episodes in C_cov, H, log of the model count, log |Φ|, 1/ε and log(1/δ), independently of the raw state and observation counts?

## What the evidence establishes

- **Amortila et al. · 23 Oct 2024** · [Theorem 3.2, p. 7](<https://arxiv.org/pdf/2410.17904v1#page=7>) — A stronger condition covers every one-step transition distribution and gives a guarantee with a doubly logarithmic dependence on the latent state count.
- **Amortila et al. · 23 Oct 2024** · [Appendix D.2 · all policies, p. 37](<https://arxiv.org/pdf/2410.17904v1#page=37>) — The hard tree can have exponential all-policy coverability. Covering only optimal policies in the model class allows smaller coefficients and has a separate negative result on pp. 33–34.

A decoder class and a model class are supplied here. A learner given only a class of optimal action values has different information.

## Source

Philip Amortila, Dylan J. Foster, Nan Jiang, Akshay Krishnamurthy, Zakaria Mhammedi · [Reinforcement Learning under Latent Dynamics: Toward Statistical and Algorithmic Modularity](<https://arxiv.org/pdf/2410.17904v1#page=16>) · arXiv 2410.17904v1 · §5 · statistical modularity, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-019) · [All questions](../../../README.md)
