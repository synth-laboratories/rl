# How much can a hidden reward context increase the cost of exploration?

FRL-570 · Revision 1 · Open question · Adapted from the formulation of 5 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-570.html)

Partial observability › Hidden reward contexts · Shared dynamics · Episode complexity

Each episode draws a hidden context that changes the reward law while leaving the physical dynamics fixed. How does the number of possible reward contexts affect the number of episodes needed to learn a near-optimal policy?

## Formulation

Consider a tabular reward-mixing MDP with S states, A actions, horizon H and M possible contexts. Each episode independently draws one unobserved context from fixed unknown mixing weights and keeps it throughout the episode. The unknown initial law and time-homogeneous transition kernel are shared by all contexts. Given the context and current state-action pair, the reward is drawn from that context’s reward kernel on a finite alphabet of size Z in [−1,1], independently of the next state. The learner is given M and interacts in ordinary episodes. At each step it observes the state, chooses an action, and observes the reward for the chosen pair and the next state when there is one. The benchmark is the optimal H-step expected cumulative reward over policies using the full observable history, averaged over the hidden context. For fixed H, Z, M, ε and δ, let N(n) be the smallest episode budget sufficient for every such problem with SA≤n to return an ε-optimal policy with probability at least 1−δ. The learner knows the sizes and accuracy parameters.

$$
\gamma(M)=\sup_{H,Z,\epsilon,\delta}\limsup_{n\to\infty}\frac{\log(1+N(n))}{\log n}.
$$

What is the order of γ(M) as M increases? The supremum ranges over positive integers H and Z and ε,δ in (0,1). Hold those parameters fixed while n grows. This isolates the worst exponent on the state-action count in the authors’ sample complexity gap.

## What the evidence establishes

- **Kwon et al. · Jul 2023** · [Theorems 4.4 and 4.6, p. 7, p. 7](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=7>) — The upper bound has an (SA)ᵈ factor with d=min(2M−1,H), up to logarithms and factors depending on the other parameters. On a fixed probability grid with denominator P and H greater than 2P log M, the exponent becomes 2P log M.
- **Kwon et al. · Jul 2023** · [Theorem 5.4, p. 8, and Appendix D.4, pp. 25–26, p. 8](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=8>) — Theorem 5.4 reports an exponent of at least a constant times √M for a binary hard family at constant confidence with horizon of order √M and ε below M raised to −C√M for a universal C. Rewards match on shorter action sequences. The final reward can distinguish the systems after the entire hidden sequence of actions.
- **Kwon et al. · Jul 2023** · [Lemma 5.3, p. 8, equation (23), p. 24, and Appendices D.3–D.4, pp. 25–26, p. 25](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=25>) — The information calculation needs care when actions depend on earlier rewards. Conditioning on an action sequence can select particular histories. In the specific binary construction, flipping the sign of the final bias leaves the divergence from a fair coin unchanged.
- **Kwon et al. · Dec 2024** · [Theorem 4.5, p. 9, and Section 5, p. 10, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/96bbdd0ed2a9e7cd2fb7caf2fae15f3d-Paper-Conference.pdf#page=9>) — A later upper bound for latent MDPs allows the transition kernel and initial law to depend on context and keeps a state-action exponent of order M. The tightness discussion uses a lower bound for that larger class.
- **Kwon et al. · 9 Feb 2021** · [Theorem 3.1, p. 7, and Appendix A.1, pp. 17–19, steps 4–6, p. 18](<https://arxiv.org/pdf/2102.04939v1#page=18>) — A lower bound of order (SA/M)ᴹ divided by ε² holds on a larger class. In that construction a fixed action can lead to the next state in one context and an absorbing state in another. Shared transitions rule out this example.

The initial law and transitions are identical in every context. No context labels, side information or direct reward queries are available. Computation is unrestricted. The order of limits is part of this adaptation. It permits small accuracy tolerances depending on M and ignores any factor independent of the state-action count and any fixed power of its logarithm.

## Source

Jeongyeol Kwon, Yonathan Efroni, Constantine Caramanis, Shie Mannor · [Reward-Mixing MDPs with Few Latent Contexts are Learnable](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=8>) · ICML 2023 · Section 6, p. 8, gap between upper and lower bounds. Definition 2.1 and Assumption 2.2, p. 3. Theorem 4.4 and Theorem 5.4 are on pp. 7–8., p. 8.

[First formulation · October 2022 preprint, Section 6, p. 13](<https://arxiv.org/pdf/2210.02594v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-570) · [All questions](../../../README.md)
