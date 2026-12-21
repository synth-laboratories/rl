# Can each hidden context cost just one factor of the state–action count?

FRL-161 · Revision 1 · Open question · Posed 9 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-161.html)

Partial observability › Hidden context learning · Latent MDPs · PAC episode complexity

The learner sees states and rewards while an unknown context changes the dynamics from episode to episode. Can the episode count scale with one factor of SA per possible context?

## Formulation

Consider M unknown MDPs on a common set of S states and A actions. Each fresh episode independently draws one component from an unknown mixture and uses it for H steps, with H strictly greater than 2M. The initial law can depend on the component. Given the component and current state and action, the next state and reward are drawn independently from time-homogeneous kernels. Rewards take values in a finite alphabet R in [−1,1]. The learner knows M and observes the states and rewards in ordinary episodes. The context is never revealed. The benchmark is the best expected total reward over policies using the full observable history.

$$
V^*-V^{\hat\pi}\le\epsilon,\quad N\le(SA)^M\operatorname{poly}(S,A,H,M,|\mathcal R|,1/\epsilon,\log(1/\delta))
$$

For every such mixture and every ε and δ in (0,1), can a learner output a policy satisfying the value bound with probability at least 1−δ after at most N episodes? The display gives a uniform PAC version of the authors’ exponent question, using the finite-reward setting of the later upper bound. The polynomial has universal coefficients and degree as M varies. Computation is unrestricted.

## What the evidence establishes

- **Kwon et al. · Dec 2024** · [Theorem 4.5 and Section 5, Tightness of the Result on p. 10, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/96bbdd0ed2a9e7cd2fb7caf2fae15f3d-Paper-Conference.pdf#page=9>) — LMDP-OMLE establishes tractability at each fixed M without separation. Its episode bound includes a polynomial in S, A and H raised to 2M−1. The authors revisit the exponent gap in Section 5.
- **Kwon et al. · Dec 2021** · [Theorem 3.1, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2021/file/cd755a6c6b699f3262bcc2aa46ab507e-Paper.pdf#page=4>) — The worst-case lower bound is Ω((SA/M)ᴹ/ε²). Its hard family has deterministic transitions and allows stochastic rewards.
- **Kwon et al. · 9 Feb 2021** · [Theorem A.1, p. 20](<https://arxiv.org/pdf/2102.04939v1#page=20>) — Theorem A.1 gives an episode bound with a factor (SA)ᴹ when the component MDPs are deterministic.
- **Chen et al. · Jun 2024** · [Corollary 4.4, p. 10](<https://proceedings.mlr.press/v247/chen24c/chen24c.pdf#page=10>) — With a known deterministic reward, strong pairwise separation of the component dynamics and episodes long enough relative to separation, the episode bound is polynomial with fixed degree in the number of components.
- **Kwon et al. · Jul 2023** · [Theorem 4.4, p. 7](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=7>) — With shared transitions and initial law, higher-order reward statistics give an episode bound with a factor (SA) raised to min(2M−1,H). The component is hidden in this model too.

Observing a noisy proxy for the context or imposing a lower bound on how distinguishable components are changes the problem.

## Source

Jeongyeol Kwon, Yonathan Efroni, Constantine Caramanis, Shie Mannor · [RL for Latent MDPs: Regret Guarantees and a Lower Bound](<https://arxiv.org/pdf/2102.04939v1#page=20>) · arXiv 2102.04939v1 · Appendix A.2, paragraph following Theorem A.1, p. 20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-161) · [All questions](../../../README.md)
