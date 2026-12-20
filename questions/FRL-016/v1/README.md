# Can regret grow as the square root of episodes in latent MDPs?

FRL-016 · Revision 1 · Open question · Posed 3 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-016.html)

Partial observability › Latent context · Hidden episode type · Regret

Each episode has a hidden type that changes the environment. Learning a good final policy may require costly exploration along the way.

## Formulation

Each episode independently selects one of M tabular MDPs from an unknown mixture. Each type has time-homogeneous transition and reward laws and stays fixed within the episode. The paper considers a constant number of types and H above 2M. The learner sees states, actions and rewards with finite support in [−1,1]. Initial laws, transitions and rewards may depend on the hidden type. The comparator is the best policy using the same observable history, averaged over the mixture.

$$
R_T=\sum_{t=1}^T\left(V^\star-V^{\pi_t}\right)
$$

Can an online learner guarantee order √T cumulative regret up to logs, with a factor polynomial in S and A raised to order M? State the dependence on horizon H, reward support and confidence. The general model gives no context labels, separation or hints.

## What the evidence establishes

- **Kwon et al. · Dec 2024** · [Theorem 4.5, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/96bbdd0ed2a9e7cd2fb7caf2fae15f3d-Paper-Conference.pdf#page=9>) — For H above 2M, LMDP-OMLE learns a near-optimal policy with polynomial sample dependence on the dimensions at fixed M. The collection policies force particular actions at designated times within ordinary episodes.
- **Kwon et al. · Dec 2021** · [Theorems 3.3–3.4, pp. 6–7, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2021/file/cd755a6c6b699f3262bcc2aa46ab507e-Paper.pdf#page=6>) — Square-root regret is possible with a context label after each episode, or with assumptions including separation, sufficient horizon and good initialization.
- **Kwon et al. · 3 Jun 2024** · [§7 · regret guarantees, p. 13](<https://arxiv.org/pdf/2406.01389v1#page=13>) — The first public version distinguishes square-root regret from the cost of learning a single good policy.

Regret charges the learner for the performance of its exploration policies. Even the best comparator must infer the episode’s type from observations.

## Source

Jeongyeol Kwon, Shie Mannor, Constantine Caramanis, Yonathan Efroni · [RL in Latent MDPs is Tractable: Online Guarantees via Off-Policy Evaluation](<https://proceedings.neurips.cc/paper_files/paper/2024/file/96bbdd0ed2a9e7cd2fb7caf2fae15f3d-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · §5 · regret guarantees, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-016) · [All questions](../../../README.md)
