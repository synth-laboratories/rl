# What do extra actions cost when two training runs must agree?

FRL-058 · Revision 1 · Open question · Posed 16 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-058.html)

Learning theory › Replicable learning · Episodic interaction · Transition samples

Two learners share a random seed but see different episodes. Both must learn to play well and usually return exactly the same policy. How does that extra demand change the cost of having many actions?

## Formulation

Use an unknown tabular MDP with S states, A ≥ 2 actions, fixed horizon H ≥ 2, a common start distribution, stage-dependent dynamics and rewards in [0,1]. Allow adaptive interaction through whole episodes. Count each observed transition and reward as one step. Require a deterministic Markov policy within εH of optimal expected return from the start with probability at least 0.999. For independent copies of the same environment and shared learner seed ξ, require

$$
\Pr\{\widehat\pi_1(\xi)=\widehat\pi_2(\xi)\}\ge 1-\rho
$$

Find the minimax sample budget as S and A vary, up to logarithms, for small fixed ε and ρ. Is the joint S²A cost necessary? Policies must agree at every state and stage, including rare ones.

## What the evidence establishes

- **Hopkins et al. · Jul 2026** · [Theorems 1.3–1.5, p. 3](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/hopkins26b/hopkins26b.pdf#page=3>) — The episodic upper bound scales as S²A and the general lower bound as S² at fixed horizon and tolerances, up to logarithms. Parallel sampling has a matching S²A lower bound.
- **Banihashem et al. · 12 Apr 2026** · [Theorem 9, p. 19](<https://arxiv.org/pdf/2604.10423v1#page=19>) — A composition theorem handles parallel best-arm problems. It counts samples per instance and arm, so the total still pays for all arms.
- **Hopkins et al. · Jul 2026** · [Section 1.6, p. 8](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/hopkins26b/hopkins26b.pdf#page=8>) — In the hard episodic examples, a learner can rule out all but two actions per state early on.

Even ordinary learning can cost order SA. The question is whether replication multiplies the quadratic state cost by A.

## Source

Max Hopkins, Sihan Liu, Christopher Ye, Yuichi Yoshida · [From Generative to Episodic: Sample-Efficient Replicable Reinforcement Learning](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/hopkins26b/hopkins26b.pdf#page=8>) · ICML 2026 · Section 1.6, p. 8.

[Original formulation · 2025 preprint, p. 15](<https://arxiv.org/pdf/2507.11926v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-058) · [All questions](../../../README.md)
