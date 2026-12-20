# Does checking a few possible goals require quadratic exploration?

FRL-036 · Revision 1 · Conjecture · Posed 6 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-036.html)

Imitation learning › Inverse reinforcement learning · Linear MDP · Exploration episodes

A learner watches an expert and can try other actions. It wants to estimate how much better the expert could have done under each of a handful of proposed rewards.

## Formulation

Take a fixed start, H stages, measurable state and action spaces, and known unit-bounded d-dimensional features. Unknown stage transitions are linear combinations of signed measures whose vector of total variations has norm at most √d. Deterministic linear rewards lie in [−1, 1] with coefficient norms at most √d. An unknown Markov expert is optimal for a true reward that may lie outside the known set R of candidate rewards. Give the learner R and any finite number of independent expert demonstrations chosen in advance at no cost. Each records states and actions through the final action and resulting state. Allow adaptive exploration in episodes without rewards. For each r in R let C(r) be the optimal expected total reward less the expert’s expected total reward under r.

$$
\Pr\!\left(\max_{r\in\mathcal R}|\widehat C(r)-C(r)|\le\epsilon\right)\ge 1-\delta
$$

Are there fixed H ≥ 2, ε and δ in (0, 1/2) and a constant B ≥ 1 such that every uniformly correct learner needs a worst-case exploration budget at least quadratic in d up to logarithmic factors over sets of size one through B? Probability includes the demonstrations, exploration and learner randomness. The learner outputs all estimates after exploration.

## What the evidence establishes

- **Lazzati et al. · Dec 2024** · [Theorem 5.1 and following conjecture, p. 8](<https://papers.nips.cc/paper_files/paper/2024/file/62a9c80248963f348778a9c0bec060dd-Paper-Conference.pdf#page=8>) — CATY-IRL uses an exploration budget quadratic in d up to logarithms at fixed horizon, accuracy and confidence. The expert trajectories have a separate budget.
- **Lazzati et al. · Nov 2026** · [Section 5.4, p. 23](<https://www.jmlr.org/papers/volume27/25-0105/25-0105.pdf#page=23>) — The journal account raises the dimension question again. Its framework also allows experts who fall short of optimality.
- **Wagenmaker et al. · Jul 2022** · [Theorem 2 and Corollary 1, pp. 5–6, p. 6](<https://proceedings.mlr.press/v162/wagenmaker22b/wagenmaker22b.pdf#page=6>) — A lower bound for identifying a near-optimal policy requires the learner to output a policy. Here it only reports numerical gaps.
- **Meisami · 7 Dec 2026** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2612.11476v1#page=5>) — A preprint reports a near-quadratic lower bound for estimating the best value on a cube with unbounded Gaussian observations and no demonstrations. Transferring this to bounded dynamics with demonstrations requires a separate argument.

This fixed-budget reading isolates the conjectured dimension dependence. Count only the learner’s exploration episodes. The estimate guarantee in Definition 4.3 implies correct threshold decisions whenever the gap lies farther than ε from the threshold.

## Source

Filippo Lazzati, Mirco Mutti, Alberto Maria Metelli · [How to Scale Inverse RL to Large State Spaces? A Provably Efficient Approach](<https://arxiv.org/pdf/2406.03812v1#page=8>) · arXiv 2406.03812v1 · Discussion after Theorem 5.1, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-036) · [All questions](../../../README.md)
