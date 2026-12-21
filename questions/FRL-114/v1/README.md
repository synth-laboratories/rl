# How fast does softmax policy gradient learn without a fixed budget?

FRL-114 · Revision 1 · Open question · Posed 21 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-114.html)

Optimization › Stochastic policy gradient · Finite stochastic bandit · Best expected gap

An exponential step schedule can be set for a known number of training rounds. Doubling the schedule length lets training continue without a fixed budget. How much does that change the rate?

## Formulation

Take a stochastic bandit with K≥2 arms. Conditional on the arm pulled, each reward is drawn independently from that arm’s fixed distribution on [0,1]. The unknown arm means r(a) are pairwise distinct. Start all logits at zero and set πₜ to their softmax. Pull Aₜ from πₜ, observe Rₜ and add ηₜRₜ(e_{Aₜ}−πₜ) to the logit vector, where e_a is the unit vector for action a. Run epochs of lengths Lⱼ=5000·2ʲ for j=0,1,…. For step i=1,…,Lⱼ of an epoch set ηₜ=(1/18)Lⱼ^(−i/Lⱼ). At each boundary restart only the schedule and carry over the logits. The number of pulls available is unknown to the learner. Let r∗ be the largest mean and Δ the minimum of |r(a)−r(b)| over a≠b.

$$
g_n=\min_{1\le t\le n+1}\mathbb E[r^*-\langle r,\pi_t\rangle]
$$

How fast does this quantity decay with n, and how does the rate depend on K and Δ? The best expected gap is an editorial choice of metric based on the fixed-budget theorem. It compares expected gaps at deterministic times.

## What the evidence establishes

- **Lu et al. · Aug 2024** · [Corollary 1, p. 10](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_35.pdf#page=10>) — The paper gives a bound for one exponential schedule with known length. Its coefficient depends on the trajectory’s smallest optimal-arm probability through an inverse moment.
- **Lu et al. · Aug 2024** · [Section 5, Figure 2, p. 11](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_35.pdf#page=11>) — Keeping the weights and doubling the schedule length performs well in the reported bandit experiments. The paper gives no rate for the repeated schedule.
- **Lattimore · 27 Mar 2026** · [Theorem 1, p. 1](<https://arxiv.org/pdf/2603.26547v1#page=1>) — A constant learning rate chosen using the horizon and reward gaps gives a polylogarithmic expected cumulative regret bound.
- **Jia & Ouyang · 31 Jul 2026** · [Theorem 3 and Remark 1, p. 20, p. 17](<https://arxiv.org/pdf/2607.29593v1#page=17>) — A sufficiently small gap-dependent constant step gives logarithmic expected regret for discrete-time updates. The theorem covers bounded rewards and a zero baseline.
- **Baudry · 16 Nov 2026** · [Lemma 3.1, as summarized in the introduction, p. 1](<https://dbaudry.github.io/files/research/sgb-regret.pdf#page=1>) — For a fixed instance and a sufficiently small constant step η, the exact expected logarithmic regret coefficient is (K−1)/(Kη). The estimate uses the note’s moment conditions.

Resetting the logits at each boundary or using a fixed step changes the training process.

## Source

Michael Lu, Matin Aghaei, Anant Raj, Sharan Vaswani · [Towards Principled, Practical Policy Gradient for Bandits and Tabular MDPs](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_35.pdf#page=11>) · Reinforcement Learning Journal 2024 · Sections 5–6, doubling the step schedule, p. 11.

[Original formulation · May 2024 preprint, p. 11](<https://arxiv.org/pdf/2405.13136v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-114) · [All questions](../../../README.md)
