# Does first-visit Monte Carlo control converge at high discounts?

FRL-123 · Revision 1 · Conjecture · Posed 22 Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-123.html)

Learning theory › Monte Carlo control · First-visit return averaging · Almost-sure policy value

A learner improves its policy by averaging the full returns it has observed. A convergence theorem covers discounts below one half. Does the same method still reach optimal expected return as distant rewards gain weight?

## Formulation

Take a finite MDP with finite actions per state, transition-dependent rewards of finite second moment, and discount γ in [1/2,1). Start each rollout with a fresh draw from a fixed full-support state law and start the value table at zero. Hold policy πₖ fixed throughout rollout k+1. At state s it chooses uniformly among all actions with probability εₖ(s)=(1+Nₖ(s))^(−θ) for fixed θ in (0,1], and uniformly among current maximizing actions otherwise. Nₖ(s) sums, over actions a, the number of past rollouts that visited (s,a). After each rollout, average the full discounted returns from the first visit to each pair in all rollouts that visited it. The model supplies complete discounted returns even on infinite rollouts.

$$
\Pr\!\left[\lim_{k\to\infty}\|V^{\pi_k}-V^*\|_\infty=0\right]=1
$$

For every such process, reset law, discount and exploration exponent, does the value function of the successive rollout policies converge almost surely to the optimal value function at every state? The policy may keep switching among equally good choices.

## What the evidence establishes

- **Delattre & Fournier · 22 Sept 2025** · [Theorem 5, with Algorithm 2 on pp. 6–7, p. 7](<https://arxiv.org/pdf/2501.08800v2#page=7>) — The same algorithm attains almost-sure convergence of the policy values for discounts below one half under the same starting law and exploration schedule.
- **Wang et al. · 5 Aug 2022** · [Theorem 2, p. 7](<https://arxiv.org/pdf/2002.03585v2#page=7>) — With exploring state–action starts and greedy continuation, first-visit sample averaging converges almost surely for episodic MDPs whose optimal-action transition graph is acyclic before termination.
- **Oliviers & Vinnicombe · 13 Jun 2026** · [Section 4 and Figure 5, p. 9](<https://arxiv.org/pdf/2606.15247v1#page=9>) — With estimate-dependent state–action starts and greedy continuation, first-visit sample averaging can have a suboptimal attractor in its mean dynamics. Sampled runs give evidence of long-lived trapping.
- **Chen · 14 Jun 2026** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2606.15978v1#page=6>) — A state-value method with nonuniform state starts, initial-state-only updates and a shared step size can fail to converge with positive probability.

The conjecture uses a fixed state-reset distribution and count-based exploration throughout the rollout. Classical exploring starts choose the initial action separately and then follow a greedy policy.

## Source

Sylvain Delattre, Nicolas Fournier · [Markov decision processes: on the convergence of the Monte-Carlo first visit algorithm](<https://arxiv.org/pdf/2501.08800v2#page=7>) · arXiv 2501.08800v2 · Section 2.4, immediately after Theorem 5, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-123) · [All questions](../../../README.md)
