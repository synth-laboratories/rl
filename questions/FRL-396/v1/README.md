# Can Peng’s Q-learning keep its guarantee when the behavior policy updates slowly?

FRL-396 · Revision 1 · Conjecture · Posed 27 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-396.html)

Optimization › Multistep policy improvement · Discounted tabular control · Geometric policy error

A multi-step update can use rewards from exploratory actions while learning about a mixture of policies. Can it preserve its geometric convergence and error guarantee when the policy generating the data changes more slowly?

## Formulation

Take a finite discounted MDP with bounded expected reward vector r and γ in (0,1). For a policy ν define PνQ(s,a)=Σₛ′,ₐ′P(s′|s,a)ν(a′|s′)Q(s′,a′). Fix a trace parameter λ in (0,1) and a mixing rate α in (0,1−λ). Initialize any finite Q₀ and behavior policy μ₋₁. At iteration k choose any greedy policy πₖ for Qₖ, set μₖ=απₖ+(1−α)μₖ₋₁, and update Qₖ₊₁=(I−γλPμₖ)⁻¹[r+γ(1−λ)PπₖQₖ]+εₖ, with arbitrary additive errors εₖ. Each iteration applies the exact expected operator plus that error. Let ζ=1−α+αγ, Vπ be the discounted return of π at each state, and V★ the optimal value function.

$$
\|V^*-V^{\pi_K}\|_\infty\le C\zeta^K+\frac{2}{1-\gamma}\sum_{k=0}^{K-1}\zeta^{K-1-k}\|\varepsilon_k\|_\infty
$$

For every MDP, initialization and pair of parameters in the stated range, does a finite C depending on the MDP, parameters and initial values alone make this inequality hold at every K for all additive errors and greedy tie choices? The authors conjecture that the premise α≥1−λ of Theorem 4 can be removed. The displayed inequality retains its geometric rate and error dependence.

## What the evidence establishes

- **Kozuno et al. · Jul 2021** · [Theorem 4 and Equation (4), p. 5](<https://proceedings.mlr.press/v139/kozuno21a/kozuno21a.pdf#page=5>) — For α≥1−λ, the same iteration obeys the geometric policy-value bound with decay factor ζ and the stated weighted accumulation of update errors.
- **Kozuno et al. · Jul 2021** · [Theorem 2, pp. 4–5, p. 4](<https://proceedings.mlr.press/v139/kozuno21a/kozuno21a.pdf#page=4>) — With a fixed behavior policy the exact operator contracts at rate γ(1−λ)/(1−γλ), toward the optimal action values attainable by policies of the form λμ+(1−λ)π.
- **Daley · 11 Oct 2026** · [Theorem 2, following Theorem 1 on p. 11, p. 12](<https://arxiv.org/pdf/2607.28916v2#page=12>) — State- and action-dependent trace attenuation gives a contraction with a precisely identified mixture-policy fixed point under a fixed behavior and frozen trace choice.
- **Kim & Oh · 14 May 2026** · [Section 4.2, Theorems 2–3, p. 6](<https://arxiv.org/pdf/2605.14779v1#page=6>) — For offline learning from a fixed empirical behavior policy, the conservative update bounds the suboptimality of a learned mixture policy and guarantees improvement over the empirical behavior under the stated conditions.

Fixing the behavior policy, changing the trace rule or replacing the expected update by a particular sampled recursion changes the mathematical problem.

## Source

Tadashi Kozuno, Yunhao Tang, Mark Rowland, Rémi Munos, Steven Kapturowski, Will Dabney, Michal Valko, David Abel · [Revisiting Peng’s Q(λ) for Modern Reinforcement Learning](<https://proceedings.mlr.press/v139/kozuno21a/kozuno21a.pdf#page=9>) · ICML 2021 · Section 8, conjecture concerning Theorem 4 on p. 5, p. 9.

[Original conjecture · February 2021 preprint, p. 8](<https://arxiv.org/pdf/2103.00107v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-396) · [All questions](../../../README.md)
