# Do online gated eligibility traces converge?

FRL-173 · Revision 1 · Open question · Posed 31 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-173.html)

Optimization › Off-policy eligibility traces · Tabular online control · Almost-sure convergence

Gated Q-learning attenuates earlier updates when the behavior policy explores. Its expected update with a fixed gate has a contraction guarantee. The online learner recalculates that gate as its estimates change.

## Formulation

Use a continuing finite discounted MDP with bounded rewards, γ in (0,1), trace parameter λ in (0,1] and attenuation χ in (0,1). In Daley’s Algorithm 1, start with any finite table Q₀ and zero traces. At each step compute the one-step greedy target from the current table. Update the executed pair using its own residual. Apply the residual at the current greedy action to past pairs using traces decayed by γλ when the executed action is the selected greedy action and by γλχ otherwise. Then increment the executed pair’s trace. Take a fixed full-support behavior policy inducing an irreducible state chain, a deterministic rule for ties, and diminishing scalar stepsizes.

$$
\Pr\!\left(\exists Q_\infty:\lim_{t\to\infty}\|Q_t-Q_\infty\|_\infty=0\right)=1
$$

Under what stepsize conditions does the online recursion converge almost surely, and which mixture-policy value would the limit represent? The fixed exploratory policy and tie rule specify a continuing case of the author’s broader question. Identifying how the limit relates to the frozen-gate analysis is part of the question.

## What the evidence establishes

- **Daley · 11 Oct 2026** · [Theorem 1, with Theorem 2 on p. 12, p. 11](<https://arxiv.org/pdf/2607.28916v2#page=11>) — With fixed behavior and frozen trace decays, the expected forward-view operator contracts in sup norm. Its fixed point evaluates a state-dependent mixture of behavior and a policy greedy at that fixed point.
- **Kozuno et al. · Jul 2021** · [Theorem 2, p. 4](<https://proceedings.mlr.press/v139/kozuno21a/kozuno21a.pdf#page=4>) — At the unattenuated Peng endpoint, repeated application of the expected operator with fixed behavior converges geometrically to the best value over policies with the prescribed behavior mixture.
- **Munos et al. · Dec 2016** · [Section 4.2, corollary of Theorem 3, p. 7](<https://papers.nips.cc/paper_files/paper/2016/file/c3992e9a68c5ae12bd18488bc579b30d-Paper.pdf#page=7>) — At the full-cutoff Watkins endpoint, a sampled trajectory update converges almost surely to the optimal value under the stated visitation, stepsize and asymptotic commutation hypotheses.
- **Shi et al. · 17 May 2019** · [Theorem 4.2 and Algorithm 2, with Algorithm 1 on p. 4, p. 5](<https://arxiv.org/pdf/1905.07237v1#page=5>) — TBQ uses the same two trace-decay factors for a deterministic greedy target. Its convergence theorem concerns an episodic variant that uses the executed-action residual for all trace updates. Daley uses the greedy-action residual for earlier pairs.

The gate responds to each new value table in the online update. The fixed-gate theorem treats the gate as given throughout.

## Source

Brett Daley · [Gated Q-learning: Add Off-Policy Bias to Taste](<https://arxiv.org/pdf/2607.28916v2#page=10>) · arXiv 2607.28916v2 · Section 6, footnote 3 and Algorithm 1 on p. 7, p. 10.

[Original stochastic convergence question · July 2026 preprint, p. 10](<https://arxiv.org/pdf/2607.28916v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-173) · [All questions](../../../README.md)
