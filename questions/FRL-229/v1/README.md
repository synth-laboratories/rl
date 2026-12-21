# Can local policy updates match the optimal regret from statewise duels?

FRL-229 · Revision 1 · Open question · Posed 23 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-229.html)

Learning theory › Preference feedback · Known tabular dynamics · Expected Borda regret

The pair of actions shown at each state affects where the learner goes next. When feedback only says which action won the comparison, can separate updates at each state match joint optimization?

## Formulation

Take an H-step MDP with S states in disjoint layers, a fixed start, a known fixed transition law and K items per state. Before each of T episodes the learner chooses a Markov policy over ordered pairs, including self-pairs. The chosen pair determines the next-state law. At each visit, feedback gives a Bernoulli comparison whose mean is fixed by state, pair and episode. Reversing the pair complements the mean. The adversary fixes all comparison matrices in advance. An item’s Borda score is its win probability against a uniformly random item. The hidden loss is one minus the mean Borda score of the chosen pair. Regret compares expected cumulative losses with those of the best fixed Markov policy in hindsight.

$$
\mathbb E[\mathrm{Reg}_T]\le\widetilde O\!\left(\min\{HT,(H^3SK)^{1/3}T^{2/3}\}\right)
$$

Can policy optimization attain the displayed bound uniformly over the problem sizes? Use closed-form distribution updates separately at each state, as in the paper’s policy algorithm, with estimates of downstream losses allowed. The question asks whether this approach can remove the extra factor H to the one-third times K to the two-thirds from the leading term.

## What the evidence establishes

- **Tsuchiya et al. · 23 Oct 2026** · [Theorem 1, with Table 1 on p. 2, p. 7](<https://arxiv.org/pdf/2507.11706v2#page=7>) — Joint optimization over state-action visit probabilities attains the displayed bound under known transitions. It solves a convex program in every episode.
- **Tsuchiya et al. · 23 Oct 2026** · [Theorem 2, with Table 1 on p. 2, p. 9](<https://arxiv.org/pdf/2507.11706v2#page=9>) — Separate policy updates by state attain order T to the two-thirds, with a larger leading factor in horizon and item count.
- **Tsuchiya et al. · 23 Oct 2026** · [Theorem 3, p. 10](<https://arxiv.org/pdf/2507.11706v2#page=10>) — For H≥3, K≥5 and S≥2H, the lower bound matches the whole displayed minimum up to logs for all T≥1.
- **Tsuchiya et al. · 23 Oct 2026** · [Appendix F, Proposition 20, p. 51](<https://arxiv.org/pdf/2507.11706v2#page=51>) — For transitions independent of the chosen pair, separate dueling-bandit updates achieve the minimax leading term with a smaller horizon factor.

A global optimization over visit probabilities is the benchmark. The target updates the statewise action distributions directly.

## Source

Taira Tsuchiya, Shinji Ito, Haipeng Luo · [From Dueling Bandits to Episodic MDPs: Learning with Adversarial Preference Feedback](<https://arxiv.org/pdf/2507.11706v2#page=11>) · arXiv 2507.11706v2 · Section 7, first limitation, p. 11.

[Precursor · July 2025 preprint, p. 11](<https://arxiv.org/pdf/2507.11706v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-229) · [All questions](../../../README.md)
