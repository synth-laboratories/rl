# Does learning the dynamics cost extra when actions compete in pairs?

FRL-169 · Revision 1 · Open question · Posed 23 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-169.html)

Learning theory › Statewise preference feedback · Adversarial tabular MDP · Expected Borda regret

At each step, a learner offers two options, sees which one wins, and moves to a state that depends on the pair. Can it match the regret rate available when that transition law is given in advance?

## Formulation

Consider a layered episodic MDP with H steps, S states and a fixed start. At a visited state the learner can select any ordered pair from K arms, including two copies of the same arm. The fixed unknown transition kernel may depend on that pair. Before play an oblivious adversary sets preference probabilities pₜ(s,i,j) for all T episodes, with pₜ(s,i,j)+pₜ(s,j,i)=1. The learner observes visited states and a Bernoulli comparison for each chosen pair. Its hidden loss is one minus the pair's mean Borda score, where the score of arm i is K⁻¹∑ⱼ pₜ(s,i,j). Regret compares the learner's episode policies to the best fixed Markov policy in hindsight under the same kernel.

$$
\mathbb E[\mathrm{Reg}_T]\le\widetilde O\!\left(\min\{HT,(H^3SK)^{1/3}T^{2/3}\}\right).
$$

Can one learner attain the known-transition rate uniformly in H, S, K and T when the kernel has to be learned? This is the global-optimization case of the authors’ question about removing the additional transition terms.

## What the evidence establishes

- **Tsuchiya et al. · 23 Oct 2026** · [Theorem 8, p. 22](<https://arxiv.org/pdf/2507.11706v2#page=22>) — For fixed unknown transitions, global optimization adds HSK√T and HS⁴K² up to logarithms to the known-transition rate, with the full bound capped at HT.
- **Tsuchiya et al. · 23 Oct 2026** · [Theorem 1 and Theorem 3 on p. 10, p. 7](<https://arxiv.org/pdf/2507.11706v2#page=7>) — With known transitions, the global bound reaches the stated rate, and a matching lower bound up to logarithms holds when H≥3, K≥5 and S≥2H.
- **Li & Tsuchiya · 26 Nov 2026** · [Theorem 5.1 and feedback model on p. 4, p. 9](<https://arxiv.org/pdf/2611.36511v1#page=9>) — For unknown transitions with ordinary bandit feedback, a later method gives a high-probability bound with leading term H√(SAT) up to logarithms. Its learner observes each visited scalar loss.

The transition kernel may react to the ordered pair selected at a state, and the learner sees only the resulting state and comparison.

## Source

Taira Tsuchiya, Shinji Ito, Haipeng Luo · [From Dueling Bandits to Episodic MDPs: Learning with Adversarial Preference Feedback](<https://arxiv.org/pdf/2507.11706v2#page=11>) · arXiv 2507.11706v2 · Section 7, first open direction, with Theorem 8 on p. 22, p. 11.

[Earlier upper–lower gap question · July 2025 preprint, p. 11](<https://arxiv.org/pdf/2507.11706v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-169) · [All questions](../../../README.md)
