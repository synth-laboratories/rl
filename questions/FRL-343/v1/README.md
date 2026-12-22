# Does exact Thompson sampling attain logarithmic regret with discrete partial feedback?

FRL-343 · Revision 1 · Conjecture · Posed 17 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-343.html)

Exploration › Posterior sampling · Finite partial monitoring · Instance-dependent cumulative regret

A learner sometimes receives only a symbol related to an unseen loss. A trial can be valuable even when its immediate loss is hard to predict.

## Formulation

There are N actions and M outcomes. Each unseen outcome Jₜ is drawn independently from a fixed unknown probability vector p* on M labels. Action i incurs loss Lᵢ,ⱼ and reveals only symbol Hᵢ,ⱼ, for known finite loss and feedback matrices. Write Sᵢ for the signal matrix with entry (y,j) equal to the indicator of Hᵢ,ⱼ=y. Assume every loss-row difference Lᵢ−Lⱼ belongs to the sum of the row spaces of Sᵢ and Sⱼ, and that the expected loss under p* has a unique minimizing action. Use the prior density proportional to exp(−‖p‖²/2) on the probability simplex with respect to its intrinsic volume measure. Take each action once; thereafter sample p̃ from the exact posterior given all past action-symbol pairs, with likelihood (Sᵢp)ᵧ for observing y on action i. Play a minimizer of Lᵢᵀp̃, using a fixed tie rule.

$$
\mathbb E_{p^*}\left[\sum_{t=1}^T\left(L_{I_t}^\top p^*-\min_i L_i^\top p^*\right)\right]=O(\log T)
$$

Does the bound hold for every fixed strongly locally observable game and every fixed outcome law p* in the simplex with a unique best action? The constant may depend on the game and true law. Expectation is over feedback and learner randomness at fixed p*, and T includes the initialization. The standard truncated Gaussian prior, one initialization observation per action and fixed tie rule specify a concrete version of the authors’ conjectured guarantee. Their conference poster clarifies the loss-minimizing choice.

## What the evidence establishes

- **Tsuchiya et al. · Dec 2020** · [Theorem 3, strong local observability, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2020/file/649d45bf179296e31731adfd4df25588-Paper.pdf#page=6>) — With Gaussian linear feedback, a real-valued unknown parameter and an unconstrained Gaussian posterior, the corresponding algorithm attains logarithmic expected regret under strong local observability and a unique best action.
- **Komiyama et al. · Dec 2015** · [Theorem 3, p. 8](<https://proceedings.neurips.cc/paper/2015/file/cd89fef7ffdd490db800357f47722b20-Paper.pdf#page=8>) — A different exploration algorithm, based on empirical divergences and a hinge function, attains the asymptotic information lower bound in finite stochastic partial monitoring under stated regularity conditions.
- **Tsuchiya et al. · 16 Feb 2025** · [Theorem 5 and Algorithm 1 on p. 7, p. 8](<https://arxiv.org/pdf/2402.08321v2#page=8>) — A later result by two of the same authors proves logarithmic stochastic regret for nondegenerate locally observable games using a hybrid-regularized follow-the-regularized-leader method with exploration by optimization.
- **Tsuchiya et al. · Dec 2020** · [Section 4, Using Thompson Sampling for PM, p. 1](<https://tsuchhiii.github.io/pdf/poster/NeurIPS2020.pdf#page=1>) — The authors’ poster specifies choosing the action minimizing the expected loss under the sampled outcome law, making the intended decision rule explicit.

The feedback alphabet, the hidden loss and the categorical likelihood for the exact posterior remain fixed. Changing to Gaussian feedback or modifying the exploration policy changes the question.

## Source

Taira Tsuchiya, Junya Honda, Masashi Sugiyama · [Analysis and Design of Thompson Sampling for Stochastic Partial Monitoring](<https://proceedings.neurips.cc/paper_files/paper/2020/file/649d45bf179296e31731adfd4df25588-Paper.pdf#page=9>) · NeurIPS 2020 · Section 6, Conclusion and Discussion, and Algorithm 1 with Proposition 1 on pp. 4–5, p. 9.

[Original question · June 2020 preprint, p. 8](<https://arxiv.org/pdf/2006.09668v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-343) · [All questions](../../../README.md)
