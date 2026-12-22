# Can clipped Gaussian Thompson sampling attain both optimal regret rates?

FRL-321 · Revision 2 · Open question · Posed 22 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-321.html)

Exploration › Thompson sampling · Gaussian multi-armed bandit · Minimax and asymptotic regret

Clipping Gaussian exploration scores can keep worst-case regret low. A fixed amount of extra sampling variance then sacrifices the exact long-run regret constant.

## Formulation

Consider K independent unit-variance Gaussian arms, with K at least two, independent draws upon repeated pulls and unknown real means μᵢ having a unique maximum μ*. Let Δᵢ=μ*−μᵢ. Use the original MOTS algorithm with known horizon T of at least K. Sample each arm once. Subsequently, for arm i with current empirical mean mᵢ and count nᵢ, draw Xᵢ independently from N(mᵢ,1/(ρnᵢ)). Play an arm maximizing the smaller of Xᵢ and mᵢ+√[(α/nᵢ)log₊(T/(Knᵢ))], where log₊(x)=max(0,log x). Break ties using a fixed rule. Set a universal α of at least four and choose ρ=ρ(K,T) in (1/2,1] before the run using only K and T. Let Rμ(T) be cumulative expected regret, including initialization.

$$
R_\mu(T)=O\!\left(\sqrt{KT}+\sum_i\Delta_i\right),\qquad\lim_{T\to\infty}\frac{R_\mu(T)}{\log T}=\sum_{i:\Delta_i>0}\frac{2}{\Delta_i}
$$

Does there exist a universal α and a single such schedule ρ(K,T) with a uniform constant in the first inequality across K, T and mean vectors, and with the second limit holding at every fixed K and mean vector? The initial gap sum accounts for sampling each arm once. The restriction on α, budget-dependent tuning, inclusion of the boundary ρ=1 discussed in Lemma 5 and fixed tie rule specify an editorial version of the authors’ question about their clipped Gaussian scores.

## What the evidence establishes

- **Jin et al. · Jul 2021** · [Theorems 1–2, p. 4](<https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=4>) — With fixed ρ in (1/2,1), Theorem 1 gives the minimax rate up to initialization. Theorem 2 states a long-run regret coefficient equal to the optimal Gaussian coefficient divided by ρ. Its proof gives the upper bound. A matching lower bound needs a separate argument.
- **Jin et al. · Jul 2021** · [Theorem 3, p. 4](<https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=4>) — For sufficiently large budgets, a schedule ρ approaching one recovers the exact Gaussian asymptotic coefficient, with an additional iterated-logarithmic factor in the finite-time guarantee.
- **Jin et al. · Jul 2021** · [Theorem 4, p. 5](<https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=5>) — MOTS-J simultaneously meets both targets in Gaussian bandits by using a different, clipped two-sided Rayleigh score.
- **Jin et al. · Jul 2023** · [Theorem 2.1 and Remark 2.3, p. 4](<https://proceedings.mlr.press/v202/jin23b/jin23b.pdf#page=4>) — Choosing the empirical mean instead of a posterior draw independently for each arm with probability 1−1/K attains both minimax and asymptotic optimality in Gaussian bandits.

The algorithm must keep clipped Gaussian scores at every adaptive pull. Adding an exploitation mixture or replacing the sampling distribution gives a different procedure.

## Source

Tianyuan Jin, Pan Xu, Jieming Shi, Xiaokui Xiao, Quanquan Gu · [MOTS: Minimax Optimal Thompson Sampling](<https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=9>) · ICML 2021, PMLR 139 · Section 7, Conclusion and Future Work, last paragraph, p. 9.

[Earlier explicit question · June 2020 preprint, p. 11](<https://arxiv.org/pdf/2003.01803v2#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-321) · [All questions](../../../README.md)
