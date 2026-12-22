# How closely can a planner match the best choice of general options?

FRL-279 · Revision 1 · Open question · Posed 16 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-279.html)

Planning › Planning with options · Known tabular dynamics · Value iteration sweeps

An option can make one planning update account for a whole sequence of actions. How well can an efficient algorithm choose a limited number of options when each one may have many starting and stopping states?

## Formulation

Take a finite tabular MDP with n states, rational data, nonnegative rewards and a rational discount γ∈[0,1]. Assume primitive value iteration from zero converges to the finite optimal value V*, including when γ=1. The input gives a finite library O′ of q options with valid models for this MDP, explicit initiation sets, expected discounted rewards and discounted stopping kernels, all encoded with rational data. Each option executes at least one primitive action and may have several start and stop states. Add the selected options to the primitive actions. Let Lε(O) be the first sweep, possibly zero, of synchronous value iteration from zero after which the uniform error from V* stays strictly below ε. Given positive rational tolerance ε and integer budget k≥0, select at most k library options to minimize Lε(O).

$$
L_{\varepsilon}(\widehat{\mathcal O})\le\rho\min_{\mathcal O\subseteq\mathcal O^\prime,\ |\mathcal O|\le k}L_{\varepsilon}(\mathcal O)
$$

What worst-case approximation factor ρ can a deterministic algorithm guarantee in polynomial time in the full encoded input length? The factor may depend on the number of states, library size, option budget and encoded input length. A zero-sweep optimum requires zero sweeps from the selected options. The survey asks for guarantees beyond point options. This formulation uses Jinnai et al.’s library, original budget and strict tolerance, with explicit rational inputs and zero initialization.

## What the evidence establishes

- **Jinnai et al. · Jun 2019** · [Section 3.1, Theorem 2, p. 4](<https://proceedings.mlr.press/v97/jinnai19a/jinnai19a.pdf#page=4>) — Exact selection under a fixed budget from a supplied library of general options is NP-hard. Theorem 4 addresses approximation for minimizing the option count at a fixed sweep limit.
- **Jinnai et al. · Jun 2019** · [Theorem 6, part 2, p. 7](<https://proceedings.mlr.press/v97/jinnai19a/jinnai19a.pdf#page=7>) — For deterministic goal MDPs, the authors report an O(log* k) sweep factor for A-MIMO when it can construct point options with one start and one stop state.
- **Ivanov et al. · 11 Apr 2025** · [Sections 3.2–3.4, p. 4](<https://cs.brown.edu/people/gdk/pubs/ave_dist_opts.pdf#page=4>) — Average Options bounds the average pairwise planning distance with bidirectional point options. In the reversible deterministic setting it achieves a 4α factor with at most twice the option budget, where α is the k-medians-with-penalties approximation ratio.

The objective counts full sweeps for one MDP. Per-sweep cost, primitive execution time, average planning across goal tasks and learning the option models are separate objectives.

## Source

Martin Klissarov, Akhil Bagaria, Ziyan Luo, George Konidaris, Doina Precup, Marlos C. Machado · [Discovering Temporal Structure: An Overview of Hierarchical Reinforcement Learning](<https://arxiv.org/pdf/2506.14045v2#page=64>) · arXiv 2506.14045v2 · Section 4.9.1, Opportunities for Research, with the fixed-budget objective in Eq. (73) on p. 62., p. 64.

[Original question · June 2025 arXiv v1, p. 37](<https://arxiv.org/pdf/2506.14045v1#page=37>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-279) · [All questions](../../../README.md)
