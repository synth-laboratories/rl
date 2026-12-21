# Can the regret bound grow sublinearly in the number of possible dependency sets?

FRL-221 · Revision 1 · Open question · Posed 13 Sept 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-221.html)

Learning theory › Factored RL · Online average reward · Regret and structure

When each part of a world depends on only a few variables, a learner can exploit that structure if it knows which variables matter. How much more regret does it incur when the dependency sets are hidden?

## Formulation

Consider a continuing communicating MDP of diameter D with d state coordinates and n state–action coordinates. Given the current state and action, the next-state coordinates are independent. Each next-state law and each reward component in [0,1] depends on an unknown subset of at most m coordinates. The learner knows the coordinate domains and m, sees each reward component and the full next state, and may call a factored-MDP planning oracle. Let N be the number of m-element subsets, W the largest coordinate domain size and L the largest product of domain sizes over such a subset. Regret is T times the optimal average reward minus the sum of the per-step averages of realized reward components.

$$
\mathrm{Reg}_T\le g(N)\,dDL\sqrt{WT}+\text{lower-order terms},\qquad g(N)=o(N)\ \text{up to logarithms}
$$

The authors ask whether the multiplier N in Theorem 1 is necessary. The display spells out a uniform upper-bound interpretation that holds with probability at least 1−δ and preserves the other leading factors. An improvement in the N factor should survive the logarithmic terms hidden in the benchmark. Lower-order terms refer to the dependence on T.

## What the evidence establishes

- **Rosenberg & Mansour · Dec 2021** · [Theorem 1, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=7>) — The algorithm learns unknown reward and transition scopes while attaining a square-root-in-T bound whose worst-case coefficient includes the number of candidate scopes.
- **Rosenberg & Mansour · Dec 2021** · [Theorem 3, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=9>) — An expected-regret construction for supplied scopes forces exponential dependence on scope size. Its action space is unfactored and it leaves open the separate cost of searching unknown scopes.
- **Xu & Tewari · Dec 2020** · [Theorem 2, p. 6](<https://proceedings.neurips.cc/paper/2020/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf#page=6>) — The comparable oracle-efficient frequentist bound has no scope-search multiplier when the reward and transition scopes are supplied.
- **Talebi et al. · Apr 2021** · [Theorem 1, p. 7](<https://proceedings.mlr.press/v130/talebi21a/talebi21a.pdf#page=7>) — With scopes supplied, factor-specific connectivity and transition support can improve the leading regret term further.

Revealing the dependency sets or observing only the aggregate reward changes the information available to the learner.

## Source

Aviv Rosenberg, Yishay Mansour · [Oracle-Efficient Regret Minimization in Factored MDPs with Unknown Structure](<https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=7>) · NeurIPS 2021 · Section 4.4, remark after Theorem 1, p. 7.

[Original formulation · September 2020 preprint, p. 7](<https://arxiv.org/pdf/2009.05986v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-221) · [All questions](../../../README.md)
