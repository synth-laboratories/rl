# Can average-reward learning avoid an extra state factor in early regret?

FRL-290 · Revision 1 · Conjecture · Posed 25 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-290.html)

Learning theory › Continuing exploration cost · Tabular average-reward MDP · Cumulative regret

An agent in a continuing environment must explore from wherever its past decisions have taken it. The authors conjecture that the smallest initial exploration cost for optimal regret grows linearly in the number of state-action pairs.

## Formulation

Consider a finite weakly communicating MDP with S≥2 states and A≥2 actions, known deterministic rewards in [0,1] and unknown fixed transitions. The communicating component has possibly empty transient complement under every stationary policy. The optimal average reward ρ* is constant across states. The learner is given the span B=max h*−min h*≥1 of the bias h* of a Blackwell-optimal policy, together with T and a failure probability δ. From any initial distribution it selects actions and observes successors for T consecutive steps without resets. Regret R_T equals Tρ* minus the cumulative realized reward.

$$
R_T\le\widetilde O\!\left(\sqrt{BSAT}+BSA\right)
$$

Does a single algorithm, with the supplied span as input, achieve this regret bound with probability at least 1−δ for all stated MDPs, initial distributions, T≥1 and δ in (0,1)? The notation permits universal constants and logarithms in S, A, T and 1/δ. The stated B≥1 regime is the usual nontrivial span regime.

## What the evidence establishes

- **Zamir et al. · Jun 2026** · [Corollary 6, p. 9](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/zamir26a/zamir26a.pdf#page=9>) — With the true span supplied, the authors attain the leading square-root term and additive cost BS²A up to logs, with probability at least 1−2δ. For deterministic transitions their sharper variance-dependent form already gives order BSA regret up to logs.
- **Zamir et al. · Jun 2026** · [Theorem 9, p. 11](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/zamir26a/zamir26a.pdf#page=11>) — For S,A≥2 and D≥4 times the ceiling of log base A of S, there exist communicating hard instances of diameter at most D and span comparable to D. For run lengths T≤DSA/32, every horizon-aware learner has worst-case expected regret at least T/4, even when the span is known.
- **Zamir et al. · Jun 2026** · [Theorem 8 and discussion on p. 11, p. 10](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/zamir26a/zamir26a.pdf#page=10>) — For an unknown span, each exponent α in [1,2) admits communicating hard instances with different spans. Under the stated large-T condition these prevent a uniform expected-regret guarantee with the optimal leading term and an additive B^α SA term, up to the specified logarithmic factors.
- **Boone & Zhang · Dec 2024** · [Theorem 5, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/2f0bb736ccc8551ef5bcc9165c2a4d9e-Paper-Conference.pdf#page=8>) — PMEVI-DT obtains the leading square-root regret rate for span bounded by c and T≥c⁵ under its confidence-region assumptions, with an added term of order c S^(5/2) A^(3/2) T^(9/20) up to logs.

Removing the supplied bias span or adding the ability to reset to arbitrary states changes the early exploration problem.

## Source

Guy Zamir, Matthew Zurek, Yudong Chen · [Optimal Variance-Dependent Regret Bounds for Infinite-Horizon MDPs](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/zamir26a/zamir26a.pdf#page=11>) · COLT 2026 · PMLR 336 · Section 3.5, paragraph after Theorem 9, with Corollary 6 on p. 9 and burn-in definition on p. 5, p. 11.

[Original formulation · March 2026 preprint, p. 10](<https://arxiv.org/pdf/2603.23926v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-290) · [All questions](../../../README.md)
