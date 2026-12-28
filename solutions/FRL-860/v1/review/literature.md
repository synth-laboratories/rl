# How the result relates to earlier work

[Mondal and Aggarwal, TMLR 2023, §4.2](https://arxiv.org/pdf/2305.02527v2#page=9) ask how regret changes when the spillover input is inaccurate. They discuss an overestimate and explain the obstacle with an underestimate. [Equations (3)–(7) and Algorithm 1](https://arxiv.org/pdf/2305.02527v2#page=4) specify the regret, timing, confidence sets and planning requirement. We use the confidence convention of their Equation (9).

Two distinctions in the source affect the answer. First, a bound on the **average** gain of a policy in a plausible model leaves freedom over transient states. The [extended value iteration procedure in Appendix A](https://arxiv.org/pdf/2305.02527v2#page=12) controls a Bellman residual at every state. Second, the sums in Equation (4) hold the creation time fixed. Payments crossing an epoch boundary can come from many creation times. Section 7 of the [manuscript](../manuscript.md) gives a proposed counterexample to the uniform finite-horizon guarantee under the printed conditions. It uses deterministic time-dependent splits with time-independent totals, outside the special case where each entire vector has a stationary law.

## What is inherited

[Jaksch, Ortner and Auer, JMLR 2010, §§2–4](https://jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf) give UCRL2, the doubling rule, extended value iteration, and the central optimism and diameter arguments. We rely on that analysis and on Mondal and Aggarwal’s attribution by origin state.

[Kalvit and Zeevi, Theorem 1(III)](https://papers.nips.cc/paper_files/paper/2021/file/49ef08ad6e7f26d7f200e1b2b9e6e4ac-Paper.pdf#page=6) and [Theorem 3](https://papers.nips.cc/paper_files/paper/2021/file/49ef08ad6e7f26d7f200e1b2b9e6e4ac-Paper.pdf#page=9) give the moderate-gap mechanism and the worst-case order \(\sqrt{T\log T}\) for canonical UCB with immediate feedback. Section 9.2 of the [manuscript](../manuscript.md) proves the lower bound for the doubling epochs of DUCRL2 under statewise optimistic planning and the prescribed spillover constraint.

[Pike-Burke et al., ICML 2018, Corollary 3](https://proceedings.mlr.press/v80/pike-burke18a/pike-burke18a.pdf#page=6) analyze aggregate arrivals in stochastic bandits. [Wang, Wang and Huang, AAAI 2021, Theorem 1](https://cdn.aaai.org/ojs/17224/17224-13-20718-1-2-20210518.pdf#page=3) give an adaptive repetition strategy for composite feedback with an unknown interval. DUCRL2 keeps its supplied bound throughout the run and must control which states it visits.

[Kang and Kumar, NeurIPS 2024, Definition 3.1 and Theorems 4.1 and 4.11](https://proceedings.neurips.cc/paper_files/paper/2024/file/b5e5a6c0ab7078e5c21e7c9e46360480-Paper-Conference.pdf#page=5) study errors in supplied delay models under a different information contract. [Han, 2026 preprint, §2](https://arxiv.org/pdf/2611.11494v1#page=2) studies delayed reporting identifying the arm. Neither comparison gives a bound for the unchanged partially anonymous update with a fixed underestimate.

## Proposed contribution

The proof uses the symmetry of return excursions to control how many steps pass before optimistic scores become reliable. Normalizing the utility by the optimistic gain yields the sharp order for the stated value iteration. A separate construction answers the weaker planning question. The literature search found no matching resolution under these conventions. Human review is pending. No priority claim is made.
