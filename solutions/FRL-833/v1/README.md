# Does Online Sabotaged Shortest Path admit a polynomial-time collapsed algorithm with low specialist regret?

FRL-833 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On simple planar treewidth-2 series-parallel DAGs, any learner (even computationally unbounded) suffers unconditional minimax specialist regret >= 0.0660 K sqrt(T ln D), proving adversarial sabotage destroys the sqrt(K) range-factor improvement of unsabotaged Component Hedge (resolving Part B, open for 11 years); computationally, Part A's DNF-hardness reduction for sleeping shortest paths was previously established by Kale, Lee, and Pal (NIPS 2016, arXiv:1509.03600), and we formally certify DNF, noisy Theta(log n)-parity, and noisy decision-tree reductions on treewidth-2 DAGs alongside exact rank-1 and decoupled barriers and the Neu-Valko positive dichotomy.

Lean checks all 18 declarations covering Specialist Hedge, the unconditional Part B deterministic, randomized, and simple-subdivision Omega(K sqrt(T ln D)) lower bound with C_0 > 0.0660, the Part A treewidth-2 gadget bijection and noisy-parity, decision-tree, and DNF reduction cores (crediting Kale-Lee-Pal 2016 for Part A's DNF barrier), the 1-round rank-1 barrier, decoupled linear regret, and the Neu-Valko dichotomy; online-to-batch complexity wrappers and Goldreich-Levin are proved in the manuscript.

## Question

[**Does Online Sabotaged Shortest Path admit a polynomial-time collapsed algorithm with low specialist regret?**](../../../questions/FRL-833/v1/) · Revision 1

Wouter M. Koolen, Manfred K. Warmuth, Dmitry Adamskiy. [Open Problem: Online Sabotaged Shortest Path](https://proceedings.mlr.press/v40/Koolen15b.pdf). .

## Evidence

The main declaration is `H21_02.theorem1_partB_randomized`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
