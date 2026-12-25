# Are Xiao's strong gradient-mapping domination and the proximal Polyak–Łojasiewicz condition mutually equivalent, and what quantitative gradient dominance holds in finite-horizon MDPs?

FRL-821 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. For every L-smooth f and proper closed convex Psi on any real inner product space, proximal-PL, Xiao's strong gradient-mapping domination, and global KL_{1/2} are globally equivalent with exact unimprovable constants mu_GM = mu_PL / 4 and mu_PL = L mu_GM / (L + 3 mu_GM) and a sharp exponent trichotomy over theta in (0, 1]; in finite-horizon MDPs for all gamma in (0, 1], closed policy classes satisfy O(H)-mismatch gradient dominance while non-closed classes satisfy global degree-1 and factor-e local PL bounds under kernel-gradient sensitivity with matching Omega((gamma Lambda)^(H-1)) lower bounds.

Lean checks all 14 declarations of Part I (Xiao's conjecture across arbitrary real inner product spaces, direct proximal subgradients and interlacing, exact 1D C^{1,1} tightness witnesses, three-way equivalence with optimized beta*, unconstrained refinements, and the theta in (0, 1] trichotomy); Part II (Bhandari-Russo finite-horizon PG dominance Theorems 2.1-2.3 and Example 8) is proved analytically in the manuscript.

## Question

[**Are Xiao's strong gradient-mapping domination and the proximal Polyak–Łojasiewicz condition mutually equivalent, and what quantitative gradient dominance holds in finite-horizon MDPs?**](../../../questions/FRL-821/v1/) · Revision 1

Lin Xiao. [On the Convergence Rates of Policy Gradient Methods](https://arxiv.org/pdf/2201.07443v2). .

## Evidence

The main declaration is `H20_01.theorem_1_2_three_way_equivalence`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
