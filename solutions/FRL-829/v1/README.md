# Under Asadi et al.'s changing-objective optimization paradigm for TD, does semi-gradient TD enjoy free monotonic residual descent, and how does it extend to stochastic K-step and non-convex neural TD?

FRL-829 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Under force dominance eta = F_theta / F_w < 1, deterministic semi-gradient TD unconditionally contracts both the Euclidean gradient residual and parameter distance monotonically at exact sharp rate tau_K(alpha) < sigma_K < 1 for all K >= 1 and K = infinity (Open Question I), multi-dimensional (Phi, D) stability splits into convex spectrahedral LMIs versus non-convex D_spec and a d = 1 numerical-radius versus d >= 2 operator-norm dichotomy (Open Question II), and non-convex mu-PL preserves contraction for K = infinity and K > K_0 while failing at K = 1 (Open Question IV); stochastic and Markovian minibatches (Open Question III) remain open.

Lean checks all of Open Question I in full nonlinear Hilbert-space generality (first-principles Descent Lemma, Baillon-Haddad, Nesterov co-coercivity, Theorems 1(a)-(c), Proposition 1 similarity cancellation, and exact rational boundary witnesses for Theorems 2, 3(b), and 3(c)) plus three core Open Question II results (general n-state gamma^2-excessive emphatic polytope, d = 1 versus d >= 2 separation, and 3-state Schur-Cohn non-convexity of D_spec); the remaining Open Question II spectrahedral and rigidity theorems and Open Question IV (mu-PL) are proved analytically in the manuscript.

## Question

[**Under Asadi et al.'s changing-objective optimization paradigm for TD, does semi-gradient TD enjoy free monotonic residual descent, and how does it extend to stochastic K-step and non-convex neural TD?**](../../../questions/FRL-829/v1/) · Revision 1

Kavosh Asadi, Shoham Sabach, Yao Liu, Omer Gottesman, Rasool Fakoor. [TD Convergence: An Optimization Perspective](https://arxiv.org/pdf/2306.17750v2). .

## Evidence

The main declaration is `H20_09.theorem1b_alg2_residual_descent`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
