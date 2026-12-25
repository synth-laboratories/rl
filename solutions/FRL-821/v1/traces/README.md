# Research record · FRL-821

[Question, revision 1](../../../../questions/FRL-821/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. For every L-smooth f and proper closed convex Psi on any real inner product space, proximal-PL, Xiao's strong gradient-mapping domination, and global KL_{1/2} are globally equivalent with exact unimprovable constants mu_GM = mu_PL / 4 and mu_PL = L mu_GM / (L + 3 mu_GM) and a sharp exponent trichotomy over theta in (0, 1]; in finite-horizon MDPs for all gamma in (0, 1], closed policy classes satisfy O(H)-mismatch gradient dominance while non-closed classes satisfy global degree-1 and factor-e local PL bounds under kernel-gradient sensitivity with matching Omega((gamma Lambda)^(H-1)) lower bounds.

Lean checks all 14 declarations of Part I (Xiao's conjecture across arbitrary real inner product spaces, direct proximal subgradients and interlacing, exact 1D C^{1,1} tightness witnesses, three-way equivalence with optimized beta*, unconstrained refinements, and the theta in (0, 1] trichotomy); Part II (Bhandari-Russo finite-horizon PG dominance Theorems 2.1-2.3 and Example 8) is proved analytically in the manuscript.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.
