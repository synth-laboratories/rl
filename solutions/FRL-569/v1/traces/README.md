# Research record · FRL-569

[Question, revision 1](../../../../questions/FRL-569/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No polynomial-time algorithm in (K, d) exists under W[1] != FPT or ETH_R (and unconditionally P_R^0 != DNP_R^0), while for fixed d a tie-proof exact O_d(K^(d+1)) algorithm computes the minimum perturbation to the Pareto set.

Lean checks the variational decomposition, Multicolored Clique and direct 3SAT reductions, hardness and inapproximability corollaries, algebraic complexity barrier, tie-proof exact O_d(K^(d+1)) algorithm, and main resolution.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.
