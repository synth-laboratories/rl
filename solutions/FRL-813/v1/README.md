# Does weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) force memory growth with the task count T under a finite-precision bit model?

FRL-813 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Whenever RL/epsilon >= 3/2 in any dimension d >= 2, weakly optimal continual learning of linear regression slabs on a b-bit fixed-point grid forces linear-in-T memory growth Omega_d(T b) up to T <= c_d 2^((d-1)/(d+1) b) and saturates at the exact exponential lattice-polytope ceiling Theta_d(2^(d(d-1)/(d+1) b)), strictly refuting O(poly(d, b))-bit summaries (with an explicit integer paraboloid lower bound at least c_d 2^((d-1)/2 b) bits, a sharp 0-bit boundary at RL/epsilon <= 1, and finite-state impossibility on continuous [-R, R]^d even at T = 1).

Lean checks the Knoblauch-Diethe state-separation theorem, half-space slab realization for RL/epsilon >= 3/2, 0-bit optimality at RL/epsilon <= 1 and y = 0, the non-nested inseparable counterexample, universal exposed-edge separation, the explicit integer paraboloid exponential lower bound across all d >= 2, continuous transfer, and T = 1 finite-state impossibility; Farey-Jarnik d = 2 and general-d tilted paraboloid saturation exponents and matching upper bounds are proved in the manuscript.

## Question

[**Does weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) force memory growth with the task count T under a finite-precision bit model?**](../../../questions/FRL-813/v1/) · Revision 1

Jeremias Knoblauch, Tom Diethe. [Optimal continual learning, revisited: a machine-checked audit of Optimal Continual Learning has Perfect Memory and is NP-hard, and what it means in practice](https://arxiv.org/pdf/2612.28835v1). .

## Evidence

The main declaration is `H19_05.theorem4_paraboloid_memory_lower_bound`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
