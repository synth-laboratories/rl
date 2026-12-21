# Can a learner control coupled coordinates safely with square-root regret?

FRL-104 · Revision 1 · Open question · Posed Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-104.html)

Learning theory › Safe adaptive control · Coupled linear dynamics · High-probability regret

A robot learning its own dynamics has to stay within limits while taking useful actions. A square-root cost bound is known for one coordinate. Coupled coordinates can change which directions are safe to explore.

## Formulation

From x₀ = 0, observe one trajectory xₜ₊₁ = Axₜ + Buₜ + wₜ of known length T, in fixed dimension n ≥ 2 with n inputs. The known prior bounds ‖A‖, ‖B‖ and ‖B⁻¹‖. The disturbances are independent and identically distributed from a known origin-symmetric sub-Gaussian law with bounded density. Safety requires Axₜ+Buₜ in a fixed known cube S centered at zero. A known noise set W contains zero and has probability at least 1−T⁻⁴. A known initializer g satisfies Ax+B(g(x)+v) ∈ S for every admitted model, every x ∈ S+W and every v with Euclidean norm at most c/log(eT), for a known positive c. Total cost uses fixed known positive definite quadratic state and input costs and the same state cost at T.

$$
\Pr\!\left(\{\forall t<T,\ Ax_t+Bu_t\in S\}\cap\{\mathrm{Reg}_T\le C\sqrt T(\log(eT))^k\}\right)\ge1-o(1/T)
$$

Can a learner with arbitrary computation attain both safety at every step and this regret bound on one event, uniformly over the admitted models? Regret is realized total cost minus the infimum expected cost over controllers in Equation 160. For each horizon the comparator knows the model and can choose any fixed real gain. It plays its proposed linear action when feasible and otherwise takes the feasible action of least quadratic input cost. The gain range and the uniform vector initializer specialize the authors’ cube example.

## What the evidence establishes

- **Schiffer & Janson · Jun 2026** · [Theorem 2 and Lemmas 2–3, p. 7](<https://raw.githubusercontent.com/mlresearch/v331/main/assets/schiffer26a/schiffer26a.pdf#page=7>) — The authors prove square-root regret for the corresponding scalar model and its clipped linear comparator, treating small and large noise separately.
- **Hutchinson et al. · 7 May 2026** · [Theorem 1 and comparator on p. 4, p. 7](<https://arxiv.org/pdf/2604.22158v2#page=7>) — For vector systems with Gaussian disturbances, an optimistic covariance method achieves square-root regret. Its constraints bound each violation probability separately and its benchmark is a strongly stable linear controller.
- **Li et al. · 31 Oct 2021** · [Theorem 4, p. 10](<https://arxiv.org/pdf/2111.00411v1#page=10>) — For vector dynamics and bounded noise, safe adaptive control gives a two-thirds power regret bound against a safe linear controller, with constraints on both states and inputs.

A marginal bound on the probability of leaving the cube at one time changes the safety requirement over a learning trajectory.

## Source

Benjamin Schiffer, Lucas Janson · [Foundations of Safe Online Reinforcement Learning in the Linear Quadratic Regulator: √T-Regret](<https://raw.githubusercontent.com/mlresearch/v331/main/assets/schiffer26a/schiffer26a.pdf#page=86>) · L4DC 2026, PMLR 331 · Appendix J, symmetric box case after Equation 160, p. 86.

[Earlier multidimensional formulation · October 2024 preprint, p. 163](<https://arxiv.org/pdf/2410.21081v1#page=163>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-104) · [All questions](../../../README.md)
