# Can continuous dueling bandits limit the cost of arbitrary preference errors?

FRL-563 · Revision 1 · Open question · Adapted from the formulation of 14 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-563.html)

Learning theory › Preference-based online learning · Continuous duels with smooth strongly concave utility and a supplied bound on action-dependent corruption · Expected cumulative clean preference regret

A preference learner can handle errors that diminish at a known rate. With the same total error budget, a judge may instead make its largest errors on especially informative comparisons. Does the total budget alone still determine the additional regret?

## Formulation

In each of T rounds the learner picks aₜ and bₜ in a known compact convex A⊂ℝᵈ containing the origin, with nonempty interior and bounded radius. A self-concordant barrier on A with bounded parameter ν is supplied. The unknown fixed utility μ is twice differentiable, strongly concave, smooth and Lipschitz on A. Its maximizer is a⋆. The known smooth link σ maps ℝ to [0,1], satisfies σ(x)=1−σ(−x) and is concave for x≥0. On a specified interval containing all clean utility differences, its first derivative is bounded above and away from zero and its second derivative is bounded and Lipschitz. The learner knows T, the nonnegative budget C and the regularity bounds. An adversary may know μ and use the history and both current actions to choose a real cₜ before the comparison is sampled. The learner sees only a bit with conditional mean σ(μ(aₜ)−μ(bₜ)+cₜ). The sum of |cₜ| is at most C on every trajectory.

$$
R_T=\mathbb E\!\left[\sum_{t=1}^T\left(\sigma(\mu(a^\star)-\mu(a_t))+\sigma(\mu(a^\star)-\mu(b_t))-1\right)\right]\le\widetilde O\!\left(d\sqrt T+dC\right)
$$

Can one algorithm guarantee the displayed expected regret for every allowed instance and adversary? Keep constants uniform in d, T and C with fixed bounds on radius, barrier parameter and regularity. Suppress only logarithmic factors in d and T. Computation is unrestricted.

## What the evidence establishes

- **Cheng et al. · Apr 2025** · [Theorem 3.1, Theorem 4.1 on p. 6 and Lemma 4.2 on p. 7, p. 5](<https://proceedings.iclr.cc/paper_files/paper/2025/file/496b549556509bbb9770bf9d335c5800-Paper-Conference.pdf#page=5>) — With a per-round decay envelope and a known exponent ρ, RoSMID attains order d max(√T,T^ρ) up to logarithms and constants that include the barrier parameter. The lower bounds match in the dimension and horizon ranges of the constructions.
- **Cheng et al. · Apr 2025** · [Section 4.1, Proposition 2, p. 9](<https://proceedings.iclr.cc/paper_files/paper/2025/file/496b549556509bbb9770bf9d335c5800-Paper-Conference.pdf#page=9>) — For total error of order at most T^ρ and sufficiently large T, the RoSMID bound at exponent q in [1/2,1) includes dT^q, √d T^((1−q)/2+ρ) and dT^ρ up to logarithms. The middle term can exceed the target even at q=1/2.
- **Di et al. · Jul 2025** · [Theorems 5.3–5.4 and the model in §3, p. 4, p. 6](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/di25a/di25a.pdf#page=6>) — With known d-dimensional features, linear utility and a supplied cap C on labels flipped after sampling, cumulative utility gaps of both actions are bounded with high probability by order (d√T+dC)/κ up to logs. Here κ lower bounds the link derivative. The error and regret measures both differ.

Both actions incur regret under the clean utility. Errors may be concentrated on the most informative comparisons. This version gives the learner the cumulative budget bound and fixes a bound on the barrier parameter to match the geometry dependence in the cited upper bounds.

## Source

Yuwei Cheng, Fan Yao, Xuefeng Liu, Haifeng Xu · [Learning from Imperfect Human Feedback: A Tale from Corruption-Robust Dueling](<https://proceedings.iclr.cc/paper_files/paper/2025/file/496b549556509bbb9770bf9d335c5800-Paper-Conference.pdf#page=10>) · ICLR 2025 proceedings · Section 6, Conclusion, p. 10. Section 2, pp. 3–5, defines the comparison model and regret. Section 4.1, p. 9, gives the bound without a decay assumption., p. 10.

[First located quantitative formulation · October 2024 preprint, p. 14](<https://arxiv.org/pdf/2405.11204v2#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-563) · [All questions](../../../README.md)
