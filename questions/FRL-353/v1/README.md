# Can projection-free linear exploration stop at the optimal fixed-confidence sample rate?

FRL-353 · Revision 1 · Open question · Posed 9 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-353.html)

Exploration › Linear pure exploration · Transductive Gaussian bandit · Expected stopping time

Posterior-sampling methods can design informative measurements without enumerating a large answer set. Can they also certify when they have learned enough while attaining the exact asymptotic sample complexity?

## Formulation

Let X and Z be finite measurement and answer sets in R^d with span(Z) contained in span(X). Consider a known compact, convex parameter set Θ with nonempty interior and at least two parameters with different unique best answers. An unknown θ in Θ has unique maximizer z* of z·θ over Z. Measuring x in X returns x·θ plus independent N(0,1) noise. Permit linear maximization over Z and Gaussian sampling, including sampling conditional on Θ or on parameters in Θ with a different best answer from a given candidate when that event has positive mass. X is explicit for distributions and matrix calculations. For every δ ∈ (0,1) and every θ with a unique best answer, the learner must stop in finite expected time τ_δ and return z* with probability at least 1−δ.

$$
\limsup_{\delta\downarrow0}\frac{\mathbb E_\theta[\tau_\delta]}{\log(1/\delta)}\le T^*(\theta)
$$

Define 1/T*(θ) as the maximum over distributions w on X of the infimum over θ′ in Θ for which some z different from z* satisfies z·θ′ ≥ z*·θ′, of one half the sum over x of w_x[x·(θ−θ′)]². Can one learner achieve the displayed leading sample cost for all such θ using only the stated answer-set and sampling oracles, avoiding enumeration of Z and explicit projections onto individual answer regions? The bounded full-dimensional convex setting follows the geometric case discussed in the paper. The comparison includes equality on the answer-region boundaries, following its definition of the alternative set. Correctness is required when the unknown parameter has a unique best answer.

## What the evidence establishes

- **Degenne et al. · Jul 2020** · [Theorem 1 (p. 2), characteristic time and linear BAI case on p. 3, p. 3](<https://proceedings.mlr.press/v119/degenne20a/degenne20a.pdf#page=3>) — A change-of-measure lower bound identifies a characteristic time for finite linear pure exploration in the model studied there. The information comes from contrasting the true parameter with its hardest alternatives.
- **Degenne et al. · Jul 2020** · [Theorem 2, p. 6](<https://proceedings.mlr.press/v119/degenne20a/degenne20a.pdf#page=6>) — LinGame and LinGame-C attain the rate for the stated bounded Gaussian setting using a generalized likelihood-ratio stopping procedure and game-based allocation.
- **Li et al. · May 2024** · [Theorem 3.4; stopping-time remark on p. 6, p. 5](<https://proceedings.mlr.press/v238/li24h/li24h.pdf#page=5>) — PEPS attains the optimal fixed-allocation exponent for its conditional posterior misidentification probability along epoch boundaries using sampling and linear maximization. The paper leaves a fixed-confidence stopping rule open.
- **Kone et al. · May 2025** · [Theorem 1 (p. 6), Lemma 2 (p. 5) and Section 5 (p. 9), p. 6](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/kone25a/kone25a.pdf#page=6>) — A posterior-sampling stopping rule attains the optimal expected stopping-time upper bound under calibrated sampling budget and inflation conditions on bounded convex models. Its proof of δ-correctness for structured single-output linear identification requires an unbounded parameter space, so the two guarantees are not established together on the bounded model.

Results for unconstrained parameter spaces or algorithms requiring separate projections for the answer regions address different versions.

## Source

Zhaoqi Li, Kevin Jamieson, Lalit Jain · [Optimal Exploration is no harder than Thompson Sampling](<https://proceedings.mlr.press/v238/li24h/li24h.pdf#page=6>) · AISTATS 2024 · Section 3.1, Remark on stopping times, p. 6.

[Original formulation · 2023 arXiv v1, PDF p. 9](<https://arxiv.org/pdf/2310.06069v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-353) · [All questions](../../../README.md)
