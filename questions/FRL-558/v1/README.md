# Can a learner ask for fewer comparisons at the same regret?

FRL-558 · Revision 1 · Open question · Adapted from the formulation of 24 Jul 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-558.html)

Learning theory › Contextual dueling bandits · Realizable comparisons with selective requests · Dueling regret and comparison count

A preference learner can skip a noisy comparison but still incurs regret on both actions. For long runs, a known bound on the number of comparisons grows linearly with the eluder dimension. Can the learner improve the quadratic bound that holds across all horizons?

## Formulation

The learner knows the horizon T≥2, confidence parameter δ∈(0,1), class F, link φ and regression oracle. Each round an adversary reveals a context xₜ before the learner selects two of A actions, possibly identical, and decides whether to ask for a comparison. A query returns a fresh label yₜ∈{−1,1} with conditional probability φ(f*(xₜ,aₜ,bₜ)) of +1. Skipping a query yields no observation. F contains f* and has range [−1,1]. Its members are antisymmetric, with a positive score for a over b and b over c implying a positive score for a over c at the same context. The link satisfies φ(s)+φ(−s)=1 and is the derivative of an α-strongly convex function Φ. The online oracle in Assumption 2 predicts before each queried outcome with sublinear cumulative loss regret at most Υ(F,T) for ℓ(s,y)=Φ(s)−s(y+1)/2. Let a*(x) be the unique winner at x. The infimum Δ of f*(x,a*(x),a) over contexts and other actions is positive and unknown. D is the eluder dimension of F over context and action triples at scale Δ in Definition 2. Use β=4Υ/α+(16+24α)α⁻² log(4 log(eT)/δ).

$$
R_T\le\widetilde O\!\left(\min\{\sqrt{AT\beta},\, A^2\beta^2D/\Delta\}\right),\qquad Q_T\le\widetilde O\!\left(\min\{T,\, A^3\beta^3D^{2-\eta}/\Delta^2\}\right).
$$

Do some universal η∈(0,1] and a single procedure attain both bounds jointly with probability at least 1−δ for every admissible instance, horizon and confidence level? Q_T counts requests. R_T sums f*(xₜ,a*(xₜ),aₜ)+f*(xₜ,a*(xₜ),bₜ) on every round. Allow logarithmic factors but preserve both regret regimes and the displayed powers of A, β and Δ.

## What the evidence establishes

- **Sekhari et al. · 24 Jul 2023** · [Theorem 1, §3, p. 9](<https://arxiv.org/pdf/2307.12926v1#page=9>) — AURORA achieves the stated regret and a uniform query bound with D². Theorem 1 on p. 7 of the NeurIPS paper gives the same powers.
- **Sekhari et al. · Dec 2023** · [Proof of Lemma 17, pp. 26–27, equation (12), p. 26](<https://proceedings.neurips.cc/paper_files/paper/2023/file/2567c95fd41459a98a73ba893775d22a-Paper-Conference.pdf#page=26>) — When 56A²βD log(2/(δΔ))/Δ is below √(AT/β), the proof bounds queries by 10A²βD/Δ²+8A² log(1/δ). The other branch uses the horizon itself.
- **Sekhari et al. · 24 Jul 2023** · [Theorem 2 and Appendix B.4.1, p. 10](<https://arxiv.org/pdf/2307.12926v1#page=10>) — The lower bounds constrain joint regret and querying through the horizon, action count, and positive gap. They leave the exponent of the eluder dimension in the instance-dependent query bound unresolved.
- **Saha & Krishnamurthy · Mar 2022** · [Theorem 3 and Algorithm 1 on p. 11, p. 12](<https://proceedings.mlr.press/v167/saha22a/saha22a.pdf#page=12>) — MINMAXDB controls best-response regret using an online square-loss oracle and a comparison every round.
- **Saha & Schapire · Dec 2025** · [Theorem 5 and Algorithm 1 on p. 16, p. 7](<https://papers.neurips.cc/paper_files/paper/2025/file/d64efbf45d8aa17835829492f040a7c7-Paper-Conference.pdf#page=7>) — Double-Monster uses independent, identically distributed contexts and an offline regression oracle. Its best-response regret bound uses comparison feedback every round.

The preprint conjectures that the dependence on D can improve. This version asks for a power saving at unchanged regret and uses the Δ scale in Theorem 1. A smaller logarithmic improvement could still address the authors’ broader conjecture. The published paper retains the bounds and omits the conjecture.

## Source

Ayush Sekhari, Karthik Sridharan, Wen Sun, Runzhe Wu · [Contextual Bandits and Imitation Learning via Preference-Based Active Queries](<https://arxiv.org/pdf/2307.12926v1#page=13>) · arXiv 2307.12926v1 · Section 5, conjecture concerning the eluder dimension in query complexity, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-558) · [All questions](../../../README.md)
