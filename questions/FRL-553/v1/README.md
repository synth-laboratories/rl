# Does self-play policy gradient converge with weak KL regularization?

FRL-553 · Revision 1 · Open question · Adapted from the formulation of 22 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-553.html)

Optimization › Preference optimization · Exact-gradient KL-regularized Nash learning · Last-iterate exploitability

A preference game can have a unique regularized equilibrium even when the policy is parameterized nonconvexly. Is a large regularization coefficient required for ordinary self-play policy gradient to reach it?

## Formulation

Prompts follow a fixed law ρ. For each prompt, preferences over a finite action set satisfy reciprocity. Write P(μ wins against π) for the mean win probability when both policies respond independently to the same prompt. Fix a full-support reference and a positive coefficient β. Define Vβ(π,μ) as P(μ wins against π) plus β times the mean KL divergence from π to the reference. The exploitability E(π) is Vβ(π,π) minus the minimum of Vβ(ν,π) over all response policies ν. For a differentiable policy map θ ↦ πθ on Euclidean space let Jβ(θ,μ)=Vβ(πθ,μ). Assume the root mean square over prompts of the policy ℓ₁ distance is at most G times the parameter distance. For each fixed opponent assume Jβ is L-smooth in θ. Let the map 𝒯 on parameters never increase E. At every θ in its range require the squared norm of the first-argument gradient at (θ,πθ) to be at least 2m E(πθ), for a positive constant m ≤ L. Start in that range.

$$
\theta_{t+1}=\mathcal T\!\left(\theta_t-\frac{1}{2L}\nabla_1 J_\beta(\theta_t,\pi_{\theta_t})\right),\qquad E(\pi_{\theta_t})\to0
$$

When βm is strictly below G², must the displayed iterates have vanishing exploitability under these assumptions? Hold the opponent fixed when differentiating, then use the updated policy as the opponent in the next round. The parameter update uses the exact gradient.

## What the evidence establishes

- **Tiapkin et al. · 22 Mar 2026** · [Proposition 3, equation (26), Assumptions 2–5 in Appendix C and Appendix E.1 on p. 63, p. 32](<https://arxiv.org/pdf/2505.19731v2#page=32>) — Proposition 3 proves geometric deterministic convergence under βm≥G² when the PL approximation error is zero. Section 4.1 and Appendix E.1 report non-monotonic behavior at weak regularization, which alone leaves asymptotic convergence unsettled.
- **Tiapkin et al. · 22 Mar 2026** · [Theorem 2, p. 8](<https://arxiv.org/pdf/2505.19731v2#page=8>) — Under the theorem’s conditions, adding a proximal outer loop allows the original regularization coefficient to be small. The inner problem uses additional regularization.
- **Calandriello et al. · Jul 2024** · [Propositions 4.1–4.2, p. 5](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/calandriello24a/calandriello24a.pdf#page=5>) — The equilibrium minimizes the online IPO objective in the paper’s policy setting, and the expected gradient equals the self-play update direction. These identities do not give a last-iterate theorem for the fixed parameter-space steps above.
- **Sokota et al. · 11 Apr 2023** · [Theorem 3.4 and §4.1, pp. 4–5, p. 4](<https://arxiv.org/pdf/2206.05825v4#page=4>) — Magnetic mirror descent gives last-iterate convergence with a regularization-dependent step in policy-space variational inequalities. The update and geometry differ from parameter-space self-play gradient.
- **Zhou et al. · 9 Jul 2025** · [Theorem 1 and full statement Theorem 4 (p. 17), p. 6](<https://arxiv.org/pdf/2503.08942v3#page=6>) — EGPO proves last-iterate convergence with exact extragradient updates under tabular softmax. The prediction and correction are separate steps.

The authors ask whether the stability condition is necessary. This version sets the approximation error to zero and fixes the largest constant step covered by Proposition 3 in its stable regime. A guarantee for a smaller step or a proximal method would address a different update.

## Source

Daniil Tiapkin, Daniele Calandriello, Denis Belomestny, Eric Moulines, Alexey Naumov, Kashif Rasul, Michal Valko, Pierre Menard · [Proximal Point Nash Learning from Human Feedback](<https://arxiv.org/pdf/2505.19731v2#page=6>) · arXiv 2505.19731v2 · Section 4.1, discussion of the stability condition, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-553) · [All questions](../../../README.md)
