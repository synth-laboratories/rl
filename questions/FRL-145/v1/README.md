# Does good coverage make clipped fine-tuning efficient?

FRL-145 · Revision 1 · Open question · Posed 10 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-145.html)

Optimization › Policy optimization · Softmax contextual bandits · Samples and gradient steps

A base policy may already produce good responses. Can a fine-tuning rule that clips the importance ratios keep the cost of improving the policy tied to how often the base policy finds those responses?

## Formulation

Use a contextual bandit with unknown prompt law and finitely many responses. A known feature map φ defines softmax logits φ(x,y)ᵀθ and a deterministic reward r(x,y)=φ(x,y)ᵀθ* in [0,1] with unknown θ*. Start from a supplied π₀ in the class. Let C₀ be the mean reciprocal probability π₀ assigns to a prompt’s set of optimal responses. In round t, sample a fresh batch under πₜ. Starting at its parameters, take scalar-step subgradient ascent on the batch average of min{wr, clip(w)r}, where w=πθ(y|x)/πₜ(y|x) and clip bounds w between 1−τ₋ and 1+τ₊ for τ₋ in (0,1) and positive τ₊. The final inner iterate becomes the next policy. Use raw rewards and this objective alone.

$$
N_{\rm samples},N_{\rm steps}\le \operatorname{poly}(C_0,d,B_\phi,B_*,\varepsilon^{-1},\log(1/\delta))
$$

Can one algorithm choose widths, batches and steps from the supplied inputs and sampled data so that, for every instance with finite C₀ and every ε,δ in (0,1), its returned policy is within ε of the mean per-prompt maximum reward with probability at least 1−δ? The feature dimension is d. The norms of the features and reward coefficient are bounded by Bφ and B*. The softmax model and raw-reward scalar-step rule specify one version of the authors’ broader clipping-only question.

## What the evidence establishes

- **Huang et al. · 10 Nov 2026** · [Corollary 3.2 and Corollary H.2 on p. 98, p. 12](<https://arxiv.org/pdf/2611.14467v1#page=12>) — With an explicit KL penalty to the current policy, PPO-Lite bounds samples for approximate clipped updates in a finite class with realizable update targets. Its softmax-linear result also bounds gradient steps when clipping stays inactive.
- **Huang et al. · 25 Mar 2024** · [Theorem 2 and Corollary 1, with Assumption 5 on p. 5, p. 6](<https://arxiv.org/pdf/2312.12065v2#page=6>) — The neural variant bounds best-iterate error using entropic mirror descent, action-uniform actor data and assumptions on how the iterate distributions cover comparison policies.
- **Su et al. · 7 Oct 2026** · [Corollary 3.3, with Theorem 3.1 on p. 7 and Assumption 6 on p. 6, p. 8](<https://arxiv.org/pdf/2610.10273v1#page=8>) — Finite-batch PPO with a learned critic controls stationarity and critic tracking under an assumed population KL budget. The bounds do not convert base response coverage into a global value guarantee.
- **Huang et al. · 10 Nov 2026** · [Theorem 2.1, p. 5](<https://arxiv.org/pdf/2611.14467v1#page=5>) — Exact-gradient REINFORCE at a fixed step can take exponentially many updates to reach and stay near optimal even when the base policy has constant response coverage.

A KL penalty, an explicit trust region, or a separate base-policy sample stream changes the allowed update or its data.

## Source

Audrey Huang, Nan Jiang, Sham M. Kakade, Sadhika Malladi, Akshay Krishnamurthy, Dylan J. Foster · [A Theory of Policy Optimization in Post-Training: Coverage Collapse and Reference Resets](<https://arxiv.org/pdf/2611.14467v1#page=31>) · arXiv 2611.14467v1 · Training without KL regularization, with Definition 1.1 on p. 4 and Eqs. (4), (16) and (176) on pp. 6, 11 and 98, p. 31.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-145) · [All questions](../../../README.md)
