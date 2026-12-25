# Can representation-aware or train–test co-designed inference-time alignment beat the black-box coverage skyline, and what is the sharp dense-vs-sparse verifier scaling separation?

FRL-751 · Revision 1 · Open question · Adapted from the formulation of 27 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-751.html)

Learning theory › Representation-aware inference alignment and verifier scaling · Inference-time alignment with imperfect verifiers and horizon-H reasoning · Regret beyond black-box coverage skyline and ORM-vs-PRM scaling ratio

In black-box sample-and-evaluate alignment, InferenceTimePessimism hits the exact minimax skyline Θ(√(C^{π*} ε_RM^2)) while Best-of-N degrades at Θ((C^{π*} ε_RM^2)^(1/3)), and verifier-based reasoning beats verifier-free distillation by Ω̃(√H) on bi-level rewards. Beating the black-box skyline via internal representations or co-design—and pinning down dense-vs-sparse verifier scaling—remains open.

## Formulation

In inference-time alignment, a learner samples N responses from π_ref(· | x) and queries an imperfect reward model r with mean-squared error ε_RM^2(x) = E_{π_ref}[(r − r*)^2] against comparator π* with χ²-coverage C^{π*}(x) = E_{π*}[π*/π_ref]. In horizon-H verifier-guided reasoning, compare verifier-free cloning, sparse outcome-reward verification (ORM), and dense process-reward verification (PRM) under general non-bi-level rewards and adaptive per-prompt test-time budgets N(x).

$$
J(\pi^*;x)-J(\pi_{\mathrm{inf}};x)\ll\sqrt{C^{\pi^*}(x)\,\varepsilon_{\mathrm{RM}}^2(x)},\qquad \mathrm{SubOpt}_{\mathrm{ORM}}(n,H)\ \text{vs.}\ \mathrm{SubOpt}_{\mathrm{PRM}}(n,H).
$$

First, can white-box algorithms exploiting internal representations φ(x, y) of π_ref—or joint co-design of training-time policies and non-BoN inference algorithms, or online verifier exploration—strictly surpass the black-box coverage skyline √(C^{π*} ε_RM^2)? Second, what is the sharp minimax test-time scaling separation between sparse outcome verifiers and dense process verifiers under general continuous or multi-level rewards and adaptive compute budgets N(x)?

## What the evidence establishes

- **Chow et al. · 25 Nov 2025** · [Sections 3–4, pp. 3–7, p. 3](<https://arxiv.org/pdf/2412.15287v2#page=3>) — Initiates inference-aware fine-tuning directly optimizing Best-of-N objectives empirically, without provable train–test co-design optimality guarantees under imperfect verifiers.
- **Setlur et al. · 18 Feb 2025** · [Theorems 5.1 and 5.4, pp. 7–8, and Section 8, p. 17, p. 17](<https://arxiv.org/pdf/2502.12118v2#page=17>) — Proves an Ω̃(√H) test-time scaling separation between verifier-based and verifier-free learners under bi-level rewards, explicitly leaving dense-vs-sparse verifier separations and general rewards open.
- **Huang et al. · 7 Apr 2025** · [Proposition 2.3, p. 5, Theorems 3.1–3.2 and 4.1, pp. 6–10, and Section 6, p. 13, p. 13](<https://arxiv.org/pdf/2503.21878v2#page=13>) — Establishes the black-box √(C^{π*} ε_RM^2) skyline, proves Best-of-N suboptimality and InferenceTimePessimism optimality, and poses representation-aware alignment, co-design, and online inference exploration as open.
- **Huang et al. · 12 Jun 2025** · [Section 7, p. 12, p. 12](<https://arxiv.org/pdf/2506.05295v2#page=12>) — Separates self-consistency Θ(1/Δ^2) from Best-of-N Θ(1/Δ) and analyzes Transformer self-correction, leaving realistic multilayer architectures and imperfect-verifier scaling separations open.

Black-box sample-and-evaluate bounds governed by C^{π*}(x), heuristic BoN-aware fine-tuning without provable optimality against imperfect verifiers, or verifier-free versus verifier-based separations restricted to bi-level rewards do not settle these frontiers.

## Source

Audrey Huang, Adam Block, Qinghua Liu, Nan Jiang, Akshay Krishnamurthy, Dylan J. Foster · [Is Best-of-N the Best of Them? Coverage, Scaling, and Optimality in Inference-Time Alignment](<https://arxiv.org/pdf/2503.21878v2#page=13>) · ICML 2025 · arXiv 2503.21878v2 · Section 6, p. 13, Proposition 2.3, p. 5, and Theorems 3.1–3.2 and 4.1, pp. 6–10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-751) · [All questions](../../../README.md)
