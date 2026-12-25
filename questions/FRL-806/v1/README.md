# What are the arbitrary-query lower bounds, neural representation dynamics, and generator–verifier compute laws for amortized self-improvement?

FRL-806 · Revision 1 · Open question · Adapted from the formulation of 2 Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-806.html)

Learning theory › Arbitrary-query limits and representation dynamics of self-improvement · Supervision-free amortized sharpening and self-trained verification for language models · Arbitrary-query C_cov lower bound, non-likelihood representation gains and (C_gen*, C_ver*)

Amortized self-improvement via SFT-Sharpening is minimax-optimal in the sample-and-evaluate oracle model while online RLHF-Sharpening (XPO) achieves an exponential separation on linear softmax classes using arbitrary base-model likelihood queries. Extending the C_cov lower bound to arbitrary queries, explaining neural representation learning under non-likelihood self-rewards, and optimizing generator–self-verifier compute splits remain open.

## Formulation

Given a pretrained autoregressive policy π_base : X → Δ(V^H) and a self-reward r_self derived solely from π_base (such as log π_base(y | x) or a self-trained verifier V_φ), amortized self-improvement outputs π̂ in Π achieving (ε, δ)-sharpening P_{x ~ μ}[π̂(y*(x) | x) ≥ 1 − δ] ≥ 1 − ε. With base coverage C_cov = E_μ[1 / π_base(y*(x) | x)] and Sequential Extrapolation Coefficient SEC(Π), sample-and-evaluate algorithms need m ≳ C_cov log |Π| / (ε^2 (1 + log(C_cov / ε))), whereas arbitrary-query XPO achieves O(SEC(Π) log(|Π|/ρ) / (γ_margin^2 δ^2 ε^2)).

$$
\inf_{\mathcal{A}_{\mathrm{arb}}}\sup_{\pi_{\mathrm{base}}\in\Pi}m(\mathcal{A}_{\mathrm{arb}})\gtrsim\frac{C_{\mathrm{cov}}\log|\Pi|}{\varepsilon^2(1+\log(C_{\mathrm{cov}}/\varepsilon))},\qquad (C_{\mathrm{gen}}^*,C_{\mathrm{ver}}^*).
$$

Resolve three open questions in supervision-free amortized self-improvement: (1) prove or refute the worst-case C_cov lower bound under the arbitrary-query oracle model (closing the oracle-model mismatch between SFT and XPO); (2) characterize Transformer representation-learning dynamics and non-likelihood self-rewards (such as self-critique and self-verification) that yield provable task-accuracy gains beyond base-model argmax sharpening; and (3) determine when self-trained verifiers reliably verify with references and find the compute-optimal generator–verifier allocation (C_gen*, C_ver*).

## What the evidence establishes

- **Huang et al. · 4 Dec 2024** · [Theorem 3.1, pp. 7–8, Theorems 4.3–4.4 and Footnote 6, p. 12, and Section 6, pp. 17–18, p. 12](<https://arxiv.org/pdf/2412.01951v2#page=12>) — Formalizes amortized self-improvement as sharpening, separates SFT-Sharpening from XPO on linear softmax classes, and explicitly leaves arbitrary-query lower bounds, representation dynamics, and richer self-rewards open.
- **Setlur et al. · 18 Feb 2025** · [Sections 3–5, pp. 6–12, p. 7](<https://arxiv.org/pdf/2502.12118v2#page=7>) — Analyzes scaling with an external verifier versus verifier-free behavior cloning, without addressing supervision-free self-trained verifiers or arbitrary-query sharpening lower bounds.
- **He et al. · 9 Mar 2026** · [Section 7, pp. 21–23, p. 21](<https://arxiv.org/pdf/2603.08660v1#page=21>) — Shows empirically that self-verification exploiting generation–verification asymmetry resists the collapse of intrinsic likelihood sharpening, lacking a formal convergence theory.
- **Wu & Raghunathan · 31 May 2026** · [Section 7, p. 10, p. 10](<https://arxiv.org/pdf/2605.30290v2#page=10>) — Demonstrates self-trained verification for training- and test-time self-improvement, explicitly posing verification-with-reference conditions and the compute-optimal generator–verifier split as open.

Lower bounds restricted to sample-and-evaluate oracles, external-verifier BoN or RLVR analyses, or architecture-agnostic likelihood-sharpening proofs that cannot surpass the base policy's argmax do not resolve these questions.

## Source

Audrey Huang, Cyril Zhang, Adam Block, Max Simchowitz, Dylan J. Foster, Jordan T. Ash, Dhruv Rohatgi, Akshay Krishnamurthy · [Self-Improvement in Language Models: The Sharpening Mechanism](<https://arxiv.org/pdf/2412.01951v2#page=12>) · ICLR 2025 · arXiv 2412.01951v2 · Theorems 4.3–4.4 and Footnote 6, p. 12, and Section 6, pp. 17–18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-806) · [All questions](../../../README.md)
