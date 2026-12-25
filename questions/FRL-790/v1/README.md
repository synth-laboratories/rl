# What model-free Bellman-error structural complexity measure and computationally efficient algorithm solve Hindsight-Observable POMDPs without revealing assumptions?

FRL-790 · Revision 1 · Open question · Adapted from the formulation of 31 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-790.html)

Partial observability › Model-free Hindsight-Observable POMDP complexity · Episodic POMDPs with post-episode latent state hindsight and general value classes · Bellman-error complexity C_HOMDP(F) and observability-free model-free PAC rate

Hindsight observability—revealing latent states after each episode while deploying observation-history policies during execution—eliminates all observability and revealing barriers for tabular and low-rank latent transition POMDPs via model-based MLE and optimistic belief planning. Whether a general model-free Bellman-error theory and tractable privileged-critic algorithm exist for HOMDPs remains open.

## Formulation

In a Hindsight-Observable MDP (HOMDP), at each episode k in [K] the agent executes an observation-history policy π(· | τ_h) with τ_h = (y_1, a_1, ..., y_h) and receives the true latent state trajectory x_{1:H+1} only after the episode ends. Under low-rank latent transitions T*(x' | x, a) = φ*(x, a)^T ψ*(x') of rank d, model-based HOP-V attains Õ(A H^5 d ε^(−2) log(|Θ||T|/δ)) sample complexity with zero dependence on emission singular values σ_min(O*) or mixing time τ_mix, but requires learning generative models (T, O) and solving an intractable optimistic POMDP planner.

$$
K_{\mathrm{PAC}}(\mathcal{A}_{\mathrm{MF}},\varepsilon,\delta)=\widetilde{O}\bigl(\mathrm{poly}(H,A,\mathcal{C}_{\mathrm{HOMDP}}(\mathcal{F}),\log\mathcal{N}(\mathcal{F}))\varepsilon^{-2}\bigr)\quad\text{indep. of }\sigma_{\min}(O^*),\tau_{\mathrm{mix}}.
$$

Define a general Bellman-error-type structural complexity measure C_HOMDP(F) (analogous to Bellman rank, bilinear classes, or Bellman Eluder dimension) strictly generalizing low-rank latent transitions for history-dependent value functions paired with hindsight latent states, and design model-free, computationally efficient algorithms (such as unbiased asymmetric actor–critic) achieving polynomial sample complexity independent of observability or revealing parameters.

## What the evidence establishes

- **Golowich et al. · 7 Jun 2022** · [Theorem 1.1, pp. 4–6, p. 5](<https://arxiv.org/pdf/2206.03446v1#page=5>) — Establishes polynomial-sample learning in standard observable POMDPs without hindsight, with unavoidable dependence on emission observability γ.
- **Liu et al. · 24 May 2022** · [Sections 3–4, pp. 5–10, p. 6](<https://arxiv.org/pdf/2204.08967v2#page=6>) — Proves polynomial sample complexity for weakly revealing POMDPs via OMLE, requiring bounded inverse revealing constants absent in HOMDPs.
- **Lee et al. · 3 Feb 2023** · [Theorem 4.2, p. 5, Theorem 6.3, p. 8, and Section 7, p. 8, p. 8](<https://arxiv.org/pdf/2301.13857v2#page=8>) — Introduces HOMDPs, proves observability-free bounds for tabular HOP-B and low-rank model-based HOP-V, and explicitly leaves model-free RL and Bellman-error structural conditions for HOMDPs open.
- **Guo et al. · May 2024** · [Sections 3–4, pp. 4–8, p. 5](<https://proceedings.iclr.cc/paper_files/paper/2024/file/4958a8ad01f524de2ec5274678ffa5a4-Paper-Conference.pdf#page=5>) — Extends hindsight observability to multiple noisy hindsight observations rather than exact latent states, remaining model-based under low-rank structure.

Model-based MLE algorithms requiring generative transition and emission modeling with intractable optimistic belief-space planners, tabular or low-rank-only transition assumptions, or heuristic asymmetric actor–critic methods lacking finite-sample exploration guarantees do not settle model-free HOMDP complexity.

## Source

Jonathan N. Lee, Alekh Agarwal, Christoph Dann, Tong Zhang · [Learning in POMDPs is Sample-Efficient with Hindsight Observability](<https://arxiv.org/pdf/2301.13857v2#page=8>) · ICML 2023 · arXiv 2301.13857v2 · Section 7, p. 8, and Section 6.3, Theorem 6.3, pp. 7–8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-790) · [All questions](../../../README.md)
