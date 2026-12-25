# When do multi-step deterministic latent world models exist and remain learnable for value-equivalent planning in stochastic MDPs, and can a single calibrated loss jointly learn models and values?

FRL-775 · Revision 1 · Open question · Adapted from the formulation of 28 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-775.html)

Learning theory › Multi-step deterministic value-equivalence and calibrated joint VAML losses · Stochastic MDPs with multi-step deterministic or probabilistic latent world models · Multi-step deterministic learnability and single calibrated joint model-value surrogate loss

Standard multi-step value-aware losses (m, b)-VAML are uncalibrated for stochastic world models due to double-sampling variance; variance-corrected CVAML calibrates model-only updates (b = 0), yet joint model-value updates (m ≥ 1, b ≥ 1) still fail to recover per-state values, while deterministic latent sufficiency is proved only as 1-step measurable existence on connected continuous spaces. Multi-step deterministic learnability and calibrated joint model-value losses remain open.

## Formulation

In the (m, b)-VAML family unifying IterVAML, MuZero, TD-MPC, and TD learning, a model p̂ and value function V̂ minimize E[(V̂(x̂^(m)) − sg([T_{P^π}^b V_tar](x^(m))))^2 | x] over m-step model rollouts x̂^(m). For stochastic p̂, uncalibrated variance bias +Var_{p̂}(V(x̂^(m))) breaks optimality; multi-sample variance subtraction calibrates (m ≥ 1, 0)-CVAML for model learning, but for joint (m ≥ 1, b ≥ 1) updates it enforces only E_{p̂}[V(x̂^(m))] ≈ E_{P^π}[T_{P^π}^b V_tar](x^(m)) rather than per-state accuracy V(x) = [T_{P^π}^b V_tar](x). Meanwhile, deterministic latent sufficiency V(f*(φ(x))) = E_p[V_X(x^(1))] is known only for m = 1, a single fixed continuous V, and connected compact spaces.

$$
\exists f^*:\ \forall m\ge 1,\ \forall\pi\in\Pi,\ V^{\pi}\bigl((f^*)^m(\phi(x))\bigr)=\mathbb{E}_{P^{\pi}}[V^{\pi}(x^{(m)})]\ \text{learnably, or calibrated }\mathcal{L}(\hat{p},\hat{V}).
$$

First, under what structural conditions—including discrete or disconnected state spaces and multi-step rollouts m ≥ 2 across a policy class Π—does a deterministic latent transition f* remain value-equivalent to a stochastic MDP, and what is the statistical sample complexity of learning it beyond mere measurability? Second, does there exist a single calibrated joint model-and-value surrogate loss (without a decoupled m = 0 TD head) that recovers both a calibrated stochastic model p̂ and accurate per-state values V(x)?

## What the evidence establishes

- **Voelcker et al. · 9 Jun 2025** · [Propositions 2–4 and Equation (5), pp. 4–5, and Proposition 5, p. 6, p. 6](<https://arxiv.org/pdf/2505.22772v2#page=6>) — Proves uncalibratedness of stochastic (m, b)-VAML, introduces variance-calibrated CVAML for b = 0, proves per-state value-recovery failure for joint (m ≥ 1, b ≥ 1) losses, and proves 1-step continuous measurable deterministic existence while leaving m ≥ 2, discrete spaces, learnability, and single calibrated joint losses open.
- **Lambert et al. · 19 Apr 2021** · [Sections 3–4, pp. 5–9, p. 6](<https://arxiv.org/pdf/2002.04523v3#page=6>) — Formalizes objective mismatch between transition likelihood and downstream control performance without constructing calibrated joint model-value losses.
- **Grimm et al. · 13 Dec 2021** · [Section 4, Proposition 5, p. 4, p. 4](<https://arxiv.org/pdf/2106.10316v2#page=4>) — Characterizes multi-step proper value equivalence in expectation without addressing deterministic latent realizability or single-sample stochastic-rollout calibration.

One-step measurable existence on connected compact spaces via the intermediate-value property, model-only (b = 0) CVAML calibration, or decoupled architectures relying on a separate m = 0 TD head do not settle multi-step deterministic learnability or single calibrated joint model-value losses.

## Source

Claas Voelcker, Anastasiia Pedan, Arash Ahmadian, Romina Abachi, Igor Gilitschenski, Amir-massoud Farahmand · [Calibrated Value-Aware Model Learning with Probabilistic Environment Models](<https://arxiv.org/pdf/2505.22772v2#page=6>) · ICML 2025 · arXiv 2505.22772v2 · Sections 4.2–4.4, Propositions 2–4, pp. 3–5, and Section 6.1, Proposition 5, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-775) · [All questions](../../../README.md)
