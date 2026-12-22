# When does offline forward-KL learning leave the fast-rate regime?

FRL-500 · Revision 1 · Open question · Posed 9 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-500.html)

Learning theory › Offline contextual bandits · Known logging and single-policy coverage · Expected regularized suboptimality

Regularization can make learning a good policy from a fixed log require fewer samples. How do data coverage and regularization strength jointly determine when the faster rate is possible?

## Formulation

There are S contexts and A actions, with integers S≥1 and A≥3. An unknown full-support context distribution ρ, a supplied full-support logging and reference policy b, and conditional reward laws on [0,1] generate n independent identically distributed triples (s,a,R), with s∼ρ, a∼b(·|s) and E[R|s,a]=r(s,a). Here n is a positive integer. For an instance I and a stochastic policy π set J_I(π)=∑ₛρ(s)[∑ₐπ(a|s)r(s,a)−η⁻¹ KL(b(·|s)∥π(·|s))], where η≥4 is the inverse regularization strength and KL uses natural logarithms. If the policy assigns zero mass to any action in a context, its objective is −∞. Let π*_I maximize J_I over all policies. For a real C≥4, let ℐ(S,A,η,C) consist of all such instances whose optimal policy has coverage C*=maxₛ,ₐ π*_I(a|s)/b(a|s)≤C. In the minimax risk below, the learner knows b, η and C and may use any measurable randomized policy estimator π̂. Coverage constrains only the optimal policy. The supremum includes ρ, the reward laws and the logging policy, whose realized value is supplied to the learner. The expectation includes the log and independent estimator randomness.

$$
\mathcal R_n(S,A,\eta,C)=\inf_{\hat\pi}\sup_{I\in\mathcal I(S,A,\eta,C)}\mathbb E_I\!\left[J_I(\pi_I^*)-J_I(\hat\pi)\right]
$$

Determine the sharp order of this risk uniformly over all stated parameters and all positive sample sizes, allowing universal constants and factors polynomial in log(e n S A η C). Qingyue Zhao, Kaixuan Ji, Heyang Zhao and Quanquan Gu posed the transition question in May 2026. In December, Melihcan Erol and Chenghao Guo characterized n≥η²S⌊(A−1)/2⌋C³ and explicitly left smaller sample sizes open. The unknown part of the requested rate is that complementary region. The bounded-reward expected-risk formulation is an editorial specification of the transition question using the December paper’s model.

## What the evidence establishes

- **Zhao et al. · 9 Nov 2026** · [Theorem 3.2 and the following discussion, p. 6](<https://arxiv.org/pdf/2605.09214v3#page=6>) — Under single-optimal-policy concentrability, a tabular pessimistic algorithm has a high-probability sample complexity of order η(C*)²SA/ε up to logarithmic factors for sufficiently small target loss ε.
- **Zhao et al. · 9 Nov 2026** · [Theorem 4.1 and Appendix D.2 Theorem D.3, p. 18, p. 7](<https://arxiv.org/pdf/2605.09214v3#page=7>) — The expected lower bound has order ηSA/n for even A, n larger than max{16SA,4η²SA} and a uniform logger with coverage bounded by an absolute constant. The two-action expected lower bound with uniform logging is of order min{η/n,1/√n} for n larger than 16.
- **Ji et al. · 26 Oct 2026** · [Theorem 4.2 and Theorems 5.1–5.2 and Remark 5.3, p. 8, p. 7](<https://arxiv.org/pdf/2605.02141v2#page=7>) — For policy-to-reference KL, the authors obtain near-matching fast and slow regimes with linear C* dependence in sample complexity, subject to their explicit η, C* and sample-size conditions, including C*≤exp(η/4) or C*≤exp(η/2) in their respective lower bounds.
- **Zhao et al. · 9 Nov 2026** · [Appendix E.4 Proposition E.3 and discussion, pp. 24–25, p. 24](<https://arxiv.org/pdf/2605.09214v3#page=24>) — The same forward-KL algorithm simultaneously enjoys high-probability upper bounds of order η(C*)²SA/n and √(C*SA/n), up to logarithmic factors. The corresponding upper crossover is at η of order √(n/[(C*)³SA]). The paper identifies a gap between this general crossover and its two-action lower result.
- **Erol & Guo · 20 Dec 2026** · [Theorem 1 and Appendix B.C, Theorem B.3, p. 16, p. 4](<https://arxiv.org/pdf/2612.33664v1#page=4>) — For n≥η²S⌊(A−1)/2⌋C³, the bounded-reward expected minimax risk lies between ηSAC²/(32768n) and ηSAC²/[8(n+1)]. The latter upper bound holds at all n. The appendix also gives large-sample confidence guarantees. The paper credits ChatGPT Astra with adapting earlier curvature arguments to contextual bandits and deriving appendix refinements.

The loss uses reference-to-policy KL and the learner knows the logging policy and coverage budget. Erol and Guo’s sample-size condition is sufficient for their matching bounds. The location and rate of the transition throughout the remaining positive sample sizes are the open part.

## Source

Qingyue Zhao, Kaixuan Ji, Heyang Zhao, Quanquan Gu · [Fast Rates for Offline Contextual Bandits with Forward-KL Regularization under Single-Policy Concentrability](<https://arxiv.org/pdf/2605.09214v3#page=25>) · arXiv 2605.09214v3 · Appendix E.4 after Proposition E.3, with Section 4 p. 7 and Section 6 item (ii) p. 10, p. 25.

[Zhao, Ji, Zhao and Gu · original May 2026 transition question, p. 9](<https://arxiv.org/pdf/2605.09214v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-500) · [All questions](../../../README.md)
