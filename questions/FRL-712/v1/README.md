# Under adaptive adversarial injections with unknown clean distribution, is every finite-VC class sublinearly learnable with abstention, what dimension characterizes it, and can learners be ERM-oracle-efficient?

FRL-712 · Revision 1 · Open question · Adapted from the formulation of 21 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-712.html)

Learning theory › Online learning with abstention · Adversarial injections into an unknown i.i.d. stream · Mistake and clean-abstention tradeoff

Tight mistake–abstention tradeoffs under adversarial injections are now completely settled for known clean distributions and for unknown distributions against oblivious adversaries, yet against adaptive adversaries current guarantees require finite reduction dimension. Whether every finite-VC class is adaptively learnable—and whether oracle-efficient learners exist even obliviously—remains open.

## Formulation

Let H ⊆ {0, 1}^X have finite VC dimension d, let h* in H be an unknown target concept, and let μ be an unknown distribution over X. Over T rounds, an adaptive adversary decides at each round t whether round t is clean (x_t ~ μ i.i.d.) or adversarially injected (x_t in X arbitrary), without revealing this bit. The learner outputs ŷ_t in {0, 1, ⊥}, observes h*(x_t) (or only when ŷ_t ≠ ⊥), incurs mistake count M_T on all predicting rounds where ŷ_t ≠ h*(x_t), and incurs false-abstention count A_T only on clean rounds where ŷ_t = ⊥.

$$
\mathbb{E}[M_T + A_T]\ \le\ \mathrm{poly}(d)\,T^{1-\Omega(1)}\quad \text{vs.}\quad \widetilde{O}\!\bigl(\sqrt{dT}\bigr)\text{ against adaptive adversaries}.
$$

Does every finite-VC hypothesis class H admit sublinear expected combined error E[M_T + A_T] against an adaptive adversary with unknown μ, or if not, what combinatorial dimension between VC(H) and Littlestone dimension characterizes adaptive learnability? Even against oblivious adversaries, does an algorithm using poly(T, d) calls to an ERM or consistency oracle achieve the tight O(√(dT)) tradeoff?

## What the evidence establishes

- **Neu & Zhivotovskiy · 28 Jan 2020** · [Section 3, Theorem 1, p. 4, and Section 6, p. 11, p. 11](<https://arxiv.org/pdf/2001.10623v1#page=11>) — Establishes fast horizon-independent regret rates for adversarial online prediction with paid abstention cost below 1/2, framing the role of abstention in bypassing standard online lower bounds.
- **Goel et al. · 22 Jun 2023** · [Section 1, pp. 1–3, and Section 7, p. 16, p. 16](<https://arxiv.org/pdf/2306.13119v1#page=16>) — Introduces the adversarial-injection abstention model, separating VC learnability from Littlestone dimension and conjecturing linear VC dependence.
- **Edelman & Goel · 23 Feb 2026** · [Section 1, pp. 1–3, Theorem 5.5, p. 12, and Section 6, p. 13, p. 13](<https://arxiv.org/pdf/2602.20111v1#page=13>) — Proves tight Ω(√T) distribution-agnostic lower bounds even for VC = 1 and poses finding the exact characterizing combinatorial dimension as a central open problem.
- **Blanchard et al. · 21 Nov 2026** · [Section 4, Corollary 4.1 & Theorem 4.2, pp. 12–15, and Section 7, p. 25, p. 25](<https://arxiv.org/pdf/2611.28579v1#page=25>) — Closes the known-μ O(d log T) and unknown-μ oblivious O(√(dT)) tradeoffs via weighted shattering potentials, while leaving adaptive adversaries for general finite-VC classes and computational efficiency open.

Guarantees assuming a known clean distribution μ, oblivious adversaries, finite reduction or certificate dimension, or exponential-time version-space shattering potentials do not settle general finite-VC adaptive learnability or oracle efficiency.

## Source

Moïse Blanchard, Ezra Edelman, Surbhi Goel, Shyam Narayanan, Jialin Yu · [Tight Mistake–Abstention Tradeoffs for Sequential Prediction under Adversarial Injections](<https://arxiv.org/pdf/2611.28579v1#page=25>) · arXiv 2611.28579v1 · Section 7, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-712) · [All questions](../../../README.md)
