# Can two decisions predict how memory changes success on long episodes?

FRL-195 · Revision 1 · Conjecture · Posed 3 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-195.html)

Learning theory › Sparse reward dynamics · Linear recurrent policies · Reward decay rate

A recurrent student gets a reward only if every decision agrees with a teacher. Does the first change in the long-episode success rate follow from what happens in a two-decision episode?

## Formulation

Drive two linear recurrent networks of common finite hidden dimension with the same independent standard Gaussian inputs xₜ. Both start at zero. The student follows hₜ=εAhₜ₋₁+Bxₜ and the teacher follows the starred version. Their actions are the signs of cᵀhₜ and (c*)ᵀh*ₜ. All matrices and readout vectors are fixed. Assume cᵀB and (c*)ᵀB* are nonzero and noncollinear. Write P_T(ε) for the probability of agreement at all T steps, p=P₁(0), and J₂ for the coefficient of ε² in P₂(ε). Let Zₜ be the joint state and χ(z) the agreement indicator at z. For every sufficiently small nonzero ε, assume the killed operator K_ε f(z)=χ(z) E[f(Zₜ₊₁) | Zₜ=z] has a positive simple eigenvalue strictly dominant in modulus on L² of the stationary Gaussian law on the reachable span. Assume nonzero overlap of the reset trajectory with that mode as in Appendix C.4. Let μ(ε)=lim as T→∞ of P_{T+1}(ε)/P_T(ε).

$$
\mu(\varepsilon)=p+\frac{J_2}{p}\,\varepsilon^2+O(\varepsilon^4)
$$

For every fixed pair of networks satisfying the stated conditions, does this expansion hold as ε tends to zero? Equation (121) gives ε²J₂ in terms of the instantaneous and one-step lagged responses. The author presents Equation (166) as a formal prediction and identifies the required uniform control in episode length as unestablished by the fixed-length computation.

## What the evidence establishes

- **Maoutsa · 9 Dec 2026** · [Appendix B.7, Equation (123), with Equation (121) on p. 50, p. 51](<https://arxiv.org/pdf/2612.06281v2#page=51>) — At each fixed horizon the paper computes the quadratic term in episode success. The remainder bound can depend on the horizon.
- **Maoutsa · 9 Dec 2026** · [Appendix C.4, Equations (151)–(155), continued on p. 56, p. 55](<https://arxiv.org/pdf/2612.06281v2#page=55>) — Under stability and the stated spectral and reset conditions, the leading eigenvalue of the killed transfer operator determines the large-horizon success rate.
- **Aurzada & Kettner · 10 Sept 2019** · [Theorems 1 and 2, p. 4](<https://arxiv.org/pdf/1810.09861v2#page=4>) — A scalar Gaussian AR(1) process staying in a half-line has a persistence eigenvalue with a convergent expansion around zero recurrence.
- **Aurzada et al. · 18 Jul 2025** · [Theorems 2.1 and 2.3, with Theorem 2.3 continuing on p. 6, p. 5](<https://www.impan.pl/shop/publication/transaction/download/product/115926#page=5>) — A Gaussian MA(1) process also has an analytic persistence eigenvalue near zero lag coefficient when the survival condition is that its scalar output stays nonnegative.

The matrices are held fixed when measuring the decay rate. A claim about time to learn requires control of the policy as its weights change.

## Source

Dimitra Maoutsa · [A dynamical systems theory of reward-modulated learning in linear recurrent networks](<https://arxiv.org/pdf/2612.06281v2#page=56>) · arXiv 2612.06281v2 · Appendix C.5, formal prediction in Equation (166), p. 56.

[Original formulation · December 2026 preprint, p. 56](<https://arxiv.org/pdf/2612.06281v1#page=56>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-195) · [All questions](../../../README.md)
