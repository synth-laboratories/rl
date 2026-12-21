# Can remembering a direction give a square-root gain in spectral gap?

FRL-181 · Revision 1 · Conjecture · Posed 18 Jul 2012 · [FrontierRL](https://frontierrltheory.com/questions/frl-181.html)

Markov chains › Nonreversible Markov chains · Finite Abelian groups · Absolute spectral gap

An ordinary walk chooses a new direction at every step. If a lifted walk can stick with its previous direction, how much faster can its asymptotic spectral decay become?

## Formulation

Let G be a finite Abelian group and S a symmetric generating set of size m ≥ 2. The base kernel L on G adds an element drawn uniformly from S. For a ∈ [0,1], the lifted kernel Mₐ on G × S sends (x,v) to (x+v,w), keeping w=v with probability a and otherwise drawing w uniformly from S. Both kernels have uniform invariant laws on their respective state spaces. For either kernel P, g(P) is one minus the largest modulus of an eigenvalue of P acting on mean-zero functions. Keep the discrete-time kernels as given, including periodic cases.

$$
c_m\sqrt{g(L)}\;\le\;\max_{0\le a\le1} g(M_a)\;\le\;C_m\sqrt{g(L)}
$$

Do positive constants cₘ and Cₘ depending only on m work for every G and S? This asks for the quantitative comparison at the largest gap. The comparison is separate from the claim that the gap rises and then falls as persistence increases.

## What the evidence establishes

- **Diaconis & Miclo · 13 Feb 2014** · [Theorem 1.2 and discussion of Conjecture 1.3 on p. 9, p. 8](<https://www.numdam.org/article/AFST_2013_6_22_3_573_0.pdf#page=8>) — The original paper gives an exact optimum for a perturbation that suppresses reversals. When the two directions are distinct inverses, that perturbation is directional persistence and yields the square-root comparison.
- **Eberle & Lörler · 17 Oct 2026** · [Theorem 24 and comparison on p. 19, p. 18](<https://arxiv.org/pdf/2607.10801v2#page=18>) — In a continuous-time model with independent motion and refresh clocks, the calibrated refresh rate gives an inverse-square-root relaxation-time upper bound and a square-root lower bound on the generator’s real-part gap.

The discrete comparison uses absolute eigenvalue moduli. The continuous-time relaxation order is sharp in its own setting, and the generator result supplies only a lower bound on the real-part gap.

## Source

Persi Diaconis, Laurent Miclo · [On the spectral analysis of second-order Markov chains](<https://perso.math.univ-toulouse.fr/miclo/files/2012/04/second.pdf#page=6>) · Author manuscript · HAL, July 2012 · Conjecture 3, square-root comparison, p. 6.

[Original formulation · HAL preprint, Conjecture 3, p. 6](<https://perso.math.univ-toulouse.fr/miclo/files/2012/04/second.pdf#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-181) · [All questions](../../../README.md)
