# What is the sharp corruption penalty for Matérn bandits?

FRL-522 · Revision 1 · Open question · Adapted from the formulation of 3 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-522.html)

Learning theory › Kernel bandits · Matérn RKHS with corrupted observations · Clean cumulative regret

In a Matérn bandit, a corrupted observation can mislead estimates at nearby points as well as at the queried point. How should the resulting regret scale with the budget, time horizon and kernel smoothness?

## Formulation

An unknown clean reward function f lies in the Matérn-ν reproducing kernel Hilbert space on [0,1]ᵈ, with fixed kernel length scale, kernel diagonal bounded by one and known norm bound. Fix ν greater than one, so the Lipschitz condition used in the continuous-domain comparison holds. At each round the learner selects a point xₜ and sees only f(xₜ)+ξₜ+cₜ. The ξₜ are independent centered sub-Gaussian noise draws with known scale. An adaptive adversary knows f and sees xₜ before choosing the additive corruption cₜ. The learner knows T and a cap C on the sum of |cₜ|, which holds almost surely.

$$
R_T=\sum_{t=1}^T(f(x^\star)-f(x_t)),\qquad \mathfrak R_\delta(C,T)=\inf_{\mathcal A}\inf\{b:\sup_{I}\Pr_{I,\mathcal A}(R_T>b)\le\delta\}
$$

What is the joint order of this minimax regret in C and T up to logarithmic factors? Take a clean maximizer x⋆, all admissible instances I and all randomized learning rules, with confidence parameter δ in (0,1/8] supplied. Fix d, ν, length scale, positive norm bound and positive noise scale. Phased elimination gives the clean term T to the power (ν+d)/(2ν+d) plus C times T to the power 3d/(4ν+2d), up to logarithms. A linear ceiling always applies. This selects the known-budget continuous Matérn case of the authors’ question.

## What the evidence establishes

- **Bogunovic et al. · 28 Mar 2022** · [Theorem 3 and Corollary 5, continuous-domain discussion and Table 1 (pp. 5–7), p. 5](<https://arxiv.org/pdf/2202.01850v2#page=5>) — Robust phased elimination gives the benchmark clean term plus a corruption penalty proportional to C times the maximum information gain to the three-halves power.
- **Cai & Scarlett · Jul 2021** · [Section 3.2, Theorem 3, p. 5](<https://proceedings.mlr.press/v139/cai21f/cai21f.pdf#page=5>) — For deterministic learners with noiseless rewards, an adversary with a before-action max-over-domain budget forces regret of order at least C to the power ν/(d+ν) times T to the power d/(d+ν). The theorem treats budgets bounded away from zero and polynomially below T.
- **Kang et al. · Dec 2023** · [Section 4, Theorems 4.1 and 4.2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2023/file/238f3b98bbe998b4f2234443907fe663-Paper-Conference.pdf#page=5>) — For Lipschitz rewards and known budget, robust zooming adds a penalty scaling as C to the power 1/(z+1) times T to the power z/(z+1), where z is the zooming dimension. This comparison uses metric geometry and gives no sharp rate in the Matérn smoothness.
- **Zhang et al. · 26 May 2026** · [Corollary 1 and its Matérn specialization, p. 8](<https://arxiv.org/pdf/2605.26585v1#page=8>) — The clean-rate time exponent is also achievable against adversarially chosen bounded RKHS loss functions relative to the best fixed point in hindsight. This theorem imposes structure on the entire loss function each round.

The perturbation here can be arbitrary at the sampled point. The comparator is a maximizer of a single clean reward function.

## Source

Ilija Bogunovic, Zihan Li, Andreas Krause, Jonathan Scarlett · [A Robust Phased Elimination Algorithm for Corruption-Tolerant Gaussian Process Bandits](<https://arxiv.org/pdf/2202.01850v2#page=9>) · arXiv 2202.01850v2 · Section 5, final sentence, with Section 3.3 and Table 1 (pp. 6–7), p. 9.

[Original formulation · February 2022 preprint, pp. 8–9](<https://arxiv.org/pdf/2202.01850v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-522) · [All questions](../../../README.md)
