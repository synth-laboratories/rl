# Can a memory threshold make robust POMDP planning NP-complete?

FRL-244 · Revision 1 · Open question · Posed 10 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-244.html)

Partial observability › Robust finite-memory control · Finite model uncertainty · Decision complexity

A larger controller can make robust planning easier to certify in blind environments. Bovy and colleagues ask whether a memory threshold can yield NP-completeness with general observation kernels.

## Formulation

The input gives n finite POMDPs on common state, action and observation sets, with rational model tables and unary horizon H. The controller knows all tables. A hidden environment is fixed for the whole episode. The controller starts from a shared initial memory law. At each time it draws an action from its memory and current observation, then updates memory using those inputs and the action. Both kernels may depend on time. The input supplies a cap m, polynomially bounded in the model encoding length, and rational threshold B. Write Πₘ for the allowed randomized controllers.

$$
\exists\pi\in\Pi_m:\quad\min_{1\le i\le n}\mathbb{E}_{M_i,\pi}\Big[\sum_{t=0}^{H-1}R_i(s_t,a_t)\Big]\ge B
$$

Is there a uniform lower bound on m in terms of n or other model parameters that makes this promised decision problem NP-complete for general observations? The supplied cap may exceed the lower bound and remains polynomially bounded.

## What the evidence establishes

- **Bovy et al. · 10 Oct 2026** · [Lemma 7.5 and Theorem 7.6, p. 8](<https://arxiv.org/pdf/2610.15010v1#page=8>) — For blind environments the promise that m is at least n yields NP-completeness. For each fixed rational α strictly between zero and one, the promise m≥αn yields completeness for the existential theory of the reals.
- **Bovy et al. · 10 Oct 2026** · [Proposition 7.7, p. 8](<https://arxiv.org/pdf/2610.15010v1#page=8>) — With general observation kernels, the promise m≥n yields completeness for the existential theory of the reals.
- **Bovy et al. · 10 Oct 2026** · [Lemma 4.6, p. 5](<https://arxiv.org/pdf/2610.15010v1#page=5>) — For a single POMDP and a supplied polynomial memory cap, a deterministic controller can attain the constrained optimum. The decision problem is NP-complete.
- **Brice et al. · 13 Nov 2026** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2605.07537v2#page=7>) — The exact unary-horizon threshold problem with general history-dependent policies is PSPACE-complete. That policy class places no cap on the controller’s memory.

The same controller must attain the exact expected-reward threshold in each candidate environment. The problem uses known model tables with no prior over the environment choice.

## Source

Eline M. Bovy, Caleb Probine, Marnix Suilen, Ufuk Topcu, Nils Jansen · [On the Complexity Gap Between POMDPs and Multi-Environment POMDPs](<https://arxiv.org/pdf/2610.15010v1#page=8>) · arXiv 2610.15010v1 · Section 7.2, paragraph after Proposition 7.7, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-244) · [All questions](../../../README.md)
