# Can one interactive decision-making algorithm achieve both Graves–Lai instance-optimality and DEC minimax-optimality, and is the AEC burn-in necessary for expected regret?

FRL-727 · Revision 1 · Open question · Adapted from the formulation of 24 Apr 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-727.html)

Exploration › Instance-optimal and minimax interactive RL · Structured DMSO classes over finite and asymptotic horizons · Simultaneous Graves–Lai and DEC regret

The Allocation–Estimation Coefficient (AEC) characterizes the finite-time burn-in of non-asymptotic Graves–Lai instance-optimality for well-behaved learners, yet the achieving algorithm AE^2 can suffer linear regret over shorter horizons. Whether a single DMSO algorithm can be simultaneously Graves–Lai instance-optimal and DEC minimax-optimal—and whether heavy-tailed strategies evade the AEC burn-in—remains open.

## Formulation

In Decision-Making with Structured Observations with model class M and finite decision space Π, let glc(M, M*) be the Graves–Lai instance-optimal asymptotic coefficient, let aec_ε(M) be the Allocation–Estimation Coefficient measuring the finite-time cost of learning an ε-optimal Graves–Lai allocation η^{M*}, and let dec_γ^H(M) be the Hellinger DEC. Consider an interactive learner interacting with unknown M* in M over T rounds with expected regret E_{M*}[Reg(T)].

$$
\mathbb{E}_{M^*}[\mathrm{Reg}(T)]\le \min\Bigl\{(1+o(1))\,\mathrm{glc}(\mathcal{M},M^*)\log T+\mathrm{poly}(\mathrm{aec}(\mathcal{M}))\,o(\log T),\;\widetilde{O}\bigl(T\,\mathrm{dec}_{\gamma}^{\mathrm{H}}+\gamma\log|\mathcal{M}|\bigr)\Bigr\}.
$$

Does there exist a single DMSO algorithm that simultaneously achieves non-asymptotic Graves–Lai instance-optimal logarithmic regret at large T and DEC minimax-optimal √T-type regret at finite horizons T? Second, for any consistent algorithm achieving optimal expected regret without light-tail regularity restrictions, must the lower-order burn-in still scale as Ω(aec(M))?

## What the evidence establishes

- **Lattimore · Jul 2018** · [Theorem 1(a)–(c), p. 5, p. 5](<https://jmlr.org/papers/volume19/17-513/17-513.pdf#page=5>) — Proves ADA-UCB simultaneously attains Lai–Robbins asymptotic optimality and minimax O(√(KT)) regret in unstructured multi-armed bandits, showing best-of-both-worlds holds without structure.
- **Garivier et al. · 13 Oct 2018** · [Theorem 1, p. 9, and Section 2, p. 6, p. 9](<https://arxiv.org/pdf/1602.07182v3#page=9>) — Establishes simultaneous asymptotic instance-optimality and minimax-order regret via KL-UCB-type methods in unstructured bandits, without extending to structured DMSO classes.
- **Dong & Ma · 12 Jun 2023** · [Theorems 5.1 and 5.2, p. 10, p. 10](<https://arxiv.org/pdf/2206.02326v2#page=10>) — Proves asymptotic Graves–Lai instance-optimality for general interactive decision making, but with poly(|Π|) lower-order burn-in and no finite-horizon DEC minimax guarantee.
- **Wagenmaker & Foster · 24 Apr 2023** · [Theorems 2.1–2.2 and 3.1, Section 2.4, p. 18, and Section 5, pp. 38–39, p. 38](<https://arxiv.org/pdf/2304.12466v1#page=38>) — Introduces AEC and AE^2 for non-asymptotic Graves–Lai optimality with matching lower bounds for well-behaved learners, explicitly leaving simultaneous DEC minimaxity and unrestricted expected-regret AEC necessity open.

Simultaneous instance-optimal and minimax bounds restricted to unstructured finite-armed bandits or tabular MDPs with suboptimal leading constants, or AEC lower bounds assuming light-tailed/well-behaved regret tails, do not resolve the general DMSO questions.

## Source

Andrew Wagenmaker, Dylan J. Foster · [Instance-Optimality in Interactive Decision Making: Toward a Non-Asymptotic Theory](<https://arxiv.org/pdf/2304.12466v1#page=38>) · arXiv 2304.12466v1 · Section 2.4, p. 18, and Section 5, pp. 38–39.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-727) · [All questions](../../../README.md)
