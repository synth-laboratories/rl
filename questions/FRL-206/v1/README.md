# Can a densely perturbed hidden cycle be learned from a few colors?

FRL-206 · Revision 1 · Open question · Posed 7 Nov 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-206.html)

Partial observability › Hidden Markov identification · Fixed observation alphabet · Observed sample complexity

A hidden state usually advances around a cycle. Occasionally it makes a jump along a dense graph. The learner sees each visited state’s color and wants to recover the model.

## Formulation

Consider an ergodic hidden Markov model with n states. Its transition law mixes a directed n-cycle P with the simple random walk U on an unknown undirected simple regular graph of degree at least nᶜ for fixed c in (0,1). Fix the jump probability α in (0,1/2). Give every state a color independently and uniformly from the same fixed alphabet of m≥2 colors, once, and emit that color on every visit. The learner knows the family and n. Its data are independent stationary observation windows, all with the same latent coloring, and its budget N counts observed symbols. It must recover the two kernels up to a common relabeling of the hidden states.

$$
T=(1-\alpha)P+\alpha U,\qquad N\le\operatorname{poly}(n,1/\varepsilon)
$$

Is there a polynomial sample bound, uniform over the transition family, for achieving entrywise error ε in both kernels with probability at least 3/4 over the coloring, the data and estimator randomness? The accuracy may decrease with n. Fixed confidence, symbol counting and entrywise error are editorial conventions. We use the paper’s random-color model from Section 2.4 to specify the emission law, which the displayed question leaves implicit.

## What the evidence establishes

- **Sharan et al. · Dec 2017** · [Theorem 2 and Theorem 1 on pp. 1–2, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2017/file/6aca97005c68f1206823815f66102863-Paper.pdf#page=6>) — Sparse, well-conditioned transitions with random sparse emissions permit recovery from short windows. Pure dense regular walks give superpolynomial sample lower bounds even with random emissions.
- **Nguyen · 17 Dec 2026** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2612.09407v2#page=2>) — For a simple random walk on an unknown undirected graph, even infinite data cannot ensure worst-case recovery with a fixed random-color alphabet. Its worst-case class permits arbitrary undirected simple graphs.
- **Zhang et al. · 9 Nov 2026** · [Propositions 3.25 and 3.27 and Theorem 3.29, p. 9](<https://arxiv.org/pdf/2611.12575v1#page=9>) — In a different overcomplete model class, the authors separate parameter recovery from the existence of an informative future test and quantify the role of conditioning of past-history beliefs.

The hidden graph has a directed cyclic component, and its fixed coloring is shared by every observed window.

## Source

Vatsal Sharan, Sham Kakade, Percy Liang, Gregory Valiant · [Learning Overcomplete HMMs](<https://proceedings.neurips.cc/paper_files/paper/2017/file/6aca97005c68f1206823815f66102863-Paper.pdf#page=7>) · NeurIPS 2017 · Section 3.1, condition 3 and the displayed open question, p. 7.

[Original dense cycle-mixture question · November 2017 preprint, p. 9](<https://arxiv.org/pdf/1711.02309v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-206) · [All questions](../../../README.md)
