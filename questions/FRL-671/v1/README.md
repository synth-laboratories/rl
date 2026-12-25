# Is the All Substitutes and Complements demand-type family maximal for polynomial critical values in combinatorial contracts?

FRL-671 · Revision 1 · Open question · Adapted from the formulation of 16 Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-671.html)

Optimization › Algorithmic contract theory · Combinatorial action demand types · Polynomial critical-value frontier

Tropical geometry recently broke past Gross Substitutes in combinatorial contracts by showing that All Substitutes and Complements (ASC) reward functions have O(n²) critical values and admit polynomial-time optimal contracts. Is ASC the maximal anonymous dimensionally-invariant demand-type class with polynomially many critical values?

## Formulation

In the combinatorial action model of hidden-action contract design, an agent chooses an unobservable subset S ⊆ [n] of binary actions with additive cost c(S) = ∑_{i in S} c_i (c_i ≥ 0), inducing project success probability f(S) in [0, 1]. For a linear contract α in [0, 1], the agent selects a best response S^*(α) in argmax_{S⊆[n]} (α f(S) − c(S)), and the principal maximizes (1−α) f(S^*(α)). Let K(f, c) be the number of critical values α in [0, 1] where the agent's best response changes, and classify reward functions by their Baldwin–Klemperer demand-type family C.

$$
S^*(\alpha)\in\arg\max_{S\subseteq[n]}\bigl(\alpha f(S)-c(S)\bigr),\qquad \sup_{f\in\mathcal{C},\,c\in\mathbb{R}_{\ge 0}^n}\mathcal{K}(f,c) \le \operatorname{poly}(n)\ \Longleftrightarrow\ \mathcal{C}\subseteq\mathrm{ASC}.
$$

Resolve Conjecture F.1 of Baldwin, Dütting, Feldman, and Schlesinger: does every anonymous, dimensionally-invariant demand-type family C not contained in ASC admit reward functions and cost vectors with super-polynomially many critical values, or does a strictly larger tractable demand-type class exist? In parallel, determine the tight polynomial-query approximation ratios for submodular combinatorial contracts under value versus demand oracles.

## What the evidence establishes

- **Dütting et al. · 29 Sept 2021** · [Section 1, Open problems, p. 4, p. 4](<https://arxiv.org/pdf/2109.14260v1#page=4>) — Introduces combinatorial contracts, proves polynomial-time exact contracts for Gross Substitutes via O(n²) critical values, shows NP-hardness for general submodular rewards, and poses mapping the full tractability frontier.
- **Baldwin et al. · 16 Apr 2026** · [Main Theorems 1–2, pp. 3–4, and Conjecture F.1, p. 33, p. 3](<https://arxiv.org/pdf/2604.15125v1#page=3>) — Proves the ASC demand-type family strictly surpasses Gross Substitutes with O(n²) critical values and efficient demand queries, and conjectures that ASC is maximal among anonymous dimensionally-invariant families.

Tractability proofs for subclasses already contained in ASC (such as Gross Substitutes, supermodular, or ultra valuations) or non-anonymous ad hoc function families do not settle the general demand-type maximality frontier.

## Source

Elizabeth Baldwin, Paul Dütting, Michal Feldman, Maya Schlesinger · [Combinatorial Contracts Through Demand Types](<https://arxiv.org/pdf/2604.15125v1#page=33>) · arXiv 2604.15125v1 · Abstract, p. 1, Section 1, p. 4, and Appendix F, Conjecture F.1, pp. 32–33, p. 33.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-671) · [All questions](../../../README.md)
