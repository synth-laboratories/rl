# How hard is testing local identifiability of a hidden Markov model?

FRL-417 · Revision 1 · Open question · Posed 6 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-417.html)

Partial observability › Hidden-state identification · Finite hidden Markov models · Decision complexity

An unlimited observation record can distinguish the parameters of some hidden-state models from every sufficiently nearby rival. How hard is it to determine whether a given model has this property?

## Formulation

The input is a finite hidden Markov model M=(n,π,A,B) with rational probability entries and known finite observation alphabet Σ with at least two symbols. The model emits conditional on the current hidden state before transitioning, with π its initial law, A its transition matrix and B its emission matrix. Let ℋₙ be the class of all real-valued stochastic models with the same n labeled states and alphabet. They satisfy only stochasticity, without fixed-entry masks. Write P_M(w) for the probability that M generates the finite observation prefix w. The test accepts when there is a positive radius such that every rival giving the same P_M(w) for all finite words w, within that radius in Euclidean distance over all probability entries, is numerically equal to M.

$$
\exists \delta>0\;\forall M'\in\mathcal H_n:\ [(\|M'-M\|_2\le\delta\land P_{M'}=P_M)\Rightarrow M'=M]
$$

What is the complexity of this decision problem in terms of the bit length of the rational target and alphabet? In particular, is it complete under polynomial-time many-one reductions for the universal theory of the reals, the class of decision problems polynomial-time many-one reducible to truth of universally quantified sentences over real polynomial constraints?

## What the evidence establishes

- **Zubia & Jansen · 6 Oct 2026** · [Proposition 34 and Theorem 35, p. 13](<https://arxiv.org/pdf/2610.09104v1#page=13>) — The problem belongs to the complexity class of the universal theory of the reals. A separation bound for an isolated equivalent model permits a polynomial-size existential real formula for the complementary problem.
- **Zubia & Jansen · 6 Oct 2026** · [Theorems 15 and 17, p. 10](<https://arxiv.org/pdf/2610.09104v1#page=10>) — Deciding global identifiability within a parameterized family is hard for the universal theory of the reals under simple parameterizations, and coNP-hard under fixed-entry masks.
- **Cole · 18 Jul 2019** · [Section 3, p. 10](<https://link.springer.com/content/pdf/10.1007/s40300-019-00156-3.pdf#page=10>) — Symbolic algebra methods for model families use exhaustive summaries and systems of equations to investigate local and global identifiability, without a worst-case bit-complexity classification for a single model.

This test concerns output laws of unrestricted nearby models with fixed state count and numeric state labels.

## Source

Markel Zubia, Nils Jansen · [On the Computational Complexity of Hidden Markov Model Identification](<https://arxiv.org/pdf/2610.09104v1#page=15>) · arXiv 2610.09104v1 · Section 8, Open questions and future work, referring to Problem 33 on page 13, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-417) · [All questions](../../../README.md)
