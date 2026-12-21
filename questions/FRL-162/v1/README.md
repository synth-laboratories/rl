# How hard is testing a hidden Markov model for identifiability?

FRL-162 · Revision 1 · Open question · Posed 6 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-162.html)

Partial observability › Hidden model identification · Partially fixed probabilities · Decision complexity

The output distribution may be compatible with several hidden Markov models. Fixing some probabilities to known values can rule out rivals. How hard is it to decide whether any distinct rival remains?

## Formulation

The input is a finite hidden Markov model M with rational probabilities, an observation alphabet Σ with at least two symbols, and a binary mask on its initial distribution, transition matrix and emission matrix. A rival M′ uses the same labeled states and alphabet and agrees with M on each entry marked 1. Each entry marked 0 is its own real variable, subject to nonnegativity and stochastic normalization. A state emits before transitioning. Write U(M,μ) for the admissible rivals and P_M(w) for the prefix probability of w. The test accepts when every admissible rival with the same prefix probabilities has exactly the same numeric tables, using the supplied labels.

$$
\operatorname{MaskID}(M,\mu)\iff\forall M'\in\mathcal U(M,\mu),\;\bigl[(\forall w\in\Sigma^*\; P_M(w)=P_{M'}(w))\Rightarrow M'=M\bigr]
$$

Is this decision problem complete for the universal theory of the reals under polynomial-time many-one reductions? The state count, alphabet, rational target tables and mask are the input. Candidate rivals may have irrational entries.

## What the evidence establishes

- **Zubia & Jansen · 6 Oct 2026** · [Theorem 11 on p. 8 and Theorems 15 and 17, p. 10](<https://arxiv.org/pdf/2610.09104v1#page=10>) — Identifiability with a mask is coNP-hard and belongs to the universal theory of the reals. The stronger lower bound gives completeness when a parameter can be shared among entries.
- **Fatmi et al. · 11 Sept 2026** · [Definition 1 on p. 6 and Theorem 16, p. 11](<https://arxiv.org/pdf/2609.13401v1#page=11>) — With a fixed support graph, deciding whether some transition assignment makes two given initial distributions have the same output law is complete for the existential theory of the reals. Both distributions use the same perturbed chain.
- **Dörfler et al. · Dec 2024** · [Theorem 2, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2024/file/b588d9b67932b459ea66ff6e2804c6b3-Paper-Conference.pdf#page=6>) — Deciding whether a supplied covariance has a unique parameterization in a linear structural causal model is hard for the universal theory of the reals. The constraints concern an observed covariance and a causal graph.
- **Cole · 18 Jul 2019** · [Section 3, symbolic algebra method, pp. 9–10, p. 9](<https://link.springer.com/content/pdf/10.1007/s40300-019-00156-3.pdf#page=9>) — An exhaustive summary captures output-law equivalence. Derivative ranks help detect redundancy. Global identification can be tested by solving the full summary equations.

A uniqueness test that identifies models up to hidden-state relabeling uses a different acceptance condition.

## Source

Markel Zubia, Nils Jansen · [On the Computational Complexity of Hidden Markov Model Identification](<https://arxiv.org/pdf/2610.09104v1#page=15>) · arXiv 2610.09104v1 · Section 8, Open questions and future work. Problem 10 on p. 8 and Definition 16 on p. 10., p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-162) · [All questions](../../../README.md)
