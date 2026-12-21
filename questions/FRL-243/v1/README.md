# Can one test whether every intervention target can matter in the same causal model?

FRL-243 · Revision 1 · Open question · Posed 10 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-243.html)

Exploration › Causal action selection · Partially known causal graph · Graph decision time

Different causal models can account for the same observed independences. Park and Lee ask for a fast test of whether one compatible model makes every target in a proposed intervention matter.

## Formulation

Given a valid partial ancestral graph P on observed variables V, a reward node Y, and a set X of other observed variables, let [P] be the class of maximal ancestral graphs represented by P. Allow hidden confounding and exclude selection bias. No observational distribution is fixed. An intervention sets X to constants x. Write μˢ(x) for its mean reward under structural causal model S. Call X definitely minimal if one S compatible with P satisfies the following condition. For every proper subset Z of X there is an assignment x such that μˢ(x) differs from μˢ(x restricted to Z). The assignment may depend on Z.

$$
\exists M\in[P]:\quad X\subseteq\operatorname{An}_{M_{\overline X}}(Y)\qquad\text{decidable in polynomial time}
$$

Can one decide this property in time polynomial in the size of the supplied graph? In the equivalent graph test, one represented graph M must have a directed path from each target to Y after edges with arrowheads into X are removed. All paths must occur in that same graph.

## What the evidence establishes

- **Park & Lee · 10 Nov 2026** · [Proposition 7, with Theorem 4 on p. 31, p. 38](<https://arxiv.org/pdf/2611.14066v1#page=38>) — For one maximal ancestral graph, directed reachability after intervening characterizes minimality. The partial-graph test is equivalent to finding one represented graph passing this test for the entire target set.
- **Park et al. · Dec 2025** · [Theorem 2, reassessed by Park and Lee 2026, Remark 2 on p. 39, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2025/file/8e7a9fa55aa7747061afb33b876396fa-Paper-Conference.pdf#page=6>) — The earlier paper claimed a criterion based on pairs of paths. The later paper gives a counterexample showing that the proposed condition is insufficient to ensure that all paths can occur in a single compatible graph.
- **Borboudakis & Tsamardinos · 27 Jun 2012** · [Section 4 and Algorithms 1–2 on p. 4, p. 5](<https://arxiv.org/pdf/1206.6390v1#page=5>) — An earlier search incorporates directed-path constraints into partial ancestral graphs. It can branch over exponentially many unresolved edge marks and does not give the requested polynomial-time test.
- **Wang et al. · Jul 2025** · [Theorems 2 and 3 and Algorithm 1 on p. 6, p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/wang25y/wang25y.pdf#page=7>) — Lists all graphs represented by a partial ancestral graph at polynomial cost per graph. The number of graphs examined before a valid witness or a negative decision can be exponential.

Allowing separate models for different subsets changes the minimality property. Testing whether an intervention can be reward-optimal also changes the question.

## Source

Min Woo Park, Sanghack Lee · [Generalizing Causal Decision-Making: Markov Equivalence, Transportability and Counterfactuals](<https://arxiv.org/pdf/2611.14066v1#page=39>) · arXiv 2611.14066v1 · Section 4.1.2, Remark 2, with Definition 17 and Proposition 7 on pp. 37–38, p. 39.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-243) · [All questions](../../../README.md)
