# Can the fastest walk mix with just one logarithmic factor?

FRL-065 · Revision 1 · Open question · Posed 30 Jan 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-065.html)

Markov chains › Mixing and expansion · Reversible graph walks · Uniform mixing time

Suppose every small set has many neighbors outside it. Can an explorer choose fixed movement probabilities so that every vertex becomes nearly equally likely in one logarithmic factor less time?

## Formulation

Take a finite connected simple undirected graph G on n ≥ 2 vertices. Let Ψ*(G) be the minimum of |∂S|/|S| over nonempty sets S of at most n/2 vertices, with ∂S the outside neighbors of S. Choose one discrete-time kernel P supported on the graph edges and self-loops, reversible with respect to the uniform law, with holding probability at least one half at each vertex. Let τ(P) be the first integer time t at which |n Pᵗ(x,y) − 1| is at most 1/4 simultaneously for every start x and destination y. Write τ*(G) for the infimum of τ(P) over these kernels.

$$
\tau^*(G)\le C\,\Psi^*(G)^{-2}\log n
$$

Does one universal constant C work for every connected graph? The target concerns elapsed steps to reach a relative error bound at every vertex from the worst start.

## What the evidence establishes

- **Olesker-Taylor & Zanetti · 30 Jan 2024** · [Theorem A and the mixing comparison on p. 3, p. 6](<https://wrap.warwick.ac.uk/id/eprint/181763/7/s00440-023-01257-x.pdf#page=6>) — Vertex expansion gives a universal upper bound with the square of log n, and a universal lower bound proportional to the reciprocal of vertex expansion.
- **Kwok et al. · 19 Sept 2022** · [Theorem 1.4, p. 4](<https://arxiv.org/pdf/2203.06168v4#page=4>) — The improved gap guarantee gives a mixing bound with the product of log n and log(2 + Δ), where Δ is the maximum degree. On bounded-degree graphs this gives a single log n.
- **Kwok et al. · 19 Sept 2022** · [Theorem 8.2, continuing on p. 51, p. 50](<https://arxiv.org/pdf/2203.06168v4#page=50>) — Graphs of constant vertex expansion can have an optimal gap of order only the reciprocal of the logarithm of the maximum degree. This limits approaches based on a degree-independent gap.

Allowing the kernel to change with time, or allowing its stationary law to depart from uniformity, changes the class of explorers.

## Source

Sam Olesker-Taylor, Luca Zanetti · [Geometric bounds on the fastest mixing Markov chain](<https://wrap.warwick.ac.uk/id/eprint/181763/7/s00440-023-01257-x.pdf#page=43>) · Probability Theory and Related Fields 188 · Section 6, first open problem, p. 43.

[Earlier spectral-gap question · November 2021 preprint, p. 5](<https://arxiv.org/pdf/2111.05816v1#page=5>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-065) · [All questions](../../../README.md)
