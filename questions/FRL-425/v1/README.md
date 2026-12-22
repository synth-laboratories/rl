# Can one spectral gap certify all transition frequencies without a mixing assumption?

FRL-425 · Revision 1 · Open question · Posed 12 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-425.html)

Markov chains › Trajectory concentration · Irreducible Markov chain · Transition-pair total variation

A transition may appear often enough to estimate accurately even when the chain never mixes in the usual sense. Can the entire table of transition frequencies be estimated with a sample guarantee that reflects both their sparsity and the chain’s nonreversible spectral gap?

## Formulation

Observe n transitions X₁,…,Xₙ₊₁ of any finite irreducible Markov chain P on d≥2 states, where the stationary distribution π is unknown and the initial distribution is ν. Neither reversibility nor aperiodicity is required. Define Qᵢⱼ=πᵢPᵢⱼ and Rₙ(i,j) as the number of observed i-to-j transitions divided by n. The error is ||Rₙ−Q||₁=Σᵢⱼ|Rₙ(i,j)−Qᵢⱼ|. Let η=inf_{πf=0,f≠0}||(I−P)f||₂,π/||f||₂,π be the iterated Poincaré gap, with the π-weighted Euclidean norm. Write S(Q)=(Σᵢⱼ√Qᵢⱼ)² and B=||ν/π||₂,π. For any ε in (0,2) and δ in (0,1), seek one universal constant C such that the displayed sample threshold ensures error at most ε with probability at least 1−δ.

$$
n\ge\frac{C}{\eta\varepsilon^2}\max\{S(Q),\log(B/\delta)\}\quad\Longrightarrow\quad\Pr_\nu(\|R_n-Q\|_1>\varepsilon)\le\delta
$$

The authors explicitly ask for an IP-gap-dependent matrix-level probability bound analogous to Theorem 3.3 of Wolfer and Kontorovich. The display makes that analogy concrete by substituting inverse IP gap for mixing time while retaining the complexity and initialization terms of the cited theorem. It is an editorial formulation of the requested analogue, and ε is the entrywise L¹ tolerance (twice total variation between the two probability tables).

## What the evidence establishes

- **Wolfer & Kontorovich · 13 Aug 2020** · [Theorem 3.3, and proof in Section 6.2 (p.10), p. 5](<https://arxiv.org/pdf/1809.05014v6#page=5>) — The empirical transition-pair distribution satisfies the analogous sample guarantee with mixing time in place of 1/η for ergodic chains. The size of Q enters through S(Q).
- **Huang & Li · 5 Aug 2026** · [Theorem 2.1(2), p. 4](<https://arxiv.org/pdf/2408.05963v4#page=4>) — Each empirical transition frequency separately has a Bernstein-type high-probability bound involving the IP gap and initial maximum likelihood ratio, including for periodic chains.
- **Huang & Li · 5 Aug 2026** · [Theorem 2.1(3), p. 5](<https://arxiv.org/pdf/2408.05963v4#page=5>) — For stationary starts the expected squared Frobenius error of the entire table has inverse-linear sample dependence and inverse-IP-gap dependence without an explicit dimension factor. For other starts the bound includes the maximum likelihood ratio of the initial law to stationarity.

The table Q is the stationary joint law of consecutive states. Confidence bounds on the normalized transition rows P or on an adaptively changing policy require different information.

## Source

De Huang, Xiangyuan Li · [Non-asymptotic Estimates for Markov Transition Matrices via Spectral Gap Methods](<https://arxiv.org/pdf/2408.05963v4#page=7>) · arXiv 2408.05963v4 · Section 2.4, discussion after Equation (2.5), pp. 7–8, p. 7.

[Original formulation · 2025 preprint, p. 7](<https://arxiv.org/pdf/2408.05963v2#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-425) · [All questions](../../../README.md)
