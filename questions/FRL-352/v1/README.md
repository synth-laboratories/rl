# Can Bernoulli combinatorial exploration efficiently compute its information bottleneck?

FRL-352 · Revision 1 · Open question · Posed 7 Nov 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-352.html)

Exploration › Combinatorial pure exploration · Bernoulli semi-bandits · Oracle complexity

Identifying the best combination of arms requires deciding which alternative reward models are hardest to distinguish. Efficiently computing that comparison is possible with Gaussian observations. Does it remain possible when every observation is binary?

## Formulation

Consider independent Bernoulli base arms with means μ in (0,1)ᴷ and a family X⊆{0,1}ᴷ of at least two inclusion-wise maximal selection vectors (no chosen set strictly contains another). Every base arm appears in some x∈X. Each round observes rewards of all selected coordinates, with expected action reward ⟨x,μ⟩. Let x* be the unique maximizer at μ, Δ its gap to the next best x, and Alt(μ) consist of mean vectors in (0,1)ᴷ with a different unique maximizer. Fix rational μ and a strictly positive rational allocation ω∈conv(X). Write kl(u,v) for Bernoulli relative entropy. Access X through an oracle returning argmax over x∈X of ⟨x,c⟩ for any rational cost vector c.

$$
F_\mu(\omega)=\inf_{\lambda\in\mathrm{Alt}(\mu)}\sum_{i=1}^K\omega_i\mathrm{kl}(\mu_i,\lambda_i),\quad F_\mu(\omega)\le\widehat F\le(1+\varepsilon)F_\mu(\omega)
$$

For each such instance and ε,η in (0,1), can an algorithm return the displayed relative approximation with probability at least 1−η? An editorial oracle-complexity standard motivated by the Gaussian theorem requires work outside the oracle and oracle calls bounded by a polynomial in K, ε⁻¹, log(1/η), inverse minimum allocation, inverse reward gap, inverse minimum distance of μ to 0 or 1 and input bit length. The family of actions may be exponentially large.

## What the evidence establishes

- **Jourdan et al. · Mar 2021** · [Section 2.2, Theorem 1, p. 5](<https://proceedings.mlr.press/v132/jourdan21a/jourdan21a.pdf#page=5>) — The optimal asymptotic sample allocation is described by a maximin sum of componentwise relative entropies for independent exponential-family observations.
- **Jourdan et al. · Mar 2021** · [Section 3.2, p. 6 and Section 3.3, p. 7, p. 7](<https://proceedings.mlr.press/v132/jourdan21a/jourdan21a.pdf#page=7>) — CombGame formulates the allocation as a game and invokes a best-response oracle that minimizes a weighted divergence over alternatives. Efficient implementation of that oracle is left as a separate computational question.
- **Tzeng et al. · Dec 2023** · [Theorem 3, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2023/file/3ae8a7d6fc6d0d45e7c1ad9d4b063a01-Paper-Conference.pdf#page=6>) — For unit-variance Gaussian observations and the linear-maximization oracle of Assumption 1, a randomized relative approximation uses a polynomial number of oracle calls in problem dimension, conditioning, accuracy and confidence parameters.
- **Tzeng et al. · Dec 2023** · [Theorem 4, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2023/file/3ae8a7d6fc6d0d45e7c1ad9d4b063a01-Paper-Conference.pdf#page=9>) — Using this Gaussian approximation within Perturbed Frank-Wolfe Sampling yields asymptotically optimal fixed-confidence sample complexity with polynomial expected oracle effort.

The question uses independent Bernoulli observations from each selected coordinate, inclusion-wise maximal feasible actions and a linear maximization oracle.

## Source

Ruo-Chun Tzeng · [Efficient Learning in Graphs and in Combinatorial Multi-Armed Bandits](<https://www.diva-portal.org/smash/get/diva2%3A1911388/FULLTEXT01.pdf#page=50>) · KTH doctoral thesis 2024 · Section 5.2, Closing the Computational-Statistical Gap in Best Arm Identification for Combinatorial Semi-Bandits, printed p. 38, p. 50.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-352) · [All questions](../../../README.md)
