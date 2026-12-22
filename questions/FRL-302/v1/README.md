# At which beliefs can a finite-block forgetting bound vanish?

FRL-302 · Revision 1 · Open question · Posed 10 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-302.html)

Partial observability › Belief filter stability · Finite hidden Markov models · Block contraction

A hidden Markov filter can forget a mistake in its starting belief. A positive certificate for the forgetting rate at one belief may become arbitrarily weak at nearby beliefs.

## Formulation

Fix a discrete-time hidden Markov model with finite state and observation spaces, transition matrix A and emission matrix H. Given the state X_t, the next state X_{t+1} and observation Z_{t+1} are conditionally independent with laws given by A and H, respectively. Fix an integer block length τ ≥ 1 and let ρ be the law of X₀. For each real test F of the terminal state X_τ and full observation block Z₁,…,Z_τ, require conditional mean zero given the block. Take the supremum, over tests with positive second moment, of the second moment of E[F | X₀] divided by that of F, both under ρ. This ratio equals exp(−τκ(ρ)), with value zero and κ(ρ)=∞ when there are no eligible tests. Limits range over all priors ρ′ in the simplex approaching ρ.

$$
\mathcal D_* = \{\rho : \liminf_{\rho'\to\rho}\kappa(\rho')=0\}
$$

What properties of A, H and the limiting belief characterize membership in this singular set, including when approaching beliefs have support strictly larger than the limit? For detectable models with positive emission probabilities and sufficiently long blocks, Lemmas 3.3 and 8.4 give a positive κ at every fixed prior. The question concerns the lower-semicontinuous envelope across priors. The ratio is the second-moment form of Definition 8.1 and the variance identity in Proposition 3.2.

## What the evidence establishes

- **Mehta · 10 Oct 2026** · [Lemma 8.4 and Theorem 8.6, pp. 26–27, p. 26](<https://arxiv.org/pdf/2610.15085v1#page=26>) — Lemma 8.4 proves continuity within each fixed-support stratum and positivity under the hypotheses of Lemma 3.3. Under Assumption 1 of equivalent initial priors, Theorem 8.6 gives convergence of the block-time beliefs to the singular set almost surely on the event that the sum of the successive rate constants κ is finite.
- **Mehta · 10 Oct 2026** · [Proposition 4.1, p. 17](<https://arxiv.org/pdf/2610.15085v1#page=17>) — For a positive emission matrix and sufficiently long block, zero dissipation forces the initial backward value to agree on the prior support with a function in the peripheral eigenspace of A. The terminal value must agree with the corresponding initial value along each specified reachable endpoint.
- **Douc et al. · 28 Mar 2007** · [Theorem 1, pp. 8–9, p. 8](<https://arxiv.org/pdf/math/0703836v1#page=8>) — Under local Doeblin and integrability conditions, actual discrete-time filters forget the initial distribution exponentially along observation paths in total variation.
- **Kim et al. · 8 Oct 2024** · [Propositions 6–7, p. 6](<https://arxiv.org/pdf/2405.01127v2#page=6>) — Shows positivity of a fixed-prior constant from ergodicity, observability or detectability in finite-state continuous time with white-noise observations, with a detectability converse for positivity at all eligible priors.

The singular set concerns a particular finite-block certificate. The actual long-run distance between two posteriors is a separate quantity.

## Source

Prashant G. Mehta · [Duality Theory for Filter Stability in Hidden Markov Models](<https://arxiv.org/pdf/2610.15085v1#page=28>) · arXiv 2610.15085v1 · Section 8.2, future-work item 2, p. 28.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-302) · [All questions](../../../README.md)
