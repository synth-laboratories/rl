# What is the sharp action-count dependence in locally observable finite partial monitoring?

FRL-607 · Revision 1 · Open question · Adapted from the formulation of 12 Jul 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-607.html)

Exploration › Partial monitoring · Locally observable finite games · Action-count regret scaling

Every non-degenerate locally observable finite partial monitoring game with k actions and m outcomes has Θ(√n) horizon scaling, yet the best general upper bound scales as O(m k^(3/2) √(n log k)) against a lower bound of Ω(√(kn)). What is the sharp dependence on k?

## Formulation

Let G=(L,Φ) be a finite non-degenerate locally observable adversarial partial monitoring game with k actions, d outcomes (equivalently m outcomes), loss matrix L in [0,1]^(k×m), and feedback matrix Φ. Over n rounds an oblivious adversary chooses outcomes i₁,…,iₙ in [m], the learner chooses Aₜ in [k] and observes only Φ(Aₜ, iₜ), and incurs expected regret Rₙ(G) against the best fixed action.

$$
\Omega\!\left(\sqrt{kn}\right)\le \sup_{G\in\mathcal{G}_{\mathrm{loc}}(k,m)} R_n(G)\le O\!\left(m k^{3/2}\sqrt{n\log k}\right).
$$

Determine the tight minimax dependence on the action count k (and outcome count m) for locally observable finite adversarial partial monitoring games, in particular whether Õ(√(kn)) or Õ(k√n) is achievable uniformly over all locally observable games.

## What the evidence establishes

- **Lattimore & Szepesvári · Jun 2020** · [Theorem 3, p. 5, and Section 5, p. 15, p. 15](<https://arxiv.org/pdf/1907.05772v2#page=15>) — Proves O(m k^(3/2) √(n log k)) regret for all non-degenerate locally observable finite partial monitoring games via exploration by optimization, leaving the gap down to Ω(√(kn)) open.

The question concerns general finite locally observable partial monitoring games with arbitrary feedback structures (not merely full-information or bandit special cases) and worst-case dependence on k as well as n.

## Source

Tor Lattimore, Csaba Szepesvári · [Exploration by Optimisation in Partial Monitoring](<https://arxiv.org/pdf/1907.05772v2#page=15>) · arXiv 1907.05772v2 · Section 5, Discussion, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-607) · [All questions](../../../README.md)
