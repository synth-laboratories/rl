# What is the exact minimax dimension exponent of bandit convex optimization on the Euclidean ball?

FRL-604 · Revision 1 · Open question · Adapted from the formulation of 11 Jul 2016 · [FrontierRL](https://frontierrltheory.com/questions/frl-604.html)

Exploration › Bandit convex optimization · Unit Euclidean ball · Minimax dimension exponent

After two decades of steady reductions, 2026 breakthroughs narrowed minimax regret for adversarial and stochastic bandit convex optimization on the unit ball to between Ω̃(d^(5/4)√n) and Õ(d^(3/2)√n). What is the exact dimension exponent α⋆ in [5/4, 3/2]?

## Formulation

Fix dimension d≥2 and the unit Euclidean ball B₂ᵈ={x∈ℝᵈ:‖x‖₂≤1}. Let F_d be the class of convex 1-Lipschitz functions f:B₂ᵈ→[0,1]. Over n rounds, a randomized learner chooses Xₜ in B₂ᵈ using past actions and scalar bandit evaluations and observes only fₜ(Xₜ) (oblivious adversarial setting) or f(Xₜ)+ηₜ with i.i.d. N(0,1) noise (stochastic setting). Write R⋆_adv(d,n) and R⋆_sto(d,n) for the minimax expected regret.

$$
\widetilde{\Omega}\!\left(d^{5/4}\sqrt{n}\right)\le R^\star_{\mathrm{sto}}(d,n)\le R^\star_{\mathrm{adv}}(d,n)\le \widetilde{O}\!\left(d^{3/2}\sqrt{n}\right),\qquad \alpha^\star\in[5/4,3/2].
$$

Determine the exact minimax dimension exponent α⋆_adv := inf{positive α : R⋆_adv(d,n) = Õ(d^α √n) for all n ≥ poly(d)} (and analogously α⋆_sto), and in particular resolve whether α⋆ equals 3/2 as conjectured by Bubeck, Eldan and Lee or is strictly smaller than 3/2.

## What the evidence establishes

- **Bubeck et al. · 11 Jul 2016** · [Section 1.4, Conjecture 1, p. 5, p. 5](<https://arxiv.org/pdf/1607.03084v1#page=5>) — Conjectures that minimax regret for adversarial bandit convex optimization scales as Õ(d^(3/2)√n).
- **Rajaraman & Han · 24 Jul 2026** · [Theorem 1 and Abstract, pp. 1–3, p. 1](<https://arxiv.org/pdf/2607.18652v1#page=1>) — Proves the first super-linear dimension lower bound Ω̃(d^(5/4)√n) for both stochastic and adversarial bandit convex optimization via hidden-curvature constructions.
- **Bakhtiari et al. · 24 Nov 2026** · [Theorem 1, p. 2, and Section 6, Discussion, p. 15, p. 15](<https://arxiv.org/pdf/2611.33531v1#page=15>) — Achieves Õ(d^(3/2)√n) adversarial regret, matching Bubeck–Eldan–Lee's upper bound and leaving the [5/4, 3/2] dimension-exponent gap open.

The question concerns general convex 1-Lipschitz functions on B₂ᵈ without smoothness or strong convexity assumptions, in the large-horizon regime n ≥ poly(d). Special cases such as d=1 or quadratic/smooth functions are excluded.

## Source

Sébastien Bubeck, Ronen Eldan, Yin Tat Lee · [Kernel-based methods for bandit convex optimization](<https://arxiv.org/pdf/1607.03084v1#page=5>) · arXiv 1607.03084v1 · Section 1.4, Conjecture 1, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-604) · [All questions](../../../README.md)
