# Does Online Sabotaged Shortest Path admit a polynomial-time collapsed algorithm with low specialist regret?

FRL-833 · Revision 1 · Open question · Adapted from the formulation of Jun 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-833.html)

Optimization › Collapsed combinatorial sleeping experts · Adversarial edge sabotage in directed shortest-path online learning · Polynomial-time specialist regret and √K range-factor elimination

Without edge outages, combinatorial online learning maintains one weight per edge and achieves √(K T ln D) regret in polynomial time. Under adversarial edge sabotage, running Specialist Hedge over all D source–sink paths achieves K √(T ln D) specialist regret but requires exponential O(D) time and space per round—leaving both collapsed polynomial-time algorithms and the √K range-factor improvement open.

## Formulation

Let G = (V, E) be a directed graph with source s, sink t, maximum path length K, and D source–sink paths. In each round τ = 1, ..., T, an adversary reveals the subset A_τ ⊆ E of awake (non-sabotaged) edges; the learner chooses a possibly randomized s–t path P_τ in (V, A_τ) (ignoring disconnected rounds); the adversary reveals full-information edge losses ℓ_τ in [0, 1]^{A_τ} and the learner suffers P_τ · ℓ_τ. A reference path P is awake at round τ iff P ⊆ A_τ, and specialist regret is Regret_T(P) = E[∑_{τ ≤ T : P ⊆ A_τ} (P_τ · ℓ_τ − P · ℓ_τ)].

$$
\mathrm{Regret}_T(P):=\mathbb{E}\Biggl[\sum_{\tau\le T:\,P\subseteq A_\tau}(P_\tau\cdot\ell_\tau-P\cdot\ell_\tau)\Biggr]\le\widetilde{O}\bigl(K\sqrt{T\ln D}\bigr)\text{ or }\widetilde{O}\bigl(\sqrt{K T\ln D}\bigr)\text{ in }\mathrm{poly}(|V|,|E|)\text{ time}.
$$

Does there exist a collapsed poly(|V|, |E|)-time-per-round algorithm for Online Sabotaged Shortest Path under adversarial edge availability that guarantees specialist regret Õ(K √(T ln D))—or even the range-optimal Õ(√(K T ln D))—simultaneously for every s–t path P, or does adversarial sabotage impose a computational hardness barrier even for specialist regret?

## What the evidence establishes

- **Audibert et al. · 29 Mar 2013** · [Theorem 4 and Section 3, pp. 11–13, p. 12](<https://arxiv.org/pdf/1204.4710v2#page=12>) — Establishes collapsed polynomial-time mirror-descent bounds in unsabotaged online combinatorial optimization that eliminate the spurious √K range factor on path-like structures.
- **Koolen et al. · Jun 2015** · [Figure 1, Eq. (1), p. 2, and Discussion, p. 3, p. 3](<https://proceedings.mlr.press/v40/Koolen15b.pdf#page=3>) — Reduces Online Sabotaged Shortest Path to Specialist Hedge with K √(T ln D) regret in O(D) per-round time and space, and explicitly poses both collapsed poly(|V|, |E|)-time algorithms and improving the range factor from K to √K as open.
- **Nguyen & Mehta · May 2024** · [Theorems 2 and 7, pp. 4–6, p. 4](<https://proceedings.mlr.press/v238/nguyen24d/nguyen24d.pdf#page=4>) — Refines per-action specialist regret bounds for unstructured sleeping experts and bandits using exponential weights and Tsallis-entropy FTRL, still scaling explicitly with the number of actions rather than collapsing over graph edges.
- **Orabona · 21 Jun 2026** · [Section 12.2, Algorithm 12.2, pp. 213–215, and Section 13.8, pp. 234–236, p. 214](<https://arxiv.org/pdf/1912.13213v10#page=214>) — Provides black-box OLO and parameter-free coin-betting reductions for unstructured sleeping experts maintaining one coordinate per specialist, illustrating why naive reductions cannot collapse exponentially many paths.

Exponential-time O(D) specialist algorithms, polynomial-time algorithms restricted to i.i.d. stochastic edge sabotage, unsabotaged combinatorial mirror descent, and computational hardness results for the stronger ranking-based policy regret do not settle collapsed polynomial-time specialist regret under adversarial sabotage.

## Source

Wouter M. Koolen, Manfred K. Warmuth, Dmitry Adamskiy · [Open Problem: Online Sabotaged Shortest Path](<https://proceedings.mlr.press/v40/Koolen15b.pdf#page=3>) · COLT 2015 · PMLR 40 · Figure 1 and Eq. (1), p. 2, and Discussion, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-833) · [All questions](../../../README.md)
