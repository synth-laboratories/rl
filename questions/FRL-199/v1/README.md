# Can linear-time learning attain square-root regret with average rewards?

FRL-199 · Revision 1 · Open question · Posed 16 Apr 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-199.html)

Learning theory › Online average reward · Continuing linear MDP · Regret and arithmetic work

A learner can exploit linear features to avoid sweeping a large state space. The known implementation still revisits its growing history to plan, so computation rises much faster than the number of actions taken.

## Formulation

Consider a continuing MDP with any measurable state space, A actions and known features φ(s,a) in R^d with norm at most one. The deterministic reward is r(s,a)=φ(s,a)ᵀθ in [0,1], with known θ. The unknown kernel is P(ds′|s,a)=φ(s,a)ᵀμ(ds′). The source bounds the norms of θ and μ(S) by √d. Assume a constant J* and bounded bias v* solve J*+v*(s)=maxₐ{r(s,a)+Pv*(s,a)} at every state. The learner gets a bound B≥1 on the span of v*, knows T and δ, and acts for T steps on one trajectory from an arbitrary initial state. Let R_T be the sum of J*−r(sₜ,aₜ) over those steps. Let W_T count total arithmetic work and unit-cost calls to evaluate known features.

$$
R_T=\widetilde O(Bd^{3/2}\sqrt T)\ \text{with probability }1-\delta,\qquad W_T=O(T\,\operatorname{poly}(d,A,\log(1/\delta)))
$$

Can one algorithm satisfy both bounds for every MDP in this class and each confidence level δ in (0,1)? The authors ask for computation linear in T while retaining the regret guarantee of Theorem 3.6. Counting arithmetic operations and unit-cost feature calls, and taking the supplied span bound at least one, are editorial conventions.

## What the evidence establishes

- **Hong & Tewari · Jul 2025** · [Theorem 3.6 and §3.4, pp. 8–9, p. 8](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/hong25g/hong25g.pdf#page=8>) — Deviation-controlled value iteration obtains the square-root regret order. The published implementation has cubic total work in T and no state-count factor.
- **Wei et al. · Apr 2021** · [Theorem 5 and the opening of §4, p. 6](<https://proceedings.mlr.press/v130/wei21d/wei21d.pdf#page=6>) — OLSVI.FH avoids a sweep over the state space, with a regret bound of order T to the three-quarters power and superlinear work from re-evaluating earlier states.
- **Wei et al. · Apr 2021** · [Theorem 7, with Assumptions 3–5 on pp. 6–7, p. 8](<https://proceedings.mlr.press/v130/wei21d/wei21d.pdf#page=8>) — MDP-EXP2 obtains square-root expected regret under uniform mixing and persistent excitation. Those assumptions restrict trajectories and the feature directions they cover.

The benchmark uses a single online trajectory with a supplied span bound. Planning from a transition kernel changes the access model.

## Source

Kihyuk Hong, Ambuj Tewari · [A Computationally Efficient Algorithm for Infinite-Horizon Average-Reward Linear MDPs](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/hong25g/hong25g.pdf#page=9>) · ICML 2025 · PMLR 267 · §3.4, final paragraph, with Theorem 3.6 on p. 8, p. 9.

[Original formulation · April 2025 preprint, p. 12](<https://arxiv.org/pdf/2504.11997v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-199) · [All questions](../../../README.md)
