# Can observation-predictive transition world models ever achieve strictly lower worst-case regret than Value-Targeted Regression over general realizable transition classes?

FRL-773 · Revision 1 · Conjecture · Adapted from the formulation of 1 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-773.html)

Learning theory › Observation-predictive MLE versus Value-Targeted Regression · Online episodic model-based RL over general realizable transition families P · Worst-case minimax regret separation between observation-predictive MLE and scalar VTR

Value-Targeted Regression (VTR) fits transition models solely by regressing scalar next-state value predictions, discarding all observation information orthogonal to the value function, yet matches the minimax regret rate of observation-predictive models in linear mixture MDPs. Ayoub, Jia, Szepesvári, Wang, and Yang conjectured that predicting raw future observations offers no worst-case regret advantage over VTR in general.

## Formulation

Consider an episodic horizon-H MDP whose unknown transition kernel P* lies in a known realizable family P, with value-target class V = {V*_{P'} : P' in P} and regression class F = {(s, a, v) ↦ ∫ P(ds' | s, a) v(s') : P in P}. UCRL-VTR estimates P purely via scalar value-targeted regression onto V_{k,h+1}(s'_{k,h}), attaining regret Õ(√(dim_E(F) β_K K H)), which specializes to minimax-optimal Õ(d H √K) with Bernstein weighting in d-dimensional linear mixture MDPs.

$$
\inf_{\mathcal{A}_{\mathrm{VTR}}}\sup_{P^*\in\mathcal{P}}\mathbb{E}[\mathrm{Reg}_K(\mathcal{A}_{\mathrm{VTR}},P^*)]\ \text{vs.}\ \inf_{\mathcal{A}_{\mathrm{MLE}}}\sup_{P^*\in\mathcal{P}}\mathbb{E}[\mathrm{Reg}_K(\mathcal{A}_{\mathrm{MLE}},P^*)].
$$

Prove or refute the conjecture that observation-predictive transition estimation (such as Optimistic MLE or full density estimation) never achieves a strictly smaller worst-case minimax regret than Value-Targeted Regression over general realizable transition classes P (up to polylog(K, H) factors)—or exhibit a natural realizable class P (such as factored, low-rank, or block MDPs) where full next-state observation supervision provably beats every scalar-value-targeted learner.

## What the evidence establishes

- **Ayoub et al. · 1 Jun 2020** · [Section 4, Theorem 1, Theorem 3, and Conjecture, pp. 8–9, p. 9](<https://arxiv.org/pdf/2006.01107v1#page=9>) — Introduces UCRL-VTR with Eluder-dimension regret bounds and explicitly conjectures that fitting transition models to predict future observations yields no worst-case regret improvement over VTR.
- **Zhou & Gu · 23 May 2022** · [Theorem 4.1, p. 7, p. 7](<https://arxiv.org/pdf/2205.11507v1#page=7>) — Proves variance-aware VTR achieves minimax-optimal horizon-free regret in linear mixture MDPs, confirming the conjecture in the linear-mixture special case while leaving general transition classes open.
- **Liu et al. · 23 Nov 2022** · [Section 1, Challenge 2, p. 5, and Section 4, p. 5](<https://arxiv.org/pdf/2209.14997v3#page=5>) — Shows observation-level Optimistic MLE achieves polynomial regret across low-rank MDPs, PSRs, and factored MDPs where scalar VTR Eluder dimensions can be exponentially large.
- **Sun et al. · 30 May 2019** · [Theorem 8, p. 11, p. 11](<https://arxiv.org/pdf/1811.08540v3#page=11>) — Proves an exponential separation between model-based witness-rank learners and scalar Q*-realizable model-free learners on factored MDPs, pointing to factored classes as candidate separation tests.

Confirming VTR optimality in linear mixture MDPs alone, showing empirical differences without minimax lower bounds, or comparing VTR against model-free value iteration rather than observation-predictive MLE does not settle the general conjecture over arbitrary realizable families P.

## Source

Alex Ayoub, Zeyu Jia, Csaba Szepesvári, Mengdi Wang, Lin F. Yang · [Model-Based Reinforcement Learning with Value-Targeted Regression](<https://arxiv.org/pdf/2006.01107v1#page=9>) · ICML 2020 · arXiv 2006.01107v1 · Section 4, Theorems 1 and 3 and Conjecture, pp. 8–9, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-773) · [All questions](../../../README.md)
