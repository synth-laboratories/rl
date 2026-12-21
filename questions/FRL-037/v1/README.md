# Can a planner handle randomness with just a few actions?

FRL-037 · Revision 1 · Open question · Posed 3 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-037.html)

Planning › Local simulation · Linear optimal action values · Queries per decision

A planner can simulate a move again at any state it has already seen. If the best action values are linear in known features, can a small action menu keep planning affordable when a move has several possible outcomes?

## Formulation

Fix an action count A ≥ 2. A finite, layered Markov decision process has horizon H, rewards in [0,1] and possibly stochastic rewards and transitions. All optimal action values are inner products of known d-dimensional features of norm at most one with a common unknown vector of norm at most B. The planner sees the features for every action at each state it encounters. It can sample a reward and successor at any such state.

$$
C^*_{\mathrm{local}}(d,H,A,B,\delta)\le \mathrm{poly}_A(d,H,B,1/\delta)
$$

Is this bound possible for every fixed A? Minimize the worst expected number of simulator calls per decision over planners whose induced policy earns expected return within δ of optimal from every start. The polynomial may depend on A and must be independent of the state count.

## What the evidence establishes

- **Weisz et al. · Mar 2022** · [Theorems 1.1 and 1.2, p. 3](<https://proceedings.mlr.press/v167/weisz22a/weisz22a.pdf#page=3>) — With a fixed number of actions, deterministic transitions suffice for a polynomial query bound. The exponential lower bound permits a growing number of actions.
- **Weisz et al. · Mar 2022** · [Section 2, remaining stochastic case, p. 5](<https://proceedings.mlr.press/v167/weisz22a/weisz22a.pdf#page=5>) — The authors single out stochastic transitions and rewards under linear optimal action values. Their general stochastic upper bound uses different features.
- **Li et al. · 18 Oct 2021** · [Theorem 1, p. 9](<https://arxiv.org/pdf/2105.08024v2#page=9>) — The number of episodes required by the limited-revisiting guarantee depends on the inverse gap between optimal and inferior actions.
- **Weisz · 5 Feb 2024** · [Chapter 1, printed p. 14, open problem, p. 34](<https://discovery.ucl.ac.uk/id/eprint/10186627/8/Weisz_10186627_Thesis_id_removed.pdf#page=34>) — Weisz restates the question in terms of the minimax query cost at constant action count, separating it from computational hardness.

There is no prescribed positive action gap, coverage bound or assumption of linear values for every policy. A lower bound on computation alone would leave the number of samples unresolved.

## Source

Gellért Weisz, Philip Amortila, Barnabás Janzer, Yasin Abbasi-Yadkori, Nan Jiang, Csaba Szepesvári · [On Query-efficient Planning in MDPs under Linear Realizability of the Optimal State-value Function](<https://arxiv.org/pdf/2102.02049v1#page=13>) · arXiv 2102.02049v1 · Conclusion, final question, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-037) · [All questions](../../../README.md)
