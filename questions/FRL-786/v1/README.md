# Can repeating-subMDP hierarchies achieve sub-exponential stochastic exit-profile complexity and online equivalence-class discovery while preserving M√K regret?

FRL-786 · Revision 1 · Open question · Adapted from the formulation of Dec 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-786.html)

Planning › Stochastic exit-profile complexity and online repeating-subMDP discovery · Episodic hierarchical MDPs partitioned into K repeating subMDP equivalence classes · Polynomial stochastic exit-profile count X and online discovery preserving M√K regret

When an episodic MDP decomposes into repeating subMDPs across K known equivalence classes of internal size M, Posterior Sampling for HRL with Planning with Exit Profiles (PSHRL + PEP) improves Bayesian regret from |S| to M√K, but requires (H/ε)^(|E_i|) exit profiles—exponential in exit count |E_i|—under stochastic exiting and assumes known equivalence classes. Sub-exponential stochastic exit-profile planning and online structure discovery remain open.

## Formulation

Consider an episodic horizon-H MDP partitioned into repeating subMDPs belonging to K equivalence classes, each with at most M internal states and exit boundary E_i (total exits E = ⋃_i E_i). Given the known partition and equivalence mapping, PSHRL + PEP achieves Bayesian regret Δ |E| T + Õ(H^(3/2) M √(K |A| T)) with per-episode planning cost O(X (M^2 K |A| + |E|^2) M), where X = max_k |J̃_k| is the number of exit profiles per class and Δ is the exit-profile suboptimality. Deterministic exiting requires only X = |E_i| for Δ = 0 (Proposition 3), whereas stochastic exiting currently requires an ε-cover of size X = (H/ε)^(|E_i|) (Proposition 2).

$$
\mathrm{BayesRegret}(T)\le\Delta|E|T+\widetilde{O}\bigl(H^{3/2}M\sqrt{K|A|T}\bigr),\qquad X=\mathrm{poly}(|E_i|,H,\log T)\ll(H/\Delta)^{|E_i|}.
$$

First, under stochastic exiting, can adaptive or anytime exit-profile generation achieve Δ = O(T^(−1/2)) with X = poly(|E_i|, H, log T) exit profiles rather than (H/Δ)^(|E_i|), or is exponential dependence on |E_i| unavoidable? Second, without a known partition or equivalence mapping, can an online learner discover approximate repeating-subMDP equivalence classes (K, M) while preserving Õ(poly(H) M √(K |A| T)) ≪ Õ(poly(H) |S| √(|A| T)) regret?

## What the evidence establishes

- **Wen et al. · Dec 2020** · [Theorem 1, p. 5, Propositions 1–3 and Table 1, pp. 7–8, and Sections 7–8, pp. 8–9, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2020/file/4a5cfa9281924139db466a8a19291aff-Paper.pdf#page=8>) — Formalizes repeating subMDPs and exit-profile planning, proves the M√K-versus-|S| Bayesian regret speedup and the (H/ε)^(|E_i|) stochastic exit-profile barrier, and poses anytime exit-profile construction, approximate equivalence, and online structure discovery.
- **Robert et al. · Dec 2023** · [Theorem 3.1, p. 6, and Section 6, p. 10, p. 10](<https://proceedings.neurips.cc/paper_files/paper/2023/file/c5ed2c8acda8c3716b1b6f9c6c713aaa-Paper-Conference.pdf#page=10>) — Proves PAC sample-complexity speedups for goal-conditioned hierarchies with fixed subgoal structures without solving online repeating-subMDP equivalence discovery or stochastic exit-profile complexity.
- **Rezaei-Shoshtari et al. · 15 Sept 2022** · [Section 4, p. 4, p. 4](<https://arxiv.org/pdf/2209.07364v1#page=4>) — Studies global continuous MDP homomorphisms without online discovery of local repeating-subMDP partitions coupled with boundary exit-profile stitching.

Deterministic-exiting or single-exit (|E_i| = 1) landmark-option results, fixed-subgoal goal-conditioned hierarchies, or global state-abstraction learners without local repeating-subMDP boundary stitching do not settle stochastic exit-profile complexity or online repeating-subMDP discovery.

## Source

Zheng Wen, Doina Precup, Morteza Ibrahimi, André Barreto, Benjamin Van Roy, Satinder Singh · [On Efficiency in Hierarchical Reinforcement Learning](<https://proceedings.neurips.cc/paper_files/paper/2020/file/4a5cfa9281924139db466a8a19291aff-Paper.pdf#page=8>) · NeurIPS 2020 · Section 4.3, Theorem 1, p. 5, Sections 5.2–6, Propositions 1–3 and Table 1, pp. 7–8, and Sections 7–8, pp. 8–9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-786) · [All questions](../../../README.md)
