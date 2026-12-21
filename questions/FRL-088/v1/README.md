# Can a learner exploit Euclidean separation of beliefs about hidden states?

FRL-088 · Revision 1 · Open question · Posed Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-088.html)

Partial observability › Observable POMDP learning · Euclidean belief separation · End-to-end learning time

Sensors can separate hidden-state beliefs well in Euclidean distance. This suffices for quasipolynomial-time planning with a known model. Can a learner get the same type of guarantee when it has only its own experience?

## Formulation

Consider an unknown episodic POMDP with H steps, S hidden states, A actions and O observations. Kernels may depend on the stage and every episode starts from the same unknown initial law. The first decision precedes the first observation and reward. Later rewards are unknown deterministic functions of the observations with values in [0,1]. The learner interacts through full episodes, seeing observations and rewards while the underlying states remain hidden. At every observed stage h, the emission matrix Oₕ sends a hidden-state belief b to the induced observation distribution. Assume ‖Oₕ(b−b′)‖₂ ≥ γ‖b−b′‖₂ for every pair of beliefs b and b′, with γ above zero.

$$
\mathrm{Time}\le(HSAO/\varepsilon)^{\operatorname{polylog}(HSAO/\varepsilon)}\operatorname{poly}(\log(1/\delta))
$$

For each fixed γ, can an algorithm return a policy within ε of the best full-history policy with probability at least 1−δ in the displayed end-to-end time? Count interaction, estimation and policy construction. The quasipolynomial target uses the benchmark of the authors’ ℓ₁ result.

## What the evidence establishes

- **Dobson et al. · 6 Nov 2026** · [Theorems 1 and 5, pp. 4 and 13, and Appendix C, p. 4](<https://arxiv.org/pdf/2611.09778v1#page=4>) — Euclidean separation implies the existence of a one-observation decoder that is correct with probability at least γ²/6 for each state. The known-model planner runs in quasipolynomial time, and Appendix C shows slow filter forgetting is possible under the same sensor condition.
- **Golowich et al. · Nov 2022** · [Theorem 3.1, p. 5](<https://papers.nips.cc/paper_files/paper/2022/file/099607cd970f4e1ac2fdd30624dffff8-Paper-Conference.pdf#page=5>) — BaSeCAMP learns with quasipolynomial episode and runtime bounds under total-variation separation of beliefs, without a separate optimization oracle.
- **Jin et al. · Dec 2020** · [Theorems 3–4, pp. 6–7, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2020/file/d783823cc6284b929c2cd8df2167d212-Paper.pdf#page=6>) — A minimum singular-value assumption gives polynomial episode complexity. The separate polynomial-time result uses a deterministic initial state and deterministic transitions along with separation of observation laws for distinct states.

Supplying the dynamics and reward laws gives the learner a planning problem in a known model.

## Source

Noah Golowich, Ankur Moitra, Dhruv Rohatgi · [Learning in Observable POMDPs, without Computationally Intractable Oracles](<https://papers.nips.cc/paper_files/paper/2022/file/099607cd970f4e1ac2fdd30624dffff8-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 6, second open question, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-088) · [All questions](../../../README.md)
