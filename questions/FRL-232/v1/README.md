# Can a finite partition of beliefs guide near-optimal long-run control?

FRL-232 · Revision 1 · Open question · Posed 6 Apr 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-232.html)

Partial observability › Belief memory · Known finite POMDP · Long-run value gap

A finite controller might store a cell of the belief space and update that cell after each signal. Can this memory architecture achieve nearly the best long-run reward in every partially observed system?

## Formulation

Take a known finite POMDP with a joint next-state and signal law given each state and action, rewards in [0,1], and an initial belief b. The controller knows its past actions and receives model signals without a separate reward readout. A strategy’s value is the expectation of the limit inferior of its running average actual reward. Let v*(b) be the supremum over deterministic history-dependent strategies. A controller stores one cell of a finite partition of the beliefs reachable from b under its own policy. Each cell fixes its action. After any signal of positive conditional probability, the current cell and signal must determine the cell of the exact Bayesian posterior.

$$
\forall\varepsilon>0\ \exists(q,a,u):\ V_b(q,a,u)\ge v^*(b)-\varepsilon,\quad q(b_{t+1})=u(q(b_t),o_t)
$$

Can such a controller always approach the full-history value? The exact update on every positive-probability history is an operational reading of Remark 4.7. The partition, action choice and update may depend on the model, b and ε.

## What the evidence establishes

- **Chatterjee et al. · 6 Apr 2021** · [Theorem 2.9 and Proposition 2.12, p. 4](<https://raw.githubusercontent.com/saona-raimundo/saona-raimundo.github.io/7310ef5cabdf7324d9d3d6c418916c77d6562763/publications/chatterjee2021FiniteMemoryStrategiesPOMDPs.pdf#page=4>) — Some finite-state controller always approaches the value. A controller that remembers only a fixed number of recent steps can have a gap that persists at every window length.
- **Demirci et al. · 30 Jul 2024** · [Theorem 3.5 with Theorem 3.4 on p. 16, p. 17](<https://arxiv.org/pdf/2312.14111v3#page=17>) — Under regularity conditions, Theorem 3.4 transfers near-optimal discounted policies to average cost. Theorem 3.5 bounds discounted error for a policy that acts on a quantization of the computed belief.
- **Kutay et al. · 2 Nov 2026** · [Theorem 1 and Theorem 2 on p. 7, p. 4](<https://arxiv.org/pdf/2611.03414v1#page=4>) — For discounted objectives, decision witnesses quantify the cost of finite memory. The separately analyzed predictive update reprojects a representative belief.
- **Asadi et al. · 7 Sept 2026** · [Theorem 3.3, p. 8](<https://arxiv.org/pdf/2609.01099v2#page=8>) — Average values can be approximated in exponential time for revealing POMDPs. That model provides opportunities to learn the exact hidden state, and the theorem uses the limit inferior of expected averages.

A controller that computes the exact belief externally before looking up its cell has access to additional memory.

## Source

Krishnendu Chatterjee, Raimundo Saona, Bruno Ziliotto · [Finite-Memory Strategies in POMDPs with Long-Run Average Objectives](<https://raw.githubusercontent.com/saona-raimundo/saona-raimundo.github.io/7310ef5cabdf7324d9d3d6c418916c77d6562763/publications/chatterjee2021FiniteMemoryStrategiesPOMDPs.pdf#page=11>) · Mathematics of Operations Research 47(1), online 2021 · Remark 4.7, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-232) · [All questions](../../../README.md)
