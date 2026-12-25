# What is the minimax adaptive curriculum complexity and finite-sample REINFORCE/GRPO complexity for compositional RLVR under general verifiers and shared representations?

FRL-753 · Revision 1 · Open question · Adapted from the formulation of 17 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-753.html)

Optimization › Minimax curriculum and sample complexity of compositional RLVR · Compositional verifiable-reward RL under general verifiers and shared policies · Minimax adaptive curriculum time and finite-sample REINFORCE/GRPO complexity

In compositional Reinforcement Learning with Verifiable Rewards, outcome statistics fail to predict learning speed, while population policy-gradient flow on factorized equality tasks has exact minimax adaptive curriculum time Θ(d^k). Proving matching minimax lower bounds for general cancelling verifiers, shared neural representations, and finite-sample stochastic REINFORCE/GRPO remains open.

## Formulation

Consider compositional RLVR over a task family T combining r primitives (each choosing among d candidates), where an order-h task uses a general binary or partial-credit verifier v_τ : {0, 1}^h → [0, 1] with effective leap order k_eff. Under adaptive unit-mass curriculum schedules u(t) in Δ(T), population policy-gradient flow attains minimax time Θ(d^k) for symmetric equality tasks in a factorized tabular selector model and upper bounds via k_eff under a no-cancellation condition.

$$
\inf_{u(\cdot)\in\mathcal{U}_{\mathrm{adapt}}} T_{\mathrm{PG}}\bigl(\mathcal{T},\{v_{\tau}\},u\bigr)=\Theta\bigl(d^{k_{\mathrm{eff}}^*(\mathcal{T},\{v_{\tau}\})}\bigr),\qquad N_{\mathrm{RLVR}}(\varepsilon,\delta;\mathcal{T},d,k_{\mathrm{eff}}).
$$

First, what is the matching minimax lower bound on adaptive curriculum learning time for general (possibly non-monotone or signal-cancelling) verifiers {v_τ} without the no-cancellation assumption? Second, how does the minimax topology characterization extend from factorized tabular selectors to shared neural or Transformer representations π_θ? Third, what is the sharp finite-sample complexity of stochastic finite-batch REINFORCE and GRPO as a function of d and k_eff?

## What the evidence establishes

- **Abbe et al. · 31 Aug 2023** · [Conjecture 1, p. 6, and Theorems 1–2, pp. 11–13, p. 6](<https://arxiv.org/pdf/2302.11055v2#page=6>) — Establishes supervised leap complexity and saddle-to-saddle SGD scaling for hierarchical Boolean targets without terminal-reward RLVR credit assignment or adaptive curriculum schedules.
- **Barzilai et al. · 8 Feb 2026** · [Sections 3–4, pp. 4–8, p. 5](<https://arxiv.org/pdf/2602.07992v1#page=5>) — Characterizes compositional RLVR learnability via the task-advantage ratio in autoregressive models, without minimax adaptive-curriculum lower bounds for general verifiers.
- **Chen et al. · 17 Dec 2026** · [Theorems 2, 7 and 11, pp. 2 and 7, and Section 6, p. 7, p. 7](<https://arxiv.org/pdf/2612.28033v1#page=7>) — Proves the Matched-Outcome Paradox and Θ(d^k) minimax adaptive curriculum time for symmetric equality tasks, explicitly posing general-verifier lower bounds, shared neural representations, and finite-sample REINFORCE/GRPO bounds as open.

Population-gradient analyses restricted to symmetric equality tasks in factorized tabular selectors, upper bounds assuming no signal cancellation, or supervised Boolean leap-complexity bounds without terminal RL credit assignment do not resolve these questions.

## Source

Guhan Chen, Zixiong Yu, Bohan Li, Hejin Wang, Songtao Tian, Yexin Xie, Peng Yuan, Xiaojun Meng · [The Matched-Outcome Paradox: Minimax Topologies for Credit Assignment in Verifiable RL](<https://arxiv.org/pdf/2612.28033v1#page=7>) · AAAI 2027 · arXiv 2612.28033v1 · Section 6, p. 7, and Theorems 2, 7 and 11, pp. 2 and 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-753) · [All questions](../../../README.md)
