# How many outcome queries does fully on-policy language-model fine-tuning need?

FRL-270 · Revision 1 · Open question · Posed 7 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-270.html)

Optimization › Outcome policy gradients · Linear autoregressive model · Verifier queries

A policy learning from its own completions can only update when its verifier approves a sampled answer. For a linear autoregressive model, the authors bound how quickly this update raises the likelihood of correct answers and ask whether that rate can be improved.

## Formulation

Prompts are i.i.d. Each has one correct length-N response y★ over a k-token alphabet. Token probabilities are softmaxes of linear scores with one shared weight vector and fixed features of norm at most one. A single unit vector separates the correct token from every alternative by margin γ at every correct prefix for almost every prompt. In each round, draw one response from the current policy and apply its log-probability gradient multiplied by the step size and the verifier's exact-match bit. Let p₀ be the base policy's mean correct-response likelihood. Use the initialization condition of Proposition A.8, with squared weight norm at most a constant times log(Tkγ²)/γ. For ε in (0,1) and δ in (0,p₀), draw τ uniformly from 0 through T−1.

$$
\Pr_{x,\tau,\mathrm{train}}\{p_{w_\tau}(y^\star(x)\mid x)\ge 1-\varepsilon\}\ge p_0-\delta
$$

How small can the query budget T be for this fully on-policy update to meet the displayed guarantee? Here x is an independent test prompt and the probability also includes training and the randomly selected iterate. The authors ask whether the upper bound can be improved. The update uses one verifier query per round, including rounds when the parameters stay fixed.

## What the evidence establishes

- **Mousavi-Hosseini & Erdogdu · Jul 2026** · [Proposition A.8, p. 20](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/mousavi-hosseini26a/mousavi-hosseini26a.pdf#page=20>) — A budget of order N/(γ⁴δ²ε) times max{1,(1−p₀)/δ} suffices up to logarithms. The proof uses a constant step size of order γ²δ/N up to logarithms.
- **Mousavi-Hosseini & Erdogdu · Jul 2026** · [Corollary 3.6, p. 6](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/mousavi-hosseini26a/mousavi-hosseini26a.pdf#page=6>) — Trying multiple samples from the base model and training on the selected completion gives an expected test-error guarantee with near-optimal query dependence on a base-model likelihood quantile. The behavior policy need not be the learned policy.
- **Mousavi-Hosseini & Erdogdu · Jul 2026** · [Theorem 4.1, p. 7](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/mousavi-hosseini26a/mousavi-hosseini26a.pdf#page=7>) — With queries that verify intermediate prefixes, an update can use a tokenwise likelihood quantile. Its worst-case query bound is of order (Nk + 1/ε)/γ² up to logarithms.
- **Huang et al. · 10 Nov 2026** · [Theorem 2.1, p. 5](<https://arxiv.org/pdf/2611.14467v1#page=5>) — A one-prompt construction has exponential convergence time under exact softmax policy gradients despite a well-covered best response. Its second-best response receives partial credit, as specified in Equation (35) on page 47.

Replacing current-policy sampling with a fixed base logger, querying prefixes, or allowing partial credit for incorrect answers changes the learning dynamics.

## Source

Alireza Mousavi-Hosseini, Murat A. Erdogdu · [Post-Training with Policy Gradients: Optimality and the Base Model Barrier](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/mousavi-hosseini26a/mousavi-hosseini26a.pdf#page=20>) · ICML 2026 · Appendix A.5, discussion following Proposition A.8, p. 20.

[Original formulation · March 2026 preprint, p. 23](<https://arxiv.org/pdf/2603.06957v1#page=23>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-270) · [All questions](../../../README.md)
