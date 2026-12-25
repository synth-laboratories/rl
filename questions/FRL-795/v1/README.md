# Why does unmodified gradient descent on self-attention over an experience-replay context prevent continual loss of plasticity while RNNs and MLPs collapse?

FRL-795 · Revision 1 · Conjecture · Adapted from the formulation of 25 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-795.html)

Optimization › In-context plasticity preservation via experience replay · Continual non-stationary policy evaluation with FIFO replay prompts under unmodified SGD · Asymptotic MSVE stability separation between self-attention, RNNs and MLPs

Empirical evidence on continual regression and continual Markov policy evaluation shows that feeding a FIFO experience-replay buffer as an in-context prompt to a pure self-attention Transformer trained by unmodified SGD or Adam prevents plasticity collapse across thousands of tasks, whereas RNNs and flattened MLPs consuming the identical buffer still lose plasticity. A rigorous proof and architectural separation remain open.

## Formulation

Consider a continual learner facing an unbounded non-stationary task stream τ_1, τ_2, ... drawn i.i.d. from Δ(T) (including continual policy evaluation on Markov Reward Processes with unknown task boundaries), maintaining a FIFO replay buffer B_t of the n most recent transitions formatted as context matrix Z_{B_t}. At each step, an attention-only Transformer f_θ^{TF}(Z_{B_t}, ·) is updated by unmodified backpropagation without resets, weight decay, or neuron regeneration, and compared against an RNN or flattened ER-MLP consuming the identical context Z_{B_t}.

$$
\limsup_{k\to\infty}\mathbb{E}[\mathrm{MSVE}(f_{\theta_k}^{\mathrm{TF}}(Z_k),v^{\tau_k})]\le\varepsilon_{\mathrm{ICL}}(n)\ll\liminf_{k\to\infty}\mathbb{E}[\mathrm{MSVE}(f_{\theta_k}^{\mathrm{RNN}}(Z_k),v^{\tau_k})].
$$

Prove or refute the in-context plasticity preservation conjecture: characterize when and why unmodified gradient descent on a self-attention Transformer over a replay context converges to a stationary forward-pass in-context learning fixed point immune to continual loss of plasticity—including under control RL and out-of-distribution task shifts—and prove the exact separation explaining why RNNs and flattened MLPs still lose plasticity on the same buffer.

## What the evidence establishes

- **Ahn et al. · 9 Nov 2023** · [Theorems 1–3, pp. 4–7, p. 4](<https://arxiv.org/pdf/2306.00297v2#page=4>) — Characterizes global optima of linear self-attention implementing preconditioned gradient descent on stationary i.i.d. linear tasks without studying non-stationary continual plasticity loss.
- **Bai et al. · 6 Jul 2023** · [Sections 3–5, pp. 5–14, p. 6](<https://arxiv.org/pdf/2306.04637v2#page=6>) — Establishes in-context algorithm implementation and selection by Transformers in stationary pretraining settings, without analyzing unbounded online continual SGD.
- **Jeong et al. · Dec 2023** · [Theorems 1–2, pp. 3–6, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2023/file/d72ae75abaa70a3b19c5d4f436c680d1-Paper-Conference.pdf#page=3>) — Analyzes forgetting dynamics under repeated task cycles in linear parameter-space updates without in-context attention over replay buffers.
- **Wang et al. · 25 Mar 2025** · [Abstract, p. 1, Section 1, p. 2, Eq. 1, p. 4, and Figures 1–2, p. 5, p. 2](<https://arxiv.org/pdf/2503.20018v1#page=2>) — Empirically demonstrates that pure-attention Transformers with experience-replay contexts resist plasticity loss across 7,000 tasks and continual policy evaluation while RNNs and MLPs fail, explicitly conjecturing an in-context algorithm explanation without proof.

Stationary pretraining constructions showing Transformers can represent gradient descent or TD(0), empirical continual-learning comparisons without non-asymptotic dynamical-systems proofs, or methods relying on explicit resets or regularization do not settle the conjecture.

## Source

Jiuqi Wang, Rohan Chandra, Shangtong Zhang · [Experience Replay Addresses Loss of Plasticity in Continual Learning](<https://arxiv.org/pdf/2503.20018v1#page=2>) · arXiv 2503.20018v1 · Abstract, p. 1, Section 1, p. 2, and Sections 2–3, pp. 2–4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-795) · [All questions](../../../README.md)
