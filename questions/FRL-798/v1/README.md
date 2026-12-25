# What is the tight consistency–robustness Pareto frontier for learning-augmented RL with untrusted value or structural advice under function approximation?

FRL-798 · Revision 1 · Open question · Adapted from the formulation of 25 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-798.html)

Exploration › Learning-augmented RL consistency–robustness frontier · Online function-approximation MDPs with untrusted Q-value or structural advice · Minimax consistency–robustness Pareto frontier with H^2 scaling and fooling dimension

Tabular Q-learning with untrusted approximate-distillation value advice achieves a consistency–robustness regret tradeoff at an H^10 horizon penalty, while grey-box Q-value advice breaks black-box action-advice barriers only when a known robust baseline policy and smooth dynamics are given. The tight Pareto frontier under function approximation, sharp H^2 scaling, and general structural advice remains open.

## Formulation

An online RL agent interacts for K episodes (T = K H steps) with an unknown linear or general function-approximation MDP of complexity d_F while given untrusted prior advice I_prior (predicted Q-values Q̃, partial transition rules, action rankings, or subgoal hints). In tabular MDPs, QLearningPreds with tradeoff parameter λ in [S A H^4 / T, 1] and fooling set F achieves consistency regret Õ(√(λ S A T H^10) + √(|F| T H^5)) and worst-case adversarial-advice robustness regret Õ(√(T S A H^10 / λ)).

$$
\mathcal{P}^*(\mathcal{I}_{\mathrm{prior}})\asymp\Bigl\{\Bigl(\widetilde{O}\bigl(\sqrt{\lambda d_{\mathcal{F}}H^2 T}+\sqrt{d_{\mathrm{fool}}H^2 T}\bigr),\ \widetilde{O}\bigl(\sqrt{d_{\mathcal{F}}H^2 T/\lambda}\bigr)\Bigr)\Bigr\}.
$$

Characterize the minimax consistency–robustness Pareto frontier for learning-augmented online RL under linear and general function approximation—improving horizon scaling from H^10 to sharp H^2, replacing the tabular fooling set |F| with an effective feature-space fooling dimension d_fool(I_prior), and quantifying the value of non-Q-value structural side information without assuming a pre-existing robust baseline policy.

## What the evidence establishes

- **Golowich & Moitra · 25 Oct 2021** · [Theorem 1.2, p. 6, Definitions 3.1–3.3 and Theorems 3.1–3.2, pp. 11–13, p. 11](<https://arxiv.org/pdf/2110.13052v1#page=11>) — Establishes the first tabular consistency–robustness regret bounds for Q-learning with approximate-distillation value advice, relying on tabular action-elimination sets and incurring an H^10 factor.
- **Li et al. · 31 Jul 2026** · [Section 5, Theorems 5.1–5.4, pp. 9–10, and Section 6, p. 10, p. 9](<https://arxiv.org/pdf/2307.10524v3#page=9>) — Proves grey-box Q-value advice achieves (1 + o(1))-consistency and near-optimal robustness given a known robust baseline policy, explicitly leaving other forms of structural advice and systematic quantification open.
- **Li & Zhang · 7 Oct 2026** · [Theorems 4.1 and 6.2, pp. 6–12, p. 6](<https://arxiv.org/pdf/2604.13966v2#page=6>) — Studies general function-approximation adaptation from a pretrained Q_ref under β-separable gaps without arbitrary adversarial-advice consistency–robustness tradeoffs or approximate distillations.

Tabular-only action-elimination algorithms with high-order horizon penalties, competitive-ratio schemes assuming a known robust baseline policy, or transfer bounds restricted to β-separable gaps without worst-case robustness tradeoffs do not resolve function-approximation learning-augmented RL.

## Source

Noah Golowich, Ankur Moitra · [Can Q-Learning be Improved with Advice?](<https://arxiv.org/pdf/2110.13052v1#page=6>) · COLT 2022 · arXiv 2110.13052v1 · Theorem 1.2, p. 6, and Section 3, Definitions 3.1–3.2 and Theorems 3.1–3.2, pp. 11–13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-798) · [All questions](../../../README.md)
