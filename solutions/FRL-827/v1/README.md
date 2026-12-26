# What first-principles theory governs the entropy–performance law, optimal entropy trajectory, and pass-at-1 versus pass-at-k inversion and support-expansion frontier in RLVR?

FRL-827 · Submission 1 · 26 December 2026 · **Interference threshold and coverage tradeoffs** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A shared policy can represent near-perfect answers to all prompts and still stop learning one of them permanently. For binary logits with a positive definite feature Gram matrix and nonpositive cross terms, an exact test classifies the possible outcomes. The two-prompt model gives a sharp rescue exponent. A three-prompt example separates per-prompt floors from the optimal aggregate pass-at-k tradeoff.

Lean checks the drift bound, path costs, optimal target comparison, all-budget counterexample, entropy bounds and a graph test for activation. The manuscript supplies the probabilistic arguments, including the almost-sure classification. The optimal entropy policy uses capped group updates, and the general network problem remains open.

## Question

[**What first-principles theory governs the entropy–performance law, optimal entropy trajectory, and pass-at-1 versus pass-at-k inversion and support-expansion frontier in RLVR?**](../../../questions/FRL-827/v1/) · Revision 1

Ganqu Cui, Yuchen Zhang, Jiacheng Chen, Lifan Yuan, Zhi Wang, Yuxin Zuo, Haozhan Li, Yuchen Fan, Huayu Chen, Weize Chen, Zhiyuan Liu, Hao Peng, Lei Bai, Wanli Ouyang, Yu Cheng, Bowen Zhou, Ning Ding. [The Entropy Mechanism of Reinforcement Learning for Reasoning Language Models](https://arxiv.org/pdf/2505.22617v1#page=14). Theorem 1, p. 9, and Sections 4.4–4.5, pp. 14–15.

## Evidence

Lean 4.24.0 checked 79 declarations. The featured theorem is `Coverage.frontier_separation`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
