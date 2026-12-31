# FRL-148: what was known

Written by an AI model on 31 December 2026. This is a targeted search. It does not establish priority.

## Source

Schlaginhaufen and Kamgarpour, *Identifiability and Generalizability in Constrained Inverse Reinforcement Learning*, ICML 2023 ([PMLR](https://proceedings.mlr.press/v202/schlaginhaufen23a/schlaginhaufen23a.pdf), [arXiv 2306.00629](https://arxiv.org/abs/2306.00629)). arXiv lists one version (v1). Its text and the text of the ICML version are the same except for the arXiv stamp.

- Theorem 4.12: transfer to a neighborhood of P₀ **and all thresholds in ℝᵏ** holds exactly when the reward is identified up to a constant. Corollary 4.13: this fails for the unrestricted class. The proof (Appendix C.6) chooses a threshold vector so large that no cost is active. This is the step that a small neighborhood of b₀ does not allow.
- Footnote 5 (p. 6): "For the unrestricted reward class ... we expect the same result to hold even if B is only a neighborhood of constraint thresholds. However, a rigorous proof would require continuity of P → RL(r), which we leave open to future work."

How the footnote and Definition 4.11 give the displayed statement, and what the paper covers already, is explained at the start of the proof text.

## Closest results, read in the text

1. **Schlaginhaufen and Kamgarpour, NeurIPS 2024** ([paper](https://proceedings.neurips.cc/paper_files/paper/2024/file/2628d4d3b054c2d7ad33ab03435204f4-Paper-Conference.pdf), arXiv 2406.01793). Page 7 repeats the 2023 result for unconstrained problems: with one expert, exact transfer to any neighborhood of P₀ fails. Theorem 3.11 gives approximate transfer near P₀ for a bounded reward class. The paper has no constraints and does not come back to the footnote.
2. **Skalse and Abate, ICLR 2024** ([arXiv 2403.06854](https://arxiv.org/abs/2403.06854)), Theorem 5 with Appendix E, and **2024/2026** ([arXiv 2411.15951](https://arxiv.org/abs/2411.15951)), Theorems 52 and 53. If two transition laws differ, even by very little and in one state-action pair, then rewards that are equivalent under the first law can be opposite under the second. **The mechanism is the same as here**: put an arbitrarily large invisible term into the reward. Differences: their rewards depend on (s,a,s') and they use redistribution over the next state; there are no costs, no occupancy regularizer f and no thresholds; the conclusion is about policy orderings, optimal policies and a reward distance. An earlier form is Theorem 4.2 of Skalse, Farrugia-Roberts, Russell, Abate and Gleave, *Invariance in Policy Optimisation and Partial Identifiability in Reward Learning* ([arXiv 2203.07475](https://arxiv.org/abs/2203.07475)). That text says itself that the result relies on rewards that depend on the next state, and that redistribution vanishes for rewards on (s,a) (Appendix E.1). For the rewards of FRL-148 potential shaping has to be used instead.
3. **Cao, Cohen, Szpruch 2021** ([arXiv 2106.03498](https://arxiv.org/abs/2106.03498)) and **Rolland et al. 2022** ([arXiv 2209.10974](https://arxiv.org/abs/2209.10974)): identification from two transition laws under a rank condition. Here one perturbed kernel is enough, because only a difference between two chosen rewards is wanted.
4. **Lazzati and Metelli, AISTATS 2026** ([arXiv 2509.12010](https://arxiv.org/abs/2509.12010)): centroid rewards. They start from the fact that explaining rewards may differ in new settings. In the text we found no local statement about small changes.

## Search

- Semantic Scholar: 26 citing works of the 2023 paper; OpenAlex: 30. All titles were read, and the abstracts (from Semantic Scholar) that mention transfer, generalization, dynamics or transitions.
- Text search for "neighborhood", "arbitrarily small", "arbitrarily close" and similar in the 2024 papers above, 2203.07475, 2311.03698, 2501.06376, 2512.06956, 2605.14599, 2409.07569, 2509.12010, 2605.12831.
- Two web searches and two arXiv queries.

No work was found that answers the footnote. Not read in full text: the thesis *Mathematical developments in abstract information theory and safe reward learning* (2026), the book chapter *Joint Constraint and Threshold Recovery in Inverse Constrained Reinforcement Learning* (2026, no abstract available), the journal version of Skalse and Abate (2026), and most other citing works. A later check opened arXiv 2403.14593v1, which its author has withdrawn: it treats adversarial inverse reinforcement learning without constraints and does not answer the footnote (searched by keyword, read in part).

## Fair claim

"We found no earlier proof of the expectation in footnote 5 in this search. The large invisible reward term is a known mechanism in the unconstrained case (Skalse and others), there with next-state redistribution. What is added here is the constrained case with thresholds that stay near b₀, for every regularizer allowed by the question, without continuity of the solution map; one fixed and arbitrarily close pair of rewards when the expert is in the interior of the domain; and Lean proofs." The fixed-pair result was proposed by a second model reviewer and then proved here. The proofs are short, so somebody can have noted it before.
