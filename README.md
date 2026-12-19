# FrontierRL

[Research library](https://frontierrl.vercel.app/) · [Open questions](https://frontierrl.vercel.app/?scope=open#questions) · [Results](https://frontierrl.vercel.app/results) · [Data](https://frontierrl.vercel.app/data)

Edition 2026.1 · Reviewed 19 Dec 2026

Research questions in reinforcement learning, with published results, source locations and the assumptions behind each claim. The papers are the authors’ work. This archive records what those papers establish.

## Published solution

[**FRL-003 · Must longer horizons cost more episodes?**](solutions/FRL-003/v1/) · Wang, Du, Yang and Kakade · NeurIPS 2020

With total reward capped at one, the episode bound can be independent of the horizon H. Each episode still takes H steps.

## Questions

| ID | Question | Topic | Status |
|---|---|---|---|
| [FRL-001](questions/FRL-001/v1/) | [Do realizability and coverage suffice for online exploration?](questions/FRL-001/v1/) | Exploration | Conjecture |
| [FRL-002](questions/FRL-002/v1/) | [What does partial observability cost in episodes?](questions/FRL-002/v1/) | Partial observability | Open question |
| [FRL-003](questions/FRL-003/v1/) | [Must longer horizons cost more episodes?](questions/FRL-003/v1/) | Planning | Answered |
| [FRL-004](questions/FRL-004/v1/) | [How much faster can parallel walks cover a graph?](questions/FRL-004/v1/) | Markov chains | Conjecture |
| [FRL-005](questions/FRL-005/v2/) | [What sets the speed of softmax policy gradient?](questions/FRL-005/v2/) | Optimization | Open question |
| [FRL-006](questions/FRL-006/v1/) | [Do individual policy ratios suffice for quadratic accuracy scaling?](questions/FRL-006/v1/) | Exploration | Open question |
| [FRL-007](questions/FRL-007/v1/) | [What is the price of an escape action?](questions/FRL-007/v1/) | Planning | Open question |
| [FRL-008](questions/FRL-008/v1/) | [Can a small domain preserve the transductive advantage?](questions/FRL-008/v1/) | Learning theory | Open question |
| [FRL-009](questions/FRL-009/v1/) | [Can one trajectory reveal the mixing rate?](questions/FRL-009/v1/) | Markov chains | Open question |
| [FRL-010](questions/FRL-010/v1/) | [How much coverage do hybrid resets need?](questions/FRL-010/v1/) | Exploration | Open question |
| [FRL-011](questions/FRL-011/v1/) | [Can a fixed rollout length replace a fixed team size?](questions/FRL-011/v1/) | Markov chains | Conjecture |
| [FRL-012](questions/FRL-012/v1/) | [How hard is it to compete with fast goal-reaching policies?](questions/FRL-012/v1/) | Planning | Open question |
| [FRL-013](questions/FRL-013/v1/) | [Is there a sharp constant for transductive mistakes?](questions/FRL-013/v1/) | Learning theory | Open question |

Open questions and conjectures reflect a dated literature search. A conjecture includes a proposed answer by the original authors. Further evidence may change either label.

[All records](data/catalogue.json) · [BibTeX](data/sources.bib) · [Verification](VERIFICATION.md) · [Contributing](CONTRIBUTING.md)
