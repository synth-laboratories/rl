# FrontierRL

[Research library](https://frontierrltheory.com/) · [Open questions](https://frontierrltheory.com/?scope=open#questions) · [Results](https://frontierrltheory.com/results) · [Data](https://frontierrltheory.com/data)

Edition 2026.3 · Reviewed 20 Dec 2026

Research questions in reinforcement learning, with published results, source locations and the assumptions behind each claim. The papers are the authors’ work. This archive records what those papers establish.

## Published solution

[**FRL-003 · Must longer horizons cost more episodes?**](solutions/FRL-003/v2/) · Wang, Du, Yang and Kakade · NeurIPS 2020

With total reward capped at one, the 2020 result rules out a necessary polynomial increase in episodes. Later work removed H from the bound entirely. Each episode still takes H steps.

## Questions

| ID | Question | Topic | Status |
|---|---|---|---|
| [FRL-001](questions/FRL-001/v2/) | [Do realizability and coverage suffice for online exploration?](questions/FRL-001/v2/) | Exploration | Conjecture |
| [FRL-002](questions/FRL-002/v2/) | [What does partial observability cost in episodes?](questions/FRL-002/v2/) | Partial observability | Open question |
| [FRL-003](questions/FRL-003/v2/) | [Must longer horizons cost more episodes?](questions/FRL-003/v2/) | Planning | Answered |
| [FRL-004](questions/FRL-004/v2/) | [How much faster can a larger team of walks cover a chain?](questions/FRL-004/v2/) | Markov chains | Conjecture |
| [FRL-005](questions/FRL-005/v3/) | [What sets the speed of softmax policy gradient?](questions/FRL-005/v3/) | Optimization | Open question |
| [FRL-006](questions/FRL-006/v2/) | [Do individual policy ratios suffice for quadratic accuracy scaling?](questions/FRL-006/v2/) | Exploration | Open question |
| [FRL-007](questions/FRL-007/v2/) | [What is the price of an escape action?](questions/FRL-007/v2/) | Planning | Open question |
| [FRL-008](questions/FRL-008/v2/) | [Can a small domain preserve the transductive advantage?](questions/FRL-008/v2/) | Learning theory | Open question |
| [FRL-009](questions/FRL-009/v2/) | [How many observations suffice to estimate the pseudo-spectral gap?](questions/FRL-009/v2/) | Markov chains | Open question |
| [FRL-010](questions/FRL-010/v2/) | [How much coverage do hybrid resets need?](questions/FRL-010/v2/) | Exploration | Open question |
| [FRL-011](questions/FRL-011/v2/) | [Can a fixed rollout length replace a fixed team size?](questions/FRL-011/v2/) | Markov chains | Conjecture |
| [FRL-012](questions/FRL-012/v2/) | [How hard is it to compete with fast goal-reaching policies?](questions/FRL-012/v2/) | Planning | Open question |
| [FRL-013](questions/FRL-013/v2/) | [Is there a sharp constant for transductive mistakes?](questions/FRL-013/v2/) | Learning theory | Open question |
| [FRL-014](questions/FRL-014/v1/) | [How many bits must a controller remember?](questions/FRL-014/v1/) | Partial observability | Open question |
| [FRL-015](questions/FRL-015/v1/) | [Can an observable POMDP be learned with fewer episodes?](questions/FRL-015/v1/) | Partial observability | Open question |
| [FRL-016](questions/FRL-016/v1/) | [Can regret grow as the square root of episodes in latent MDPs?](questions/FRL-016/v1/) | Partial observability | Open question |
| [FRL-017](questions/FRL-017/v1/) | [Can we decide the exact chance of reaching a goal?](questions/FRL-017/v1/) | Planning | Open question |
| [FRL-018](questions/FRL-018/v1/) | [Does covering an optimal policy reduce the price of Bellman error?](questions/FRL-018/v1/) | Learning theory | Open question |
| [FRL-019](questions/FRL-019/v1/) | [Is latent coverage enough to learn from rich observations?](questions/FRL-019/v1/) | Exploration | Open question |
| [FRL-020](questions/FRL-020/v1/) | [Can the latent state count disappear from the episode bound?](questions/FRL-020/v1/) | Exploration | Open question |
| [FRL-021](questions/FRL-021/v1/) | [Can efficient imitation use fewer queries and rollouts together?](questions/FRL-021/v1/) | Learning theory | Open question |
| [FRL-022](questions/FRL-022/v1/) | [Does QV-learning converge as the policy turns greedy?](questions/FRL-022/v1/) | Optimization | Open question |
| [FRL-023](questions/FRL-023/v1/) | [Can a different learning-rate schedule beat the Q-learning lower bound?](questions/FRL-023/v1/) | Optimization | Open question |
| [FRL-024](questions/FRL-024/v1/) | [Do tied optimal actions prevent convergence of the modified actor?](questions/FRL-024/v1/) | Optimization | Conjecture |
| [FRL-025](questions/FRL-025/v1/) | [Does a mixing bound control spectral concentration after twice as many steps?](questions/FRL-025/v1/) | Successor representations | Open question |
| [FRL-026](questions/FRL-026/v1/) | [When can a sphere represent future states exactly?](questions/FRL-026/v1/) | Successor representations | Open question |
| [FRL-027](questions/FRL-027/v1/) | [Can a learner reconsider its task after every step and keep the regret bound?](questions/FRL-027/v1/) | Successor representations | Open question |
| [FRL-028](questions/FRL-028/v1/) | [Can a learner do without the identity of the updated spin?](questions/FRL-028/v1/) | Partial observability | Open question |
| [FRL-029](questions/FRL-029/v1/) | [Can a controller learn without seeing the strength of a disturbance?](questions/FRL-029/v1/) | Partial observability | Open question |
| [FRL-030](questions/FRL-030/v1/) | [Can a greedy update after repeated excursions ever hurt the baseline?](questions/FRL-030/v1/) | Optimization | Open question |
| [FRL-031](questions/FRL-031/v1/) | [Can one policy match an expert’s visitation probabilities at every step?](questions/FRL-031/v1/) | Imitation learning | Open question |
| [FRL-032](questions/FRL-032/v1/) | [Can behavior cloning learn efficiently when every mistake is cheap?](questions/FRL-032/v1/) | Imitation learning | Open question |
| [FRL-033](questions/FRL-033/v1/) | [When does information about past actions preserve optimal action values?](questions/FRL-033/v1/) | Representation learning | Open question |
| [FRL-034](questions/FRL-034/v1/) | [When can prediction without action labels preserve optimal action values?](questions/FRL-034/v1/) | Representation learning | Open question |
| [FRL-035](questions/FRL-035/v1/) | [Can fine-tuning avoid the extra cost of learning where to explore?](questions/FRL-035/v1/) | Exploration | Open question |
| [FRL-036](questions/FRL-036/v1/) | [Does checking a few possible goals require quadratic exploration?](questions/FRL-036/v1/) | Imitation learning | Conjecture |

Open questions and conjectures reflect a dated literature search. A conjecture includes a proposed answer by the original authors. Further evidence may change either label.

[All records](data/catalogue.json) · [BibTeX](data/sources.bib) · [Verification](VERIFICATION.md) · [Contributing](CONTRIBUTING.md)
