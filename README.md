# FrontierRL

[Research library](https://frontierrltheory.com/) · [Open questions](https://frontierrltheory.com/?scope=open#questions) · [Results](https://frontierrltheory.com/results) · [Data](https://frontierrltheory.com/data)

Edition 2026.7 · Reviewed 21 Dec 2026

The 86 questions come from the reinforcement learning literature. **70** have no listed answer, **13** have a FrontierRL Lean submission and **3** have an answer published elsewhere. The original question files preserve the literature review at the time of each revision.

## FrontierRL solutions

These submissions answer the exact formulations linked below. Lean checked the named propositions. **Human technical review is pending.** Each entry separates the result from prior work and identifies the scope of the formal proof. We make no claim of priority.

[Submissions index](data/submissions.json) · [Check the proofs](VERIFICATION.md) · [Report earlier work](CONTRIBUTING.md)

[**FRL-023 · A Q-learning lower bound for every predetermined scalar schedule**](solutions/FRL-023/v1/) · Proof

No. On one three-state model per discount, every predetermined shared schedule incurs worst-case mean squared value error at least cD⁴/T for T ≥ D², where D = 1/(1 − γ).

[One-pager](solutions/FRL-023/v1/summary.md) · [Paper](solutions/FRL-023/v1/manuscript.md) · [Lean](solutions/FRL-023/v1/lean/Solution.lean) · [Prior work](solutions/FRL-023/v1/review/literature.md)

[**FRL-024 · Modified cross-entropy converges in value with arbitrary greedy ties**](solutions/FRL-024/v1/) · Proof

No. With exact evaluation and a divergent sum of nonnegative weights at each state, action values converge to the optimum even when the selected greedy action keeps changing.

[One-pager](solutions/FRL-024/v1/summary.md) · [Paper](solutions/FRL-024/v1/manuscript.md) · [Lean](solutions/FRL-024/v1/lean/Solution.lean) · [Prior work](solutions/FRL-024/v1/review/literature.md)

[**FRL-025 · Six states separate row mixing from singular concentration**](solutions/FRL-025/v1/) · Disproof

No. Six-state chains can mix exactly in three steps with a one-step squared row norm of 2 and arbitrarily large two-step singular concentration.

[One-pager](solutions/FRL-025/v1/summary.md) · [Paper](solutions/FRL-025/v1/manuscript.md) · [Lean](solutions/FRL-025/v1/lean/Solution.lean) · [Prior work](solutions/FRL-025/v1/review/literature.md)

[**FRL-026 · Recovering both encoders from present observations**](solutions/FRL-026/v1/) · Characterization

A sphere fits exactly when a common matrix turns selected rows of the log density ratio and their correlations into valid encoders. The law fixes the dimension. A finite successor alphabet rules out an exact fit.

[One-pager](solutions/FRL-026/v1/summary.md) · [Paper](solutions/FRL-026/v1/manuscript.md) · [Lean](solutions/FRL-026/v1/lean/Solution.lean) · [Prior work](solutions/FRL-026/v1/review/literature.md)

[**FRL-027 · Linear regret from a rolling successor-feature window**](solutions/FRL-027/v1/) · Disproof

No. In a three-step example with one reward feature, replanning loses 1/32 per episode. A rolling forecast counts a payoff beyond the reset.

[One-pager](solutions/FRL-027/v1/summary.md) · [Paper](solutions/FRL-027/v1/manuscript.md) · [Lean](solutions/FRL-027/v1/lean/Solution.lean) · [Prior work](solutions/FRL-027/v1/review/literature.md)

[**FRL-030 · Greedy improvement can fail after repeated excursions**](solutions/FRL-030/v1/) · Disproof

Yes. A four-state example makes the unique greedy policy worse than the baseline for any interior choice of discount and switching probabilities. Even the target can be uniquely greedy at the baseline.

[One-pager](solutions/FRL-030/v1/summary.md) · [Paper](solutions/FRL-030/v1/manuscript.md) · [Lean](solutions/FRL-030/v1/lean/Solution.lean) · [Prior work](solutions/FRL-030/v1/review/literature.md)

[**FRL-031 · One policy cannot match the whole arrival curve at the single-deadline rate**](solutions/FRL-031/v1/) · Disproof

No. Even with known dynamics, one policy learned from N full demonstrations can miss a point on the expert’s arrival curve by order (log N)/N in expectation.

[One-pager](solutions/FRL-031/v1/summary.md) · [Paper](solutions/FRL-031/v1/manuscript.md) · [Lean](solutions/FRL-031/v1/lean/Solution.lean) · [Prior work](solutions/FRL-031/v1/review/literature.md)

[**FRL-032 · A two-state lower bound for maximum likelihood imitation**](solutions/FRL-032/v1/) · Disproof

No. Even with just two policies, maximum likelihood can pick the worse one with constant probability after H² expert demonstrations. The gap in expected return stays bounded away from zero.

[One-pager](solutions/FRL-032/v1/summary.md) · [Paper](solutions/FRL-032/v1/manuscript.md) · [Lean](solutions/FRL-032/v1/lean/Solution.lean) · [Prior work](solutions/FRL-032/v1/review/literature.md)

[**FRL-033 · When predicting actions preserves control**](solutions/FRL-033/v1/) · Characterization

When actions are sampled independently of state, try merging each pair that responds differently to an action. Every optimum preserves control exactly when each such merger changes an action posterior. A second test covers arbitrary behavior policies.

[One-pager](solutions/FRL-033/v1/summary.md) · [Paper](solutions/FRL-033/v1/manuscript.md) · [Lean](solutions/FRL-033/v1/lean/Solution.lean) · [Prior work](solutions/FRL-033/v1/review/literature.md)

[**FRL-034 · An exact test for control after passive prediction**](solutions/FRL-034/v1/) · Characterization

With enough codes, every maximizer preserves all optimal action values exactly when states with matching forward and reverse predictions also match under each action.

[One-pager](solutions/FRL-034/v1/summary.md) · [Paper](solutions/FRL-034/v1/manuscript.md) · [Lean](solutions/FRL-034/v1/lean/Solution.lean) · [Prior work](solutions/FRL-034/v1/review/literature.md)

[**FRL-051 · Learning an expert’s rewards after accounting for luck**](solutions/FRL-051/v1/) · Proof

Yes. A preliminary fit helps separate random outcomes from the expert’s choices. With known dynamics and enough demonstrations, a corrected convex fit reaches the requested error rate.

[One-pager](solutions/FRL-051/v1/summary.md) · [Paper](solutions/FRL-051/v1/manuscript.md) · [Lean](solutions/FRL-051/v1/lean/Solution.lean) · [Prior work](solutions/FRL-051/v1/review/literature.md)

[**FRL-052 · A cubic horizon bound for offline learning**](solutions/FRL-052/v1/) · Proof

Yes. With strong feature coverage, least squares can reuse every recorded game. The leading episode cost grows at most cubically with the horizon, up to logarithms.

[One-pager](solutions/FRL-052/v1/summary.md) · [Paper](solutions/FRL-052/v1/manuscript.md) · [Lean](solutions/FRL-052/v1/lean/Solution.lean) · [Prior work](solutions/FRL-052/v1/review/literature.md)

[**FRL-054 · Choosing terminal scores is NP-hard with three decisions**](solutions/FRL-054/v1/) · Proof

Yes. Choosing the best scores is NP-hard even with three decisions, two actions and a two-step preview. One score table must resolve competing comparisons across the game.

[One-pager](solutions/FRL-054/v1/summary.md) · [Paper](solutions/FRL-054/v1/manuscript.md) · [Lean](solutions/FRL-054/v1/lean/Solution.lean) · [Prior work](solutions/FRL-054/v1/review/literature.md)

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

## Published elsewhere

The authors below published these results independently. Their entries record the literature.

[**FRL-003 · Must longer horizons cost more episodes?**](solutions/FRL-003/v2/) · Wang, Du, Yang and Kakade · NeurIPS 2020

With total reward capped at one, the 2020 result rules out a necessary polynomial increase in episodes. Later work removed H from the bound entirely. Each episode still takes H steps.

[**FRL-045 · Can an agent learn temporal goals with no fixed deadline?**](solutions/FRL-045/v1/) · Le, Wagner, Witzman, Rabinovich and Ong · NeurIPS 2024

Yes. A finite reward machine and a sequence of discounted problems suffice for convergence. The learner need not know when its recommendations have become optimal.

[**FRL-046 · Can one trajectory give exponential tails without reversibility?**](solutions/FRL-046/v1/) · Huang and Li · Bernoulli 2026

Yes. Huang and Li prove an exponential tail bound with the singular-value gap in the exponent. The same result handles other starting laws with an extra factor.

## Questions

| ID | Question | Topic | Status |
|---|---|---|---|
| [FRL-001](questions/FRL-001/v2/) | [Do realizability and coverage suffice for online exploration?](questions/FRL-001/v2/) | Exploration | Conjecture |
| [FRL-002](questions/FRL-002/v2/) | [What does partial observability cost in episodes?](questions/FRL-002/v2/) | Partial observability | Open question |
| [FRL-003](questions/FRL-003/v2/) | [Must longer horizons cost more episodes?](questions/FRL-003/v2/) | Planning | Published elsewhere |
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
| [FRL-023](questions/FRL-023/v1/) | [Can a different learning-rate schedule beat the Q-learning lower bound?](questions/FRL-023/v1/) | Optimization | [Lean submission](solutions/FRL-023/v1/) |
| [FRL-024](questions/FRL-024/v1/) | [Do tied optimal actions prevent convergence of the modified actor?](questions/FRL-024/v1/) | Optimization | [Lean submission](solutions/FRL-024/v1/) |
| [FRL-025](questions/FRL-025/v1/) | [Does a mixing bound control spectral concentration after twice as many steps?](questions/FRL-025/v1/) | Successor representations | [Lean submission](solutions/FRL-025/v1/) |
| [FRL-026](questions/FRL-026/v1/) | [When can a sphere represent future states exactly?](questions/FRL-026/v1/) | Successor representations | [Lean submission](solutions/FRL-026/v1/) |
| [FRL-027](questions/FRL-027/v1/) | [Can a learner reconsider its task after every step and keep the regret bound?](questions/FRL-027/v1/) | Successor representations | [Lean submission](solutions/FRL-027/v1/) |
| [FRL-028](questions/FRL-028/v1/) | [Can a learner do without the identity of the updated spin?](questions/FRL-028/v1/) | Partial observability | Open question |
| [FRL-029](questions/FRL-029/v1/) | [Can a controller learn without seeing the strength of a disturbance?](questions/FRL-029/v1/) | Partial observability | Open question |
| [FRL-030](questions/FRL-030/v1/) | [Can a greedy update after repeated excursions ever hurt the baseline?](questions/FRL-030/v1/) | Optimization | [Lean submission](solutions/FRL-030/v1/) |
| [FRL-031](questions/FRL-031/v1/) | [Can one policy match an expert’s visitation probabilities at every step?](questions/FRL-031/v1/) | Imitation learning | [Lean submission](solutions/FRL-031/v1/) |
| [FRL-032](questions/FRL-032/v1/) | [Can behavior cloning learn efficiently when every mistake is cheap?](questions/FRL-032/v1/) | Imitation learning | [Lean submission](solutions/FRL-032/v1/) |
| [FRL-033](questions/FRL-033/v1/) | [When does information about past actions preserve optimal action values?](questions/FRL-033/v1/) | Representation learning | [Lean submission](solutions/FRL-033/v1/) |
| [FRL-034](questions/FRL-034/v1/) | [When can prediction without action labels preserve optimal action values?](questions/FRL-034/v1/) | Representation learning | [Lean submission](solutions/FRL-034/v1/) |
| [FRL-035](questions/FRL-035/v1/) | [Can fine-tuning avoid the extra cost of learning where to explore?](questions/FRL-035/v1/) | Exploration | Open question |
| [FRL-036](questions/FRL-036/v1/) | [Does checking a few possible goals require quadratic exploration?](questions/FRL-036/v1/) | Imitation learning | Conjecture |
| [FRL-037](questions/FRL-037/v1/) | [Can a planner handle randomness with just a few actions?](questions/FRL-037/v1/) | Planning | Open question |
| [FRL-038](questions/FRL-038/v1/) | [How often must a learner ask an expert what to do?](questions/FRL-038/v1/) | Imitation learning | Open question |
| [FRL-039](questions/FRL-039/v1/) | [How many episodes certify a good hierarchy of skills?](questions/FRL-039/v1/) | Exploration | Open question |
| [FRL-040](questions/FRL-040/v1/) | [How fast do skill values converge when updates are uneven?](questions/FRL-040/v1/) | Optimization | Open question |
| [FRL-041](questions/FRL-041/v1/) | [When is a fading memory enough to predict future rewards?](questions/FRL-041/v1/) | Partial observability | Open question |
| [FRL-042](questions/FRL-042/v1/) | [How large a learning rate can TD prediction safely use?](questions/FRL-042/v1/) | Optimization | Open question |
| [FRL-043](questions/FRL-043/v1/) | [Can occasional control make exploration take linear time?](questions/FRL-043/v1/) | Exploration | Open question |
| [FRL-044](questions/FRL-044/v1/) | [Does a little steering beat quadratic time on every graph?](questions/FRL-044/v1/) | Exploration | Conjecture |
| [FRL-045](questions/FRL-045/v1/) | [Can an agent learn temporal goals with no fixed deadline?](questions/FRL-045/v1/) | Planning | Published elsewhere |
| [FRL-046](questions/FRL-046/v1/) | [Can one trajectory give exponential tails without reversibility?](questions/FRL-046/v1/) | Markov chains | Published elsewhere |
| [FRL-047](questions/FRL-047/v1/) | [Can policy iteration visit all 27 policies?](questions/FRL-047/v1/) | Optimization | Open question |
| [FRL-048](questions/FRL-048/v1/) | [How fast does more memory help distinguish two coins?](questions/FRL-048/v1/) | Partial observability | Open question |
| [FRL-049](questions/FRL-049/v1/) | [When does softmax policy gradient find the best action?](questions/FRL-049/v1/) | Optimization | Open question |
| [FRL-050](questions/FRL-050/v1/) | [Can a learner find a best arm without losing a logarithm?](questions/FRL-050/v1/) | Exploration | Open question |
| [FRL-051](questions/FRL-051/v1/) | [Can we learn an expert’s rewards efficiently despite random transitions?](questions/FRL-051/v1/) | Imitation learning | [Lean submission](solutions/FRL-051/v1/) |
| [FRL-052](questions/FRL-052/v1/) | [Can offline learning achieve a cubic horizon cost with linear features?](questions/FRL-052/v1/) | Learning theory | [Lean submission](solutions/FRL-052/v1/) |
| [FRL-053](questions/FRL-053/v1/) | [How does the length of a preview change the cost of learning?](questions/FRL-053/v1/) | Exploration | Open question |
| [FRL-054](questions/FRL-054/v1/) | [Is choosing the best scores beyond a planning window NP-hard?](questions/FRL-054/v1/) | Planning | [Lean submission](solutions/FRL-054/v1/) |
| [FRL-055](questions/FRL-055/v1/) | [Can a short-memory agent beat the necklace policy?](questions/FRL-055/v1/) | Partial observability | Conjecture |
| [FRL-056](questions/FRL-056/v1/) | [Can a controller tell when good decisions also teach it enough?](questions/FRL-056/v1/) | Exploration | Open question |
| [FRL-057](questions/FRL-057/v1/) | [How much can changing action sets cost a shared representation?](questions/FRL-057/v1/) | Representation learning | Conjecture |
| [FRL-058](questions/FRL-058/v1/) | [What do extra actions cost when two training runs must agree?](questions/FRL-058/v1/) | Learning theory | Open question |
| [FRL-059](questions/FRL-059/v1/) | [How much can corrupted preferences distort an equilibrium?](questions/FRL-059/v1/) | Learning theory | Open question |
| [FRL-060](questions/FRL-060/v1/) | [Can players learn an equilibrium by processing rewards as they arrive?](questions/FRL-060/v1/) | Optimization | Open question |
| [FRL-061](questions/FRL-061/v1/) | [When is a Gaussian approximation accurate for Q-learning?](questions/FRL-061/v1/) | Optimization | Open question |
| [FRL-062](questions/FRL-062/v1/) | [Can a constrained learner save a factor of the effective horizon?](questions/FRL-062/v1/) | Planning | Open question |
| [FRL-063](questions/FRL-063/v1/) | [How much can occasional steering increase visits to a rare state?](questions/FRL-063/v1/) | Exploration | Conjecture |
| [FRL-064](questions/FRL-064/v1/) | [Is a cycle as slow as any regular graph for parallel exploration?](questions/FRL-064/v1/) | Markov chains | Conjecture |
| [FRL-065](questions/FRL-065/v1/) | [Can the fastest walk mix with just one logarithmic factor?](questions/FRL-065/v1/) | Markov chains | Open question |
| [FRL-066](questions/FRL-066/v1/) | [Can ordinary mixing time bound visits to a rare set under steering?](questions/FRL-066/v1/) | Markov chains | Conjecture |
| [FRL-067](questions/FRL-067/v1/) | [Do parallel walks still speed up coverage without reversibility?](questions/FRL-067/v1/) | Markov chains | Open question |
| [FRL-068](questions/FRL-068/v1/) | [How much data reveals the long-run variance of rewards?](questions/FRL-068/v1/) | Markov chains | Open question |
| [FRL-069](questions/FRL-069/v1/) | [How much do repeated demonstrations reveal about hidden rewards?](questions/FRL-069/v1/) | Imitation learning | Open question |
| [FRL-070](questions/FRL-070/v1/) | [Must greedy preference learning pay an exponential cost?](questions/FRL-070/v1/) | Learning theory | Open question |
| [FRL-071](questions/FRL-071/v1/) | [How many noisy payoffs reveal which actions an equilibrium uses?](questions/FRL-071/v1/) | Learning theory | Open question |
| [FRL-072](questions/FRL-072/v1/) | [Can independent players learn a strict equilibrium at the optimal rate?](questions/FRL-072/v1/) | Learning theory | Open question |
| [FRL-073](questions/FRL-073/v1/) | [Does Thompson sampling stay fast when a game has several equilibria?](questions/FRL-073/v1/) | Learning theory | Open question |
| [FRL-074](questions/FRL-074/v1/) | [Can a grid planner beat a factor of 1.5 with fewer robots?](questions/FRL-074/v1/) | Planning | Open question |
| [FRL-075](questions/FRL-075/v1/) | [Can a few robots take optimal routes through any grid maze?](questions/FRL-075/v1/) | Planning | Conjecture |
| [FRL-076](questions/FRL-076/v1/) | [How hard is it to tell whether every step of a plan could be necessary?](questions/FRL-076/v1/) | Planning | Open question |
| [FRL-077](questions/FRL-077/v1/) | [Can a learner handle long memory when hidden states are noisy?](questions/FRL-077/v1/) | Partial observability | Open question |
| [FRL-078](questions/FRL-078/v1/) | [How much does a longer episode cost when the dynamics are smooth?](questions/FRL-078/v1/) | Learning theory | Open question |
| [FRL-079](questions/FRL-079/v1/) | [How long does quantile TD take to approach its target?](questions/FRL-079/v1/) | Optimization | Open question |
| [FRL-080](questions/FRL-080/v1/) | [When does a fixed learning rate leave a square-root bias?](questions/FRL-080/v1/) | Optimization | Open question |
| [FRL-081](questions/FRL-081/v1/) | [Can reusing the same trajectories save a horizon factor in policy evaluation?](questions/FRL-081/v1/) | Learning theory | Open question |
| [FRL-082](questions/FRL-082/v1/) | [Can an offline learner use trajectories from a mix of policies?](questions/FRL-082/v1/) | Learning theory | Open question |
| [FRL-083](questions/FRL-083/v1/) | [Can imitation avoid a horizon penalty if the model fits the expert’s values?](questions/FRL-083/v1/) | Imitation learning | Open question |
| [FRL-084](questions/FRL-084/v1/) | [Can an efficient learner match optimal regret with one score per episode?](questions/FRL-084/v1/) | Learning theory | Open question |
| [FRL-085](questions/FRL-085/v1/) | [How many recordings suffice when two players act almost alike?](questions/FRL-085/v1/) | Representation learning | Open question |
| [FRL-086](questions/FRL-086/v1/) | [Which predictive features can remain stable despite being suboptimal?](questions/FRL-086/v1/) | Representation learning | Open question |

Open questions and conjectures reflect a dated literature search. A conjecture includes a proposed answer by the original authors. Further evidence may change either label.

[Full edition ZIP](https://frontierrltheory.com/downloads/frontierrl-2026.7.zip) · [Latest complete JSON](https://frontierrltheory.com/downloads/catalogue.json) · [Question index](data/catalogue.json) · [BibTeX](data/sources.bib) · [Verification](VERIFICATION.md) · [Contributing](CONTRIBUTING.md)

The ZIP includes the complete schema 1 catalogue. From edition 2026.7, the GitHub index uses schema 2. It lists each question’s path and SHA-256 digest alongside the digest of the complete catalogue. Every revision and its sources remain available in this repository.

To reconstruct the complete JSON offline, read the indexed files in order, collect each `question` into `questions` and merge their `sources` by key into `papers`. Use `schema` 1 with the index’s `edition` and `as_of`. Serialize as compact UTF-8 JSON with sorted object keys, unescaped Unicode and one final newline.
