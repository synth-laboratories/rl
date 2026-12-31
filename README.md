# FrontierRL

[Research library](https://frontierrltheory.com/) · [Open questions](https://frontierrltheory.com/?scope=open#questions) · [Bandits](https://frontierrltheory.com/?topic=Bandits#questions) · [Reward learning](https://frontierrltheory.com/?topic=Reward+learning#questions) · [Results](https://frontierrltheory.com/results) · [Data](https://frontierrltheory.com/data)

Edition 2026.37 · Reviewed 30 Dec 2026

The 860 questions come from the reinforcement learning literature. **635** have no listed answer, **214** have a FrontierRL Lean submission and **3** have an answer published elsewhere. Another **8** have external claims awaiting proof review. Seven are preprints. [FRL-295](questions/FRL-295/v2/) records an AI-generated report in the same catalogue category. It has no FrontierRL proof. The original question files preserve the literature review at the time of each revision.

## FrontierRL solutions

These submissions include partial results and answers under explicit assumptions. Lean checked the named propositions. Each article identifies the questions that remain open. **Human technical review is pending.** Each entry separates the result from prior work and identifies the scope of the formal proof. We make no claim of priority.

[Submissions index](data/submissions.json) · [Check the proofs](VERIFICATION.md) · [Submit a solution](skills/submit-rl-solution/SKILL.md) · [Report earlier work](CONTRIBUTING.md)

[All submissions, summaries and proof links](solutions/)

### Recent submissions

[**FRL-643 · Can a polynomial-time online controller achieve square-root regret on unknown bilinear or adversarially switched linear dynamical systems?**](solutions/FRL-643/v1/) · A uniform square-root guarantee fails when the comparator knows the modes. In a separate bilinear example even a known, contractive zero-input plant poses a hard planning problem.

The manuscript proposes sharp rates for two hidden scalar modes and a reduction from approximating maximum cut to low regret in a noisy bilinear system.

[One-pager](solutions/FRL-643/v1/summary.md) · [Paper](solutions/FRL-643/v1/manuscript.md) · [Lean](solutions/FRL-643/v1/lean/Solution.lean) · [Prior work](solutions/FRL-643/v1/review/literature.md)

[**FRL-642 · Can model-free continuous-time q-learning achieve non-asymptotic sublinear regret on general nonlinear controlled diffusions?**](solutions/FRL-642/v1/) · The optimal advantage can support learning from whole episodes. A small parameter count for the diffusion alone gives no such guarantee.

The manuscript proposes matching regret bounds up to logarithms under linear optimal advantage and specified weak smoothness. A change of clock hides action effects even from an exact final payoff.

[One-pager](solutions/FRL-642/v1/summary.md) · [Paper](solutions/FRL-642/v1/manuscript.md) · [Lean](solutions/FRL-642/v1/lean/Solution.lean) · [Prior work](solutions/FRL-642/v1/review/literature.md)

[**FRL-149 · Which resolute shifts come from one stationary reward?**](solutions/FRL-149/v1/) · Characterization. A prescribed shift is realizable exactly when its change from time zero equals the successor-weighted continuation drift for every action.

Lean checks the local test and the classification of initial slices for a finite recursion with bounded survival. The manuscript proves the translation from the stochastic process and the refinements for exponential discounting, support and discount windows. The 2026 journal version of Skalse and Abate has not been read.

[One-pager](solutions/FRL-149/v1/summary.md) · [Paper](solutions/FRL-149/v1/manuscript.md) · [Lean](solutions/FRL-149/v1/lean/Solution.lean) · [Prior work](solutions/FRL-149/v1/review/literature.md)

[**FRL-156 · Exact action values need not identify the kernel for goal-dependent policies**](solutions/FRL-156/v1/) · Disproof. Two different transition laws on three states give the same exact action values for every state, first action and goal in an open set, under one policy that depends on the goal.

Lean checks the finite counterexample and the uniqueness of its action values. The manuscript proves the link to expected returns, a version on the real line with atomic transition laws and a five-state version for every real goal. Optimal goal-dependent policies on infinite state spaces are not settled.

[One-pager](solutions/FRL-156/v1/summary.md) · [Paper](solutions/FRL-156/v1/manuscript.md) · [Lean](solutions/FRL-156/v1/lean/Solution.lean) · [Prior work](solutions/FRL-156/v1/review/literature.md)

[**FRL-150 · Can policy iteration cycle when it regroups similar states?**](solutions/FRL-150/v1/) · Yes. Policy iteration that rebuilds its state groups in every round can switch between two policies forever, for every number of metric steps and also with the exact metric.

Lean checks a two-state family for every finite number of metric steps and one three-state model for 18 or more steps and the exact metric. The convergence of the metrics and the smallest cycling depth are shown outside Lean. The result does not say how often such cycles occur.

[One-pager](solutions/FRL-150/v1/summary.md) · [Paper](solutions/FRL-150/v1/manuscript.md) · [Lean](solutions/FRL-150/v1/lean/Solution.lean) · [Prior work](solutions/FRL-150/v1/review/literature.md)

[**FRL-148 · Can a small change in dynamics and constraints expose a hidden reward difference?**](solutions/FRL-148/v1/) · Proof. Yes, for every source instance. Two rewards that explain the same expert can prescribe different behavior after an arbitrarily small change of the task.

Lean checks the statement as posed, and a stronger version with one fixed pair of rewards when the expert lies in the interior of the regularizer domain. The change is in the transition law. The limits can stay the same. Nothing is claimed for every bounded class of rewards.

[One-pager](solutions/FRL-148/v1/summary.md) · [Paper](solutions/FRL-148/v1/manuscript.md) · [Lean](solutions/FRL-148/v1/lean/Solution.lean) · [Prior work](solutions/FRL-148/v1/review/literature.md)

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
|FRL-001|[Do realizability and coverage suffice for online exploration?](questions/FRL-001/v3/)|Exploration|Preprint claim|
|FRL-002|[What does partial observability cost in episodes?](questions/FRL-002/v2/)|Partial observability|Open question|
|FRL-003|[Must longer horizons cost more episodes?](questions/FRL-003/v2/)|Planning|Published elsewhere|
|FRL-004|[How much faster can a larger team of walks cover a chain?](questions/FRL-004/v2/)|Markov chains|Conjecture|
|FRL-005|[What sets the speed of softmax policy gradient?](questions/FRL-005/v3/)|Optimization|Open question|
|FRL-006|[Do individual policy ratios suffice for quadratic accuracy scaling?](questions/FRL-006/v2/)|Exploration|Open question|
|FRL-007|[What is the price of an escape action?](questions/FRL-007/v2/)|Planning|Open question|
|FRL-008|[Can a small domain preserve the transductive advantage?](questions/FRL-008/v2/)|Learning theory|Open question|
|FRL-009|[How many observations suffice to estimate the pseudo-spectral gap?](questions/FRL-009/v2/)|Markov chains|Open question|
|FRL-010|[How much coverage do hybrid resets need?](questions/FRL-010/v2/)|Exploration|Open question|
|FRL-011|[Can a fixed rollout length replace a fixed team size?](questions/FRL-011/v2/)|Markov chains|Conjecture|
|FRL-012|[How hard is it to compete with fast goal-reaching policies?](questions/FRL-012/v2/)|Planning|Open question|
|FRL-013|[Is there a sharp constant for transductive mistakes?](questions/FRL-013/v2/)|Learning theory|Open question|
|FRL-014|[How many bits must a controller remember?](questions/FRL-014/v1/)|Partial observability|[Lean submission](solutions/FRL-014/v1/)|
|FRL-015|[Can an observable POMDP be learned with fewer episodes?](questions/FRL-015/v1/)|Partial observability|Open question|
|FRL-016|[Can regret grow as the square root of episodes in latent MDPs?](questions/FRL-016/v1/)|Partial observability|Open question|
|FRL-017|[Can we decide the exact chance of reaching a goal?](questions/FRL-017/v1/)|Planning|Open question|
|FRL-018|[Does covering an optimal policy reduce the price of Bellman error?](questions/FRL-018/v1/)|Learning theory|Open question|
|FRL-019|[Is latent coverage enough to learn from rich observations?](questions/FRL-019/v1/)|Exploration|Open question|
|FRL-020|[Can the latent state count disappear from the episode bound?](questions/FRL-020/v1/)|Exploration|Open question|
|FRL-021|[Can efficient imitation use fewer queries and rollouts together?](questions/FRL-021/v1/)|Learning theory|Open question|
|FRL-022|[Does QV-learning converge as the policy turns greedy?](questions/FRL-022/v1/)|Optimization|[Lean submission](solutions/FRL-022/v1/)|
|FRL-023|[Can a different learning-rate schedule beat the Q-learning lower bound?](questions/FRL-023/v1/)|Optimization|[Lean submission](solutions/FRL-023/v1/)|
|FRL-024|[Do tied optimal actions prevent convergence of the modified actor?](questions/FRL-024/v1/)|Optimization|[Lean submission](solutions/FRL-024/v1/)|
|FRL-025|[Does a mixing bound control spectral concentration after twice as many steps?](questions/FRL-025/v1/)|Successor representations|[Lean submission](solutions/FRL-025/v1/)|
|FRL-026|[When can a sphere represent future states exactly?](questions/FRL-026/v1/)|Successor representations|[Lean submission](solutions/FRL-026/v1/)|
|FRL-027|[Can a learner reconsider its task after every step and keep the regret bound?](questions/FRL-027/v1/)|Successor representations|[Lean submission](solutions/FRL-027/v1/)|
|FRL-028|[Can a learner do without the identity of the updated spin?](questions/FRL-028/v1/)|Partial observability|Open question|
|FRL-029|[Can a controller learn without seeing the strength of a disturbance?](questions/FRL-029/v1/)|Partial observability|Open question|
|FRL-030|[Can a greedy update after repeated excursions ever hurt the baseline?](questions/FRL-030/v1/)|Optimization|[Lean submission](solutions/FRL-030/v1/)|
|FRL-031|[Can one policy match an expert’s visitation probabilities at every step?](questions/FRL-031/v1/)|Imitation learning|[Lean submission](solutions/FRL-031/v1/)|
|FRL-032|[Can behavior cloning learn efficiently when every mistake is cheap?](questions/FRL-032/v1/)|Imitation learning|[Lean submission](solutions/FRL-032/v1/)|
|FRL-033|[When does information about past actions preserve optimal action values?](questions/FRL-033/v1/)|Representation learning|[Lean submission](solutions/FRL-033/v1/)|
|FRL-034|[When can prediction without action labels preserve optimal action values?](questions/FRL-034/v1/)|Representation learning|[Lean submission](solutions/FRL-034/v1/)|
|FRL-035|[Can fine-tuning avoid the extra cost of learning where to explore?](questions/FRL-035/v1/)|Exploration|Open question|
|FRL-036|[Does checking a few possible goals require quadratic exploration?](questions/FRL-036/v1/)|Imitation learning|Conjecture|
|FRL-037|[Can a planner handle randomness with just a few actions?](questions/FRL-037/v1/)|Planning|Open question|
|FRL-038|[How often must a learner ask an expert what to do?](questions/FRL-038/v2/)|Imitation learning|Preprint claim|
|FRL-039|[How many episodes certify a good hierarchy of skills?](questions/FRL-039/v2/)|Exploration|Open question|
|FRL-040|[How fast do skill values converge when updates are uneven?](questions/FRL-040/v1/)|Optimization|Open question|
|FRL-041|[When is a fading memory enough to predict future rewards?](questions/FRL-041/v1/)|Partial observability|Open question|
|FRL-042|[How large a learning rate can TD prediction safely use?](questions/FRL-042/v1/)|Optimization|Open question|
|FRL-043|[Can occasional control make exploration take linear time?](questions/FRL-043/v1/)|Exploration|Open question|
|FRL-044|[Does a little steering beat quadratic time on every graph?](questions/FRL-044/v1/)|Exploration|Conjecture|
|FRL-045|[Can an agent learn temporal goals with no fixed deadline?](questions/FRL-045/v1/)|Planning|Published elsewhere|
|FRL-046|[Can one trajectory give exponential tails without reversibility?](questions/FRL-046/v1/)|Markov chains|Published elsewhere|
|FRL-047|[Can policy iteration visit all 27 policies?](questions/FRL-047/v1/)|Optimization|Open question|
|FRL-048|[How fast does more memory help distinguish two coins?](questions/FRL-048/v1/)|Partial observability|Open question|
|FRL-049|[When does softmax policy gradient find the best action?](questions/FRL-049/v1/)|Optimization|Open question|
|FRL-050|[Can a learner find a best arm without losing a logarithm?](questions/FRL-050/v1/)|Exploration|[Lean submission](solutions/FRL-050/v1/)|
|FRL-051|[Can we learn an expert’s rewards efficiently despite random transitions?](questions/FRL-051/v1/)|Imitation learning|[Lean submission](solutions/FRL-051/v1/)|
|FRL-052|[Can offline learning achieve a cubic horizon cost with linear features?](questions/FRL-052/v1/)|Learning theory|[Lean submission](solutions/FRL-052/v1/)|
|FRL-053|[How does the length of a preview change the cost of learning?](questions/FRL-053/v1/)|Exploration|Open question|
|FRL-054|[Is choosing the best scores beyond a planning window NP-hard?](questions/FRL-054/v1/)|Planning|[Lean submission](solutions/FRL-054/v1/)|
|FRL-055|[Can a short-memory agent beat the necklace policy?](questions/FRL-055/v1/)|Partial observability|Conjecture|
|FRL-056|[Can a controller tell when good decisions also teach it enough?](questions/FRL-056/v1/)|Exploration|Open question|
|FRL-057|[How much can changing action sets cost a shared representation?](questions/FRL-057/v1/)|Representation learning|Conjecture|
|FRL-058|[What do extra actions cost when two training runs must agree?](questions/FRL-058/v1/)|Learning theory|Open question|
|FRL-059|[How much can corrupted preferences distort an equilibrium?](questions/FRL-059/v1/)|Learning theory|Open question|
|FRL-060|[Can players learn an equilibrium by processing rewards as they arrive?](questions/FRL-060/v1/)|Optimization|Open question|
|FRL-061|[When is a Gaussian approximation accurate for Q-learning?](questions/FRL-061/v1/)|Optimization|Open question|
|FRL-062|[Can a constrained learner save a factor of the effective horizon?](questions/FRL-062/v1/)|Planning|Open question|
|FRL-063|[How much can occasional steering increase visits to a rare state?](questions/FRL-063/v1/)|Exploration|Conjecture|
|FRL-064|[Is a cycle as slow as any regular graph for parallel exploration?](questions/FRL-064/v1/)|Markov chains|Conjecture|
|FRL-065|[Can the fastest walk mix with just one logarithmic factor?](questions/FRL-065/v1/)|Markov chains|Open question|
|FRL-066|[Can ordinary mixing time bound visits to a rare set under steering?](questions/FRL-066/v1/)|Markov chains|Conjecture|
|FRL-067|[Do parallel walks still speed up coverage without reversibility?](questions/FRL-067/v1/)|Markov chains|Open question|
|FRL-068|[How much data reveals the long-run variance of rewards?](questions/FRL-068/v1/)|Markov chains|[Lean submission](solutions/FRL-068/v1/)|
|FRL-069|[How much do repeated demonstrations reveal about hidden rewards?](questions/FRL-069/v1/)|Imitation learning|Open question|
|FRL-070|[Must greedy preference learning pay an exponential cost?](questions/FRL-070/v1/)|Learning theory|[Lean submission](solutions/FRL-070/v1/)|
|FRL-071|[How many noisy payoffs reveal which actions an equilibrium uses?](questions/FRL-071/v1/)|Learning theory|Open question|
|FRL-072|[Can independent players learn a strict equilibrium at the optimal rate?](questions/FRL-072/v1/)|Learning theory|Open question|
|FRL-073|[Does Thompson sampling stay fast when a game has several equilibria?](questions/FRL-073/v1/)|Learning theory|Open question|
|FRL-074|[Can a grid planner beat a factor of 1.5 with fewer robots?](questions/FRL-074/v1/)|Planning|Open question|
|FRL-075|[Can a few robots take optimal routes through any grid maze?](questions/FRL-075/v1/)|Planning|Conjecture|
|FRL-076|[How hard is it to tell whether every step of a plan could be necessary?](questions/FRL-076/v1/)|Planning|Open question|
|FRL-077|[Can a learner handle long memory when hidden states are noisy?](questions/FRL-077/v1/)|Partial observability|Open question|
|FRL-078|[How much does a longer episode cost when the dynamics are smooth?](questions/FRL-078/v1/)|Learning theory|Open question|
|FRL-079|[How long does quantile TD take to approach its target?](questions/FRL-079/v1/)|Optimization|Open question|
|FRL-080|[When does a fixed learning rate leave a square-root bias?](questions/FRL-080/v1/)|Optimization|[Lean submission](solutions/FRL-080/v1/)|
|FRL-081|[Can reusing the same trajectories save a horizon factor in policy evaluation?](questions/FRL-081/v1/)|Learning theory|Open question|
|FRL-082|[Can an offline learner use trajectories from a mix of policies?](questions/FRL-082/v1/)|Learning theory|Open question|
|FRL-083|[Can imitation avoid a horizon penalty if the model fits the expert’s values?](questions/FRL-083/v1/)|Imitation learning|Open question|
|FRL-084|[Can an efficient learner match optimal regret with one score per episode?](questions/FRL-084/v1/)|Learning theory|[Lean submission](solutions/FRL-084/v1/)|
|FRL-085|[How many recordings suffice when two players act almost alike?](questions/FRL-085/v1/)|Representation learning|Open question|
|FRL-086|[Which predictive features can remain stable despite being suboptimal?](questions/FRL-086/v1/)|Representation learning|[Lean submission](solutions/FRL-086/v1/)|
|FRL-087|[Do optimal action values suffice when a short history reveals the state?](questions/FRL-087/v1/)|Partial observability|Open question|
|FRL-088|[Can a learner exploit Euclidean separation of beliefs about hidden states?](questions/FRL-088/v1/)|Partial observability|Open question|
|FRL-089|[Can short observation sequences make planning efficient?](questions/FRL-089/v1/)|Partial observability|Open question|
|FRL-090|[Can players plan an equilibrium efficiently with informative private signals?](questions/FRL-090/v1/)|Partial observability|Open question|
|FRL-091|[Does revealing a learner’s random draws make limited memory more costly?](questions/FRL-091/v1/)|Learning theory|Open question|
|FRL-092|[Can a fixed search order keep up with adaptive navigation?](questions/FRL-092/v1/)|Planning|Conjecture|
|FRL-093|[How far should a traveler trust a forecast of road closures?](questions/FRL-093/v1/)|Planning|Conjecture|
|FRL-094|[Does tree search error grow only linearly with depth?](questions/FRL-094/v1/)|Planning|Conjecture|
|FRL-095|[How fast can a fixed search budget reveal the best first move?](questions/FRL-095/v1/)|Planning|Open question|
|FRL-096|[Can a few agents take optimal routes through any tree?](questions/FRL-096/v1/)|Planning|Conjecture|
|FRL-097|[Can a player compute its best long-run payoff against Hedge?](questions/FRL-097/v1/)|Planning|Open question|
|FRL-098|[Can random tie-breaking still make double oracle take exponential time?](questions/FRL-098/v1/)|Optimization|Open question|
|FRL-099|[Can a fast learner keep square-root regret when opposing moves are hidden?](questions/FRL-099/v1/)|Learning theory|Open question|
|FRL-100|[How small can swap regret be with one loss observation per round?](questions/FRL-100/v1/)|Learning theory|Open question|
|FRL-101|[Can optimistic gradient descent compete with nonconvex proximal maps?](questions/FRL-101/v1/)|Optimization|Open question|
|FRL-102|[Can linear features give square-root regret and constraint violation?](questions/FRL-102/v1/)|Learning theory|Open question|
|FRL-103|[Can adaptive control compete with the best safe policy?](questions/FRL-103/v1/)|Learning theory|Open question|
|FRL-104|[Can a learner control coupled coordinates safely with square-root regret?](questions/FRL-104/v1/)|Learning theory|Open question|
|FRL-105|[What does it cost to preserve an offline recommendation score?](questions/FRL-105/v1/)|Learning theory|Open question|
|FRL-106|[Can efficient fine-tuning work with poorly conditioned features?](questions/FRL-106/v1/)|Learning theory|Open question|
|FRL-107|[Can a nonlinear learner explore in a number of deployments linear in the horizon?](questions/FRL-107/v1/)|Exploration|Open question|
|FRL-108|[Can low V-type Bellman eluder dimension give square-root regret?](questions/FRL-108/v1/)|Exploration|Open question|
|FRL-109|[Which feedback graphs keep early exploration costs low?](questions/FRL-109/v2/)|Exploration|Preprint claim|
|FRL-110|[Can one agent learn periodic control without resets?](questions/FRL-110/v1/)|Exploration|Open question|
|FRL-111|[Can an agent learn its own features and keep square-root regret?](questions/FRL-111/v1/)|Representation learning|Open question|
|FRL-112|[Can average-reward TD diverge almost surely with a global clock?](questions/FRL-112/v1/)|Optimization|Open question|
|FRL-113|[Can mixing give a fourth-power bound for synchronous Q-learning?](questions/FRL-113/v1/)|Optimization|Open question|
|FRL-114|[How fast does softmax policy gradient learn without a fixed budget?](questions/FRL-114/v1/)|Optimization|Open question|
|FRL-115|[How fast can a mean-field policy gradient approach optimal return?](questions/FRL-115/v1/)|Optimization|Open question|
|FRL-116|[When does signed trajectory regret preserve the free-energy law?](questions/FRL-116/v1/)|Learning theory|Open question|
|FRL-117|[Can deep TD converge from a wide neighborhood without projecting its weights?](questions/FRL-117/v1/)|Optimization|Conjecture|
|FRL-118|[Can a policy oracle learn at the square-root rate from duels alone?](questions/FRL-118/v1/)|Learning theory|Open question|
|FRL-119|[Can one batch of trajectory comparisons avoid the extra dimension cost?](questions/FRL-119/v1/)|Learning theory|Open question|
|FRL-120|[Which rewards rank every feasible trajectory the same way?](questions/FRL-120/v1/)|Learning theory|[Lean submission](solutions/FRL-120/v1/)|
|FRL-121|[Does choosing clips after an episode improve reward learning?](questions/FRL-121/v1/)|Learning theory|Open question|
|FRL-122|[Can a learner train both levels of an option hierarchy without a coverage penalty?](questions/FRL-122/v1/)|Learning theory|Open question|
|FRL-123|[Does first-visit Monte Carlo control converge at high discounts?](questions/FRL-123/v1/)|Learning theory|[Lean submission](solutions/FRL-123/v1/)|
|FRL-124|[How fast can linear SARSA approach a bounded region without projection?](questions/FRL-124/v1/)|Optimization|Open question|
|FRL-125|[How fast does emphatic TD learn with its full trace?](questions/FRL-125/v1/)|Learning theory|Open question|
|FRL-126|[Can an algorithm recognize a high limit-superior average reward?](questions/FRL-126/v1/)|Partial observability|Open question|
|FRL-127|[Can occasional glimpses of the state make an exact reward threshold decidable?](questions/FRL-127/v1/)|Partial observability|Open question|
|FRL-128|[Can the gradient certify optimal control from a finite input and output history?](questions/FRL-128/v1/)|Optimization|Open question|
|FRL-129|[Can one noisy record identify an explosive system’s input response?](questions/FRL-129/v1/)|Partial observability|Open question|
|FRL-130|[Can a fast estimator attain the best error rate for sparse dynamics?](questions/FRL-130/v1/)|Learning theory|Open question|
|FRL-131|[When does one way of intervening always earn at least as much as another?](questions/FRL-131/v1/)|Planning|Open question|
|FRL-132|[Does convergence of game values let players earn their payoff steadily?](questions/FRL-132/v1/)|Planning|[Lean submission](solutions/FRL-132/v1/)|
|FRL-133|[Can a player in the Big Match beat the log-log memory bound?](questions/FRL-133/v1/)|Planning|Open question|
|FRL-134|[How hard is reaching a goal by pulling blocks that can fall?](questions/FRL-134/v1/)|Planning|Open question|
|FRL-135|[Can a planner efficiently decide whether every passage can be crossed on one trip?](questions/FRL-135/v1/)|Planning|Open question|
|FRL-136|[Can a planner efficiently find a simple grid path through required vertices?](questions/FRL-136/v1/)|Planning|Open question|
|FRL-137|[Does avoiding immediate reversals make random goals quicker to reach?](questions/FRL-137/v1/)|Markov chains|Conjecture|
|FRL-138|[Do two reset points minimize mean Brownian search time?](questions/FRL-138/v1/)|Planning|Conjecture|
|FRL-139|[What does a learner lose when it sees only the exact episode total?](questions/FRL-139/v1/)|Learning theory|[Lean submission](solutions/FRL-139/v1/)|
|FRL-140|[Can a learner predict a long computation from polylogarithmically many state labels?](questions/FRL-140/v1/)|Learning theory|[Lean submission](solutions/FRL-140/v1/)|
|FRL-141|[Can horizon-free regret avoid a polynomial cost in the early episodes?](questions/FRL-141/v2/)|Learning theory|Preprint claim|
|FRL-142|[Can an efficient learner save samples by comparing policies?](questions/FRL-142/v1/)|Exploration|Open question|
|FRL-143|[Can a posterior test replace scheduled exploration?](questions/FRL-143/v1/)|Exploration|Conjecture|
|FRL-144|[Does satisficing Thompson sampling attain square-root regret?](questions/FRL-144/v1/)|Exploration|Conjecture|
|FRL-145|[Does good coverage make clipped fine-tuning efficient?](questions/FRL-145/v1/)|Optimization|[Lean submission](solutions/FRL-145/v1/)|
|FRL-146|[Can a learner estimate one return without paying for the full function class?](questions/FRL-146/v1/)|Learning theory|Open question|
|FRL-147|[Can offline policy learning adapt when every model class is incomplete?](questions/FRL-147/v1/)|Learning theory|Open question|
|FRL-148|[Can a small change in dynamics and constraints expose a hidden reward difference?](questions/FRL-148/v1/)|Imitation learning|[Lean submission](solutions/FRL-148/v1/)|
|FRL-149|[Which shifts of time-dependent choice scores can a stationary reward realize?](questions/FRL-149/v1/)|Imitation learning|[Lean submission](solutions/FRL-149/v1/)|
|FRL-150|[Can policy iteration cycle when it regroups similar states?](questions/FRL-150/v1/)|Representation learning|[Lean submission](solutions/FRL-150/v1/)|
|FRL-151|[Can refining a bisimilarity explanation take exponentially many updates?](questions/FRL-151/v1/)|Planning|Conjecture|
|FRL-152|[Can short observation tests make hidden-state learning quasipolynomial?](questions/FRL-152/v1/)|Partial observability|Open question|
|FRL-153|[How many Gaussian perturbations let an ensemble match linear UCB?](questions/FRL-153/v1/)|Exploration|Open question|
|FRL-154|[Can a safe learner match the square-root dependence on the state count?](questions/FRL-154/v1/)|Exploration|Open question|
|FRL-155|[Can a learner ignore distractions that persist across steps?](questions/FRL-155/v2/)|Representation learning|Open question|
|FRL-156|[Can values for different goals reveal the transition law?](questions/FRL-156/v1/)|Representation learning|[Lean submission](solutions/FRL-156/v1/)|
|FRL-157|[Is choosing shortcuts that minimize cover time NP-hard?](questions/FRL-157/v1/)|Exploration|Conjecture|
|FRL-158|[Can the same local shortcut help on one map and hurt on another?](questions/FRL-158/v1/)|Markov chains|[Lean submission](solutions/FRL-158/v1/)|
|FRL-159|[When do skill values converge if they also set switching costs?](questions/FRL-159/v1/)|Optimization|Open question|
|FRL-160|[Can exploration before seeing any rewards avoid a burn-in cost?](questions/FRL-160/v1/)|Exploration|[Lean submission](solutions/FRL-160/v1/)|
|FRL-161|[Can each hidden context cost just one factor of the state–action count?](questions/FRL-161/v1/)|Partial observability|Open question|
|FRL-162|[How hard is testing a hidden Markov model for identifiability?](questions/FRL-162/v1/)|Partial observability|Open question|
|FRL-163|[Can noisy imitation avoid a cost for each candidate policy?](questions/FRL-163/v1/)|Imitation learning|[Lean submission](solutions/FRL-163/v1/)|
|FRL-164|[Can efficient value-based imitation learn a stationary policy?](questions/FRL-164/v1/)|Imitation learning|Open question|
|FRL-165|[Can projected gradient find the best two-layer predictor?](questions/FRL-165/v1/)|Optimization|Open question|
|FRL-166|[Can a finite-state generator match a static prediction codebook?](questions/FRL-166/v1/)|Representation learning|Open question|
|FRL-167|[What determines regret with hidden rewards and a continuum of actions?](questions/FRL-167/v1/)|Learning theory|Open question|
|FRL-168|[Can delayed bandit reports cost only one logarithmic factor in the number of arms?](questions/FRL-168/v1/)|Learning theory|Open question|
|FRL-169|[Does learning the dynamics cost extra when actions compete in pairs?](questions/FRL-169/v1/)|Learning theory|Open question|
|FRL-170|[How large must a group be to expose a failure of synchronization?](questions/FRL-170/v1/)|Planning|Conjecture|
|FRL-171|[Is safety decidable when a state distribution must avoid the boundary?](questions/FRL-171/v1/)|Planning|Conjecture|
|FRL-172|[How does mixing time limit linear TD learning?](questions/FRL-172/v1/)|Learning theory|Open question|
|FRL-173|[Do online gated eligibility traces converge?](questions/FRL-173/v1/)|Optimization|Open question|
|FRL-174|[Can Q-learning certify when to refresh its frozen target?](questions/FRL-174/v1/)|Optimization|Open question|
|FRL-175|[Can easy examples teach long paths in a mixed curriculum?](questions/FRL-175/v1/)|Optimization|Conjecture|
|FRL-176|[Can softmax policy gradient keep its regret coefficient at larger steps?](questions/FRL-176/v2/)|Optimization|Preprint claim|
|FRL-177|[Which finite return statistics have exact Bellman recursions?](questions/FRL-177/v1/)|Representation learning|[Lean submission](solutions/FRL-177/v1/)|
|FRL-178|[Does the cost of learning rewards grow quadratically with the state count?](questions/FRL-178/v1/)|Imitation learning|Open question|
|FRL-179|[Can a low-memory bandit get square-root regret with high probability?](questions/FRL-179/v1/)|Learning theory|Open question|
|FRL-180|[How precisely can one trajectory reveal the average mixing time?](questions/FRL-180/v1/)|Markov chains|Open question|
|FRL-181|[Can remembering a direction give a square-root gain in spectral gap?](questions/FRL-181/v1/)|Markov chains|Conjecture|
|FRL-182|[Does Zig-Zag sampling attain its limiting rate on Student-t targets?](questions/FRL-182/v1/)|Markov chains|Open question|
|FRL-183|[Can we compute the query growth rate of a recursive decision tree?](questions/FRL-183/v1/)|Planning|Open question|
|FRL-184|[Does Exp3 keep payoff estimates nearly unbiased in tree search?](questions/FRL-184/v1/)|Planning|Conjecture|
|FRL-185|[Does side-view Sokoban with gravity have polynomial-size certificates?](questions/FRL-185/v1/)|Planning|Open question|
|FRL-186|[Do reachability games admit pure memoryless subgame-perfect equilibria?](questions/FRL-186/v1/)|Planning|Open question|
|FRL-187|[How hard is it to combine safety and reachability goals?](questions/FRL-187/v1/)|Planning|Open question|
|FRL-188|[Must players take turns changing their top action in a stable cycle?](questions/FRL-188/v1/)|Optimization|Conjecture|
|FRL-189|[When can learning rules anticipate each other exactly?](questions/FRL-189/v1/)|Optimization|Open question|
|FRL-190|[Can independent learners match coordinated learning under a shared budget?](questions/FRL-190/v1/)|Learning theory|Open question|
|FRL-191|[Can online RL learn efficiently when every policy has linear action values?](questions/FRL-191/v2/)|Learning theory|Preprint claim|
|FRL-192|[Can value iteration tolerate signed Bellman errors without replaying policies?](questions/FRL-192/v1/)|Exploration|Open question|
|FRL-193|[How does capping the replay buffer change Q-learning’s convergence rate?](questions/FRL-193/v1/)|Learning theory|Open question|
|FRL-194|[Does the ordinary cross-entropy update reach optimal action values?](questions/FRL-194/v1/)|Optimization|[Lean submission](solutions/FRL-194/v1/)|
|FRL-195|[Can two decisions predict how memory changes success on long episodes?](questions/FRL-195/v1/)|Learning theory|Conjecture|
|FRL-196|[Can slower step-size decay make any gain work in average-reward Q-learning?](questions/FRL-196/v1/)|Learning theory|Conjecture|
|FRL-197|[Can averaging remove the penalty for using two learning rates?](questions/FRL-197/v1/)|Optimization|Open question|
|FRL-198|[Can a learner under Markov noise get a tighter error bound at every step?](questions/FRL-198/v1/)|Markov chains|Open question|
|FRL-199|[Can linear-time learning attain square-root regret with average rewards?](questions/FRL-199/v1/)|Learning theory|Open question|
|FRL-200|[Can an efficient learner gather evidence for a near-optimal policy at the best rate?](questions/FRL-200/v1/)|Exploration|Open question|
|FRL-201|[Can learning from trajectory comparisons avoid the extra horizon cost?](questions/FRL-201/v1/)|Learning theory|Open question|
|FRL-202|[How much do many optimal actions help when the data are uneven?](questions/FRL-202/v2/)|Learning theory|[Lean submission](solutions/FRL-202/v1/)|
|FRL-203|[How much can extra responses reduce the data needed to match several rewards at once?](questions/FRL-203/v1/)|Imitation learning|Open question|
|FRL-204|[Does an arbitrary start make the next state harder to predict?](questions/FRL-204/v1/)|Markov chains|Open question|
|FRL-205|[Must a uniquely ergodic filter have a rank-one observation limit?](questions/FRL-205/v1/)|Markov chains|Open question|
|FRL-206|[Can a densely perturbed hidden cycle be learned from a few colors?](questions/FRL-206/v1/)|Partial observability|Open question|
|FRL-207|[How hard is reaching a goal when observations track each possible state?](questions/FRL-207/v1/)|Planning|Open question|
|FRL-208|[How hard is POMDP planning when the horizon is written in binary?](questions/FRL-208/v1/)|Planning|Open question|
|FRL-209|[Can we decide bisimilarity of two state distributions in polynomial time?](questions/FRL-209/v1/)|Representation learning|Open question|
|FRL-210|[How many reconstruction steps let latent feedback stabilize the original system?](questions/FRL-210/v1/)|Representation learning|Open question|
|FRL-211|[How early can a control certificate fail as the cost limit rises?](questions/FRL-211/v1/)|Optimization|Open question|
|FRL-212|[With two suppliers, does the bias span grow at most linearly with delivery time?](questions/FRL-212/v1/)|Markov chains|Open question|
|FRL-213|[Can planning for every goal share work when action discounts vary?](questions/FRL-213/v1/)|Planning|Open question|
|FRL-214|[Can DONQ-learning keep its expected regret rate with high probability?](questions/FRL-214/v1/)|Learning theory|Open question|
|FRL-215|[Can posterior sampling keep policy regret low against an adapting opponent?](questions/FRL-215/v1/)|Partial observability|Open question|
|FRL-216|[Does visit-based exploration approach equilibrium in zero-sum games?](questions/FRL-216/v1/)|Learning theory|Open question|
|FRL-217|[Can fixed-step natural policy gradient beat a quadratic horizon cost?](questions/FRL-217/v1/)|Optimization|Open question|
|FRL-218|[Can a policy-gradient diffusion keep a larger step without paying more regret?](questions/FRL-218/v1/)|Optimization|Open question|
|FRL-219|[Can a learner use visible contexts to reach the square-root horizon bound?](questions/FRL-219/v1/)|Learning theory|Open question|
|FRL-220|[Can adaptive level sampling make the final policy nearly stationary?](questions/FRL-220/v2/)|Optimization|[Lean submission](solutions/FRL-220/v1/)|
|FRL-221|[Can the regret bound grow sublinearly in the number of possible dependency sets?](questions/FRL-221/v1/)|Learning theory|Open question|
|FRL-222|[Can reward-free exploration cover a Block MDP with fewer episodes?](questions/FRL-222/v1/)|Exploration|Open question|
|FRL-223|[Can one imitation rule learn quickly under either value model?](questions/FRL-223/v1/)|Imitation learning|Open question|
|FRL-224|[Can minimax imitation of an optimal expert scale linearly with horizon?](questions/FRL-224/v1/)|Imitation learning|Conjecture|
|FRL-225|[Can offline imitation learn faster with a nonconvex critic?](questions/FRL-225/v1/)|Imitation learning|Open question|
|FRL-226|[Can recursive reweighting avoid a class-size penalty under adaptive logging?](questions/FRL-226/v1/)|Learning theory|Open question|
|FRL-227|[Can offline policy learning keep its variance advantage without a horizon cost?](questions/FRL-227/v1/)|Learning theory|Conjecture|
|FRL-228|[Can a planner optimize a logged model without an extra state-count penalty?](questions/FRL-228/v1/)|Learning theory|Conjecture|
|FRL-229|[Can local policy updates match the optimal regret from statewise duels?](questions/FRL-229/v1/)|Learning theory|Open question|
|FRL-230|[How far must expert histories extend to rule out incompatible reward machines?](questions/FRL-230/v1/)|Learning theory|Open question|
|FRL-231|[How does the number of noisy sensor outcomes affect regret?](questions/FRL-231/v1/)|Partial observability|Open question|
|FRL-232|[Can a finite partition of beliefs guide near-optimal long-run control?](questions/FRL-232/v1/)|Partial observability|Open question|
|FRL-233|[Can a controller designed from sampled sensors achieve near-optimal average cost?](questions/FRL-233/v1/)|Partial observability|Open question|
|FRL-234|[Does the value of a Kalman observation have a continuous limit as discounting vanishes?](questions/FRL-234/v1/)|Partial observability|Conjecture|
|FRL-235|[Can one trajectory cover every state repeatedly without an extra logarithm?](questions/FRL-235/v1/)|Markov chains|Conjecture|
|FRL-236|[Can reversible identity testing keep its sample bound when stationary laws differ?](questions/FRL-236/v1/)|Markov chains|Open question|
|FRL-237|[Does gated Howard always finish in polynomially many updates?](questions/FRL-237/v1/)|Planning|Open question|
|FRL-238|[Can short optimal plans require superpolynomially many conjunctions?](questions/FRL-238/v1/)|Planning|Conjecture|
|FRL-239|[Can ghost-point diffusion maps recover Dirichlet eigenfunctions at a provable rate?](questions/FRL-239/v1/)|Representation learning|Open question|
|FRL-240|[Does predictive regret matching converge when the players update in turn?](questions/FRL-240/v1/)|Optimization|Open question|
|FRL-241|[Does optimistic fictitious play keep total regret bounded in every finite zero-sum game?](questions/FRL-241/v1/)|Learning theory|Open question|
|FRL-242|[Can smooth fictitious play approach exact equilibrium as exploration fades?](questions/FRL-242/v1/)|Learning theory|Open question|
|FRL-243|[Can one test whether every intervention target can matter in the same causal model?](questions/FRL-243/v1/)|Exploration|Open question|
|FRL-244|[Can a memory threshold make robust POMDP planning NP-complete?](questions/FRL-244/v1/)|Partial observability|Open question|
|FRL-245|[Can square-root regret survive forbidden transitions under noisy sensing?](questions/FRL-245/v1/)|Partial observability|Open question|
|FRL-246|[Can cubic preparation suffice to estimate the best return in a new context?](questions/FRL-246/v1/)|Learning theory|Open question|
|FRL-247|[Can a linear MDP learner keep square-root regret with very few feedback batches?](questions/FRL-247/v1/)|Learning theory|Open question|
|FRL-248|[Can log-log query batches estimate a policy’s action values?](questions/FRL-248/v1/)|Learning theory|Open question|
|FRL-249|[Can full-data evaluation match the independent-data rate under adaptive logging?](questions/FRL-249/v1/)|Learning theory|Open question|
|FRL-250|[Can adaptive exploration lower the regret exponent for a controlled diffusion?](questions/FRL-250/v1/)|Exploration|Open question|
|FRL-251|[Can online prediction lose less as the angular gap narrows?](questions/FRL-251/v1/)|Representation learning|Open question|
|FRL-252|[Can past observations give a reliable hint for unknown oscillatory modes?](questions/FRL-252/v1/)|Partial observability|Open question|
|FRL-253|[Can deeper minimax lookahead preserve infinitely many win probabilities?](questions/FRL-253/v1/)|Planning|Open question|
|FRL-254|[Can randomized search attain the priced-leaf certificate bound at every depth?](questions/FRL-254/v1/)|Planning|Open question|
|FRL-255|[Can solved searches teach where to restart Levin tree search?](questions/FRL-255/v1/)|Planning|Open question|
|FRL-256|[Does full-domain MaxMinLCB keep its anytime dueling-regret bound?](questions/FRL-256/v1/)|Exploration|Conjecture|
|FRL-257|[How do more choices affect regret for a person and an assistant learning together?](questions/FRL-257/v1/)|Learning theory|Open question|
|FRL-258|[Can players reach approximate equilibrium while near-best responders keep their policies?](questions/FRL-258/v1/)|Learning theory|Conjecture|
|FRL-259|[How fast does optimistic multiplicative weights first reach low exploitability?](questions/FRL-259/v1/)|Optimization|Open question|
|FRL-260|[Does a one-sided regret prediction keep returning to pure play?](questions/FRL-260/v1/)|Optimization|Conjecture|
|FRL-261|[Does sampled self-play reach one policy at high entropy?](questions/FRL-261/v1/)|Partial observability|Conjecture|
|FRL-262|[Does switching axes with positive probability make a walker revisit every site?](questions/FRL-262/v1/)|Exploration|Conjecture|
|FRL-263|[How fast can a walker discover new sites when it favors familiar edges?](questions/FRL-263/v1/)|Exploration|Open question|
|FRL-264|[Can choosing the less visited of two neighbors speed up grid coverage by an unbounded factor?](questions/FRL-264/v1/)|Exploration|Conjecture|
|FRL-265|[Can a fixed shortcut budget approximate the shortest average round trip?](questions/FRL-265/v1/)|Optimization|Open question|
|FRL-266|[Can agents pool experience at the task-dissimilarity threshold?](questions/FRL-266/v1/)|Exploration|Conjecture|
|FRL-267|[Can sequential bandits learn a shared subspace at the square-root transfer rate?](questions/FRL-267/v1/)|Representation learning|Open question|
|FRL-268|[Must the cost of sharing a policy grow linearly with the horizon?](questions/FRL-268/v1/)|Learning theory|Conjecture|
|FRL-269|[Can a learner efficiently match return distributions without knowing the reward?](questions/FRL-269/v1/)|Imitation learning|Open question|
|FRL-270|[How many outcome queries does fully on-policy language-model fine-tuning need?](questions/FRL-270/v1/)|Optimization|Open question|
|FRL-271|[Do extra bad arms force smaller steps for logarithmic policy-gradient regret?](questions/FRL-271/v2/)|Optimization|Preprint claim|
|FRL-272|[Can entropy-regularized policy identification pay only a quadratic horizon cost?](questions/FRL-272/v1/)|Exploration|Conjecture|
|FRL-273|[Can maximum trajectory entropy be learned at a cubic horizon rate?](questions/FRL-273/v1/)|Exploration|Conjecture|
|FRL-274|[Can visitation entropy be learned with an inverse-linear accuracy cost?](questions/FRL-274/v1/)|Exploration|Conjecture|
|FRL-275|[Can hindsight training stay near optimal when deterministic moves become slightly noisy?](questions/FRL-275/v1/)|Optimization|[Lean submission](solutions/FRL-275/v1/)|
|FRL-276|[Can local visitation imbalances control low-rank successor-measure error?](questions/FRL-276/v1/)|Successor representations|[Lean submission](solutions/FRL-276/v1/)|
|FRL-277|[Must ordinary equivariant learners mislearn sparsely labeled distances?](questions/FRL-277/v1/)|Representation learning|Open question|
|FRL-278|[How well can a reusable skill library approximate the smallest PAC cost bound?](questions/FRL-278/v1/)|Learning theory|Open question|
|FRL-279|[How closely can a planner match the best choice of general options?](questions/FRL-279/v1/)|Planning|Open question|
|FRL-280|[Can efficient multitask RL retain the regret advantage of shared Bellman representations?](questions/FRL-280/v1/)|Representation learning|Open question|
|FRL-281|[Can robust transfer tolerate a value gap that stays fixed as episodes get longer?](questions/FRL-281/v1/)|Learning theory|Conjecture|
|FRL-282|[Can learning a policy robust to small dynamics shifts avoid an extra horizon factor?](questions/FRL-282/v1/)|Learning theory|Conjecture|
|FRL-283|[Can a learner achieve square-root regret with unknown relevant state variables?](questions/FRL-283/v1/)|Exploration|Open question|
|FRL-284|[Can autonomous exploration avoid paying for branching near the discovery threshold?](questions/FRL-284/v1/)|Exploration|Open question|
|FRL-285|[Can one continuing trajectory match simulator sample complexity with unrestricted transitions?](questions/FRL-285/v1/)|Exploration|Open question|
|FRL-286|[How many moves are necessary to estimate every local reward?](questions/FRL-286/v1/)|Exploration|Open question|
|FRL-287|[Can stationary transitions give log-free minimax episodic regret?](questions/FRL-287/v1/)|Learning theory|Open question|
|FRL-288|[Can a linear MDP learner avoid a horizon penalty in polynomial time?](questions/FRL-288/v1/)|Learning theory|Open question|
|FRL-289|[Can a learner match the exact average-reward sample rate without knowing the bias span?](questions/FRL-289/v1/)|Learning theory|Open question|
|FRL-290|[Can average-reward learning avoid an extra state factor in early regret?](questions/FRL-290/v1/)|Learning theory|Conjecture|
|FRL-291|[Can average-reward learning attain the optimal sample rate with linear memory?](questions/FRL-291/v1/)|Learning theory|Open question|
|FRL-292|[Can a learner with only episode totals match the known-dynamics regret guarantee?](questions/FRL-292/v1/)|Learning theory|Open question|
|FRL-293|[Can block policy updates learn from one loss per episode with high probability?](questions/FRL-293/v1/)|Learning theory|Open question|
|FRL-294|[Can adversarial imitation reuse every past policy and still have vanishing regret?](questions/FRL-294/v1/)|Imitation learning|Open question|
|FRL-295|[Can linear coverage inequalities characterize safety under KL-regularized planning?](questions/FRL-295/v2/)|Learning theory|Preprint claim|
|FRL-296|[Is exact volumetric Borda policy selection NP-hard?](questions/FRL-296/v1/)|Planning|Conjecture|
|FRL-297|[Can weaker preference transitivity keep the cost of replicable duels quadratic?](questions/FRL-297/v1/)|Learning theory|Open question|
|FRL-298|[Can a fixed critic budget keep policy mirror descent stable?](questions/FRL-298/v1/)|Optimization|Open question|
|FRL-299|[Can shared controller weights learn at an inverse-linear rate?](questions/FRL-299/v1/)|Optimization|Conjecture|
|FRL-300|[Can momentum achieve a clean inverse-square learning curve?](questions/FRL-300/v1/)|Optimization|Open question|
|FRL-301|[Which bisimilarity distances stay continuous when the transition graph is fixed?](questions/FRL-301/v1/)|Markov chains|Open question|
|FRL-302|[At which beliefs can a finite-block forgetting bound vanish?](questions/FRL-302/v1/)|Partial observability|[Lean submission](solutions/FRL-302/v1/)|
|FRL-303|[Can a fixed ensemble track near-linear beliefs for arbitrarily long horizons?](questions/FRL-303/v1/)|Partial observability|Open question|
|FRL-304|[What is the sharp error in estimating weak hidden temporal dependence?](questions/FRL-304/v1/)|Partial observability|Open question|
|FRL-305|[Can two latent product mixtures be compared deterministically in polynomial time?](questions/FRL-305/v1/)|Learning theory|Open question|
|FRL-306|[How large is the statistical capacity of A* search performance?](questions/FRL-306/v1/)|Planning|Open question|
|FRL-307|[Can each wrong distance hint add only a constant to goal-search travel?](questions/FRL-307/v1/)|Planning|Conjecture|
|FRL-308|[Can a walker find the nth smallest heap key with linear travel?](questions/FRL-308/v1/)|Exploration|Open question|
|FRL-309|[What is the best randomized guarantee for exploring a weighted cycle?](questions/FRL-309/v1/)|Exploration|Open question|
|FRL-310|[Can a fixed sequence cover every edge of a dense port-symmetric graph in quartic time?](questions/FRL-310/v1/)|Exploration|Open question|
|FRL-311|[Can a one-pass learner identify the best arm at the instance-sensitive sample rate?](questions/FRL-311/v1/)|Exploration|Open question|
|FRL-312|[Can a one-pass bandit keep just one past arm and attain optimal expected regret?](questions/FRL-312/v1/)|Exploration|Open question|
|FRL-313|[Can a learner eliminate a few actions with optimal cumulative regret?](questions/FRL-313/v1/)|Exploration|Conjecture|
|FRL-314|[Can adaptive sampling universally beat equal allocation with three or more Bernoulli arms?](questions/FRL-314/v1/)|Exploration|[Lean submission](solutions/FRL-314/v1/)|
|FRL-315|[Can a fixed-budget best-arm learner match its optimal rate uniformly across instances?](questions/FRL-315/v1/)|Exploration|[Lean submission](solutions/FRL-315/v1/)|
|FRL-316|[Does the original LUCB1 stopping time have an exponential tail?](questions/FRL-316/v2/)|Exploration|[Lean submission](solutions/FRL-316/v1/)|
|FRL-317|[Can comparing ordinary sample means match the local optimal error exponent?](questions/FRL-317/v1/)|Exploration|[Lean submission](solutions/FRL-317/v1/)|
|FRL-318|[What is the exact regret-tail exponent for bounded nonparametric bandits?](questions/FRL-318/v1/)|Learning theory|[Lean submission](solutions/FRL-318/v1/)|
|FRL-319|[Does nested UCB keep logarithmic regret with three or more hidden arm types?](questions/FRL-319/v1/)|Exploration|[Lean submission](solutions/FRL-319/v1/)|
|FRL-320|[Does full-count Maillard sampling attain optimal regret for exponential rewards?](questions/FRL-320/v1/)|Exploration|[Lean submission](solutions/FRL-320/v1/)|
|FRL-321|[Can clipped Gaussian Thompson sampling attain both optimal regret rates?](questions/FRL-321/v2/)|Exploration|[Lean submission](solutions/FRL-321/v1/)|
|FRL-322|[Can feedback graphs give small-loss regret bounds with high probability?](questions/FRL-322/v1/)|Exploration|Open question|
|FRL-323|[Can Tsallis-INF exploit a persistent gap in cumulative losses?](questions/FRL-323/v1/)|Exploration|Open question|
|FRL-324|[Can bandits with switching costs retain the optimal stochastic gap dependence?](questions/FRL-324/v1/)|Exploration|Open question|
|FRL-325|[Can immediate signals neutralize reward delay while the best arm changes?](questions/FRL-325/v1/)|Learning theory|Conjecture|
|FRL-326|[Can a classification oracle exploit small losses in contextual bandits?](questions/FRL-326/v1/)|Learning theory|Open question|
|FRL-327|[Can a value oracle keep square-root regret against adaptive contextual losses?](questions/FRL-327/v1/)|Learning theory|Open question|
|FRL-328|[Can a contextual bandit exploit noise variance revealed after choosing?](questions/FRL-328/v1/)|Learning theory|Open question|
|FRL-329|[Which action-set geometries allow Thompson sampling to explore efficiently?](questions/FRL-329/v1/)|Exploration|Open question|
|FRL-330|[How does minimax regret depend on the number of structured arms?](questions/FRL-330/v1/)|Exploration|[Lean submission](solutions/FRL-330/v1/)|
|FRL-331|[Can ordinary posterior sampling attain minimax Bayesian regret from the first episode?](questions/FRL-331/v1/)|Exploration|Open question|
|FRL-332|[Can linear-memory episodic learning attain optimal regret from the first episode?](questions/FRL-332/v1/)|Exploration|Open question|
|FRL-333|[Can linear-memory continuing learning attain optimal discounted regret from the first step?](questions/FRL-333/v1/)|Exploration|Open question|
|FRL-334|[Can exploring the most uncertain trajectory match deliberate coverage?](questions/FRL-334/v1/)|Exploration|Open question|
|FRL-335|[Does the finite-horizon Gittins rule attain the exact logarithmic regret?](questions/FRL-335/v1/)|Exploration|[Lean submission](solutions/FRL-335/v1/)|
|FRL-336|[Can two possible reward means attain the worst Gaussian bandit risk?](questions/FRL-336/v1/)|Exploration|Conjecture|
|FRL-337|[Does ordinary Thompson sampling split identical Bernoulli arms randomly in the limit?](questions/FRL-337/v1/)|Exploration|Open question|
|FRL-338|[Can Thompson-style sampling achieve all three regret criteria for exponential-family bandits?](questions/FRL-338/v1/)|Exploration|Open question|
|FRL-339|[Can a regret-optimal bandit commit at the sharper logarithmic rate?](questions/FRL-339/v1/)|Exploration|Open question|
|FRL-340|[Can bandits attain the arm-dependent regret–allocation frontier without logarithms?](questions/FRL-340/v1/)|Learning theory|Open question|
|FRL-341|[What is the leading coverage error of symmetric inference after UCB?](questions/FRL-341/v1/)|Learning theory|Open question|
|FRL-342|[Can a posterior test learn the most efficient exploration policy?](questions/FRL-342/v1/)|Exploration|Open question|
|FRL-343|[Does exact Thompson sampling attain logarithmic regret with discrete partial feedback?](questions/FRL-343/v1/)|Exploration|Conjecture|
|FRL-344|[Can independent symmetric noise reproduce two-arm Tsallis exploration?](questions/FRL-344/v1/)|Exploration|[Lean submission](solutions/FRL-344/v1/)|
|FRL-345|[Can Tsallis-INF tolerate a fixed fraction of corrupted losses?](questions/FRL-345/v1/)|Exploration|Open question|
|FRL-346|[Does an oblivious adversary force optimal-order regret in bandits with expert advice?](questions/FRL-346/v1/)|Learning theory|Conjecture|
|FRL-347|[Can deterministic Top Two explore every arm quickly enough without forced exploration?](questions/FRL-347/v1/)|Exploration|[Lean submission](solutions/FRL-347/v1/)|
|FRL-348|[Can one fixed-budget learner attain the best error exponent on every thresholding instance?](questions/FRL-348/v1/)|Exploration|[Lean submission](solutions/FRL-348/v2/)|
|FRL-349|[Does uniform top-two sampling attain at least half the optimal best-set rate?](questions/FRL-349/v1/)|Exploration|Conjecture|
|FRL-350|[Can information-directed top-two sampling attain the optimal best-set sample rate?](questions/FRL-350/v1/)|Exploration|Open question|
|FRL-351|[Can private quantile best-arm identification avoid linear privacy cost in the number of arms?](questions/FRL-351/v1/)|Exploration|Open question|
|FRL-352|[Can Bernoulli combinatorial exploration efficiently compute its information bottleneck?](questions/FRL-352/v1/)|Exploration|Open question|
|FRL-353|[Can projection-free linear exploration stop at the optimal fixed-confidence sample rate?](questions/FRL-353/v1/)|Exploration|Open question|
|FRL-354|[Can tempered feasibility testing remove its extra dimension penalty?](questions/FRL-354/v1/)|Exploration|Open question|
|FRL-355|[Can costly bandit exploration adapt to the individual reward gaps?](questions/FRL-355/v1/)|Exploration|Open question|
|FRL-356|[Can a sampling-based semi-bandit exploit correlations in the reward noise?](questions/FRL-356/v1/)|Exploration|Open question|
|FRL-357|[Can single-seed Thompson sampling remove its remaining subset-size penalty?](questions/FRL-357/v1/)|Exploration|Open question|
|FRL-358|[Can a shortest-walk bandit avoid the extra square-root walk-length factor?](questions/FRL-358/v1/)|Exploration|Open question|
|FRL-359|[Can a bandit attain square-root approximation regret on general matroids?](questions/FRL-359/v1/)|Learning theory|Open question|
|FRL-360|[Can a multiple-play bandit control realized swap regret efficiently?](questions/FRL-360/v1/)|Learning theory|Open question|
|FRL-361|[Can an ensemble of random signs sustain structured exploration?](questions/FRL-361/v1/)|Exploration|Conjecture|
|FRL-362|[When can greedy learning succeed with infinitely many possible reward models?](questions/FRL-362/v1/)|Exploration|Open question|
|FRL-363|[Can linear bandits retain both regret rates when several arms tie for best?](questions/FRL-363/v1/)|Exploration|Open question|
|FRL-364|[Can adaptive sampling inflate Matérn confidence intervals at a fixed point?](questions/FRL-364/v1/)|Learning theory|Open question|
|FRL-365|[Can ordinary Gaussian-process UCB match minimax regret under noise?](questions/FRL-365/v1/)|Exploration|Open question|
|FRL-366|[Can smooth kernel bandits adapt to instance difficulty at the minimax rate?](questions/FRL-366/v1/)|Exploration|Open question|
|FRL-367|[Can geometric limits on reward drift make a bandit learn faster?](questions/FRL-367/v1/)|Learning theory|Open question|
|FRL-368|[Can a bandit with noisy drifting rewards attain a logarithm-free minimax rate?](questions/FRL-368/v1/)|Learning theory|Open question|
|FRL-369|[What is the sharp regret exponent when all arm rewards rise with diminishing increments?](questions/FRL-369/v1/)|Learning theory|Open question|
|FRL-370|[Can a continuous-action bandit pay for reward corruption additively?](questions/FRL-370/v1/)|Exploration|Open question|
|FRL-371|[How many noisy queries locate just some of the change points?](questions/FRL-371/v1/)|Exploration|Open question|
|FRL-372|[Can exact Thompson sampling attain near-square-root regret for changing convex losses on an interval?](questions/FRL-372/v1/)|Exploration|Open question|
|FRL-373|[Can Thompson sampling retain its dimension dependence for nonmonotone convex ridge losses?](questions/FRL-373/v1/)|Exploration|Open question|
|FRL-374|[Can a one-phase knapsack bandit attain logarithmic regret?](questions/FRL-374/v1/)|Exploration|Conjecture|
|FRL-375|[Can a sleeping bandit attain logarithm-free minimax regret for each arm?](questions/FRL-375/v1/)|Learning theory|Open question|
|FRL-376|[Can a learner ration reward queries without knowing reward sparsity?](questions/FRL-376/v1/)|Learning theory|Open question|
|FRL-377|[Does a single belief threshold always suffice for a collapsing bandit?](questions/FRL-377/v1/)|Partial observability|Conjecture|
|FRL-378|[Can restless bandit planning use a horizon independent of the number of different arms?](questions/FRL-378/v1/)|Planning|Conjecture|
|FRL-379|[How does the full target distribution determine the cost of unknown logging?](questions/FRL-379/v1/)|Learning theory|Open question|
|FRL-380|[Can bandit policy evaluation adapt to an unknown minimum logging probability?](questions/FRL-380/v1/)|Learning theory|Open question|
|FRL-381|[How large is the gap between information-optimal and relaxed policy evaluation?](questions/FRL-381/v1/)|Exploration|Open question|
|FRL-382|[Can shared policy evaluation save two powers of the horizon?](questions/FRL-382/v1/)|Learning theory|Conjecture|
|FRL-383|[Can offline evaluation of goal-reaching policies attain the sharper variance rate?](questions/FRL-383/v1/)|Learning theory|Open question|
|FRL-384|[Can a continuing learner attain both exact logarithmic and minimax regret?](questions/FRL-384/v1/)|Exploration|Open question|
|FRL-385|[Can conservative continuing learners use only the ordinary diameter?](questions/FRL-385/v1/)|Exploration|Open question|
|FRL-386|[Can a tabular learner track a changing policy at the optimal state-count rate?](questions/FRL-386/v1/)|Learning theory|Open question|
|FRL-387|[Can goal-reaching regret depend only on the optimal policy's return scale?](questions/FRL-387/v1/)|Exploration|[Lean submission](solutions/FRL-387/v1/)|
|FRL-388|[Can online goal-reaching learn with polylogarithmic planning effort?](questions/FRL-388/v1/)|Planning|Open question|
|FRL-389|[Can online reinforcement learning avoid a linear horizon penalty for model misspecification?](questions/FRL-389/v1/)|Learning theory|Conjecture|
|FRL-390|[Can every deployed policy meet a horizon-free learning rate?](questions/FRL-390/v1/)|Exploration|Open question|
|FRL-391|[Can discounted reinforcement learning attain its optimal sample rate with linear memory?](questions/FRL-391/v1/)|Learning theory|Open question|
|FRL-392|[Can a Gaussian approximate convex-set probabilities of the last Q-learning iterate?](questions/FRL-392/v1/)|Optimization|Open question|
|FRL-393|[Can one-entry average-reward Q-learning retain an inverse-linear residual rate?](questions/FRL-393/v1/)|Optimization|Open question|
|FRL-394|[Can every fixed emphasis decay still permit unstable average-reward TD?](questions/FRL-394/v1/)|Learning theory|[Lean submission](solutions/FRL-394/v1/)|
|FRL-395|[Can Monte Carlo control learn when starting states become arbitrarily rare?](questions/FRL-395/v1/)|Optimization|Conjecture|
|FRL-396|[Can Peng’s Q-learning keep its guarantee when the behavior policy updates slowly?](questions/FRL-396/v1/)|Optimization|Conjecture|
|FRL-397|[Can one-step Q-learning converge under a nonlinear average-risk objective?](questions/FRL-397/v1/)|Optimization|Open question|
|FRL-398|[How far ahead must a planner look to guarantee Blackwell optimality?](questions/FRL-398/v1/)|Planning|Open question|
|FRL-399|[Is inverse-linear greedy-policy loss unavoidable in average-reward planning?](questions/FRL-399/v1/)|Planning|[Lean submission](solutions/FRL-399/v1/)|
|FRL-400|[Can Howard policy iteration obey a golden-ratio iteration bound?](questions/FRL-400/v1/)|Planning|Conjecture|
|FRL-401|[Can graph preprocessing guarantee subexponential value iteration in MDPs?](questions/FRL-401/v1/)|Planning|Open question|
|FRL-402|[Is the fourth-power horizon cost of local policy planning necessary?](questions/FRL-402/v1/)|Planning|Open question|
|FRL-403|[Can stabilization attain the sharp sample bound in controllability depth?](questions/FRL-403/v1/)|Learning theory|Open question|
|FRL-404|[Must one-input LQR incur quadratic early regret in the state dimension?](questions/FRL-404/v1/)|Exploration|Open question|
|FRL-405|[Does logarithmic control regret need a quadratic dimension factor when the state matrix is known?](questions/FRL-405/v1/)|Learning theory|Conjecture|
|FRL-406|[Does a diagonally dominant network have a unique equilibrium of local feedback gains?](questions/FRL-406/v1/)|Optimization|Conjecture|
|FRL-407|[Can a continuing learner keep square-root regret when delayed rewards are fully anonymous?](questions/FRL-407/v1/)|Learning theory|[Lean submission](solutions/FRL-407/v1/)|
|FRL-408|[Can a learner handle slow hidden reward dynamics with only square-root stability cost?](questions/FRL-408/v1/)|Partial observability|Open question|
|FRL-409|[How much can seeing inputs one at a time increase failed rounds?](questions/FRL-409/v1/)|Learning theory|Open question|
|FRL-410|[How many mistakes are unavoidable with fallible experts and correctness-only feedback?](questions/FRL-410/v1/)|Learning theory|[Lean submission](solutions/FRL-410/v1/)|
|FRL-411|[Which regret exponents can finite games have under Rustichini’s benchmark?](questions/FRL-411/v1/)|Learning theory|Conjecture|
|FRL-412|[Can cross-learning attain the same graph-dependent rate when contexts return?](questions/FRL-412/v1/)|Exploration|Open question|
|FRL-413|[Can a surrogate-loss oracle match the statistical margin-regret rate?](questions/FRL-413/v1/)|Learning theory|Open question|
|FRL-414|[Can a memoryless policy stay unbeaten across long goal deadlines?](questions/FRL-414/v1/)|Planning|Open question|
|FRL-415|[Can a clock and finitely many memory states solve the Big Shift?](questions/FRL-415/v1/)|Planning|Open question|
|FRL-416|[Can good-for-MDP Büchi automata be minimized in polynomial space?](questions/FRL-416/v1/)|Planning|Open question|
|FRL-417|[How hard is testing local identifiability of a hidden Markov model?](questions/FRL-417/v1/)|Partial observability|Open question|
|FRL-418|[Can a robust POMDP planner decide whether discounted entropic value exceeds a threshold?](questions/FRL-418/v1/)|Planning|Open question|
|FRL-419|[Can robust planning with hidden states and changing transitions use polynomial space?](questions/FRL-419/v1/)|Partial observability|Open question|
|FRL-420|[Can a planner decide almost-sure reachability under two-sided hidden-state control?](questions/FRL-420/v1/)|Partial observability|Open question|
|FRL-421|[Can a walker find an unknown goal in time linear in the nearby edges?](questions/FRL-421/v1/)|Exploration|Open question|
|FRL-422|[Can bounded passage-cut size make uncertain navigation constant-competitive?](questions/FRL-422/v1/)|Planning|Conjecture|
|FRL-423|[Can hidden blocks in weighted outerplanar maps add only a logarithmic travel factor?](questions/FRL-423/v1/)|Planning|Open question|
|FRL-424|[Can a deterministic agent always match the exact lower bound for chasing small sets?](questions/FRL-424/v1/)|Planning|Conjecture|
|FRL-425|[Can one spectral gap certify all transition frequencies without a mixing assumption?](questions/FRL-425/v1/)|Markov chains|Open question|
|FRL-426|[Can ordinary Laplace smoothing predict the next state at the optimal rate?](questions/FRL-426/v1/)|Markov chains|Open question|
|FRL-427|[How large is next-state prediction error when the chain has too many states?](questions/FRL-427/v1/)|Markov chains|Conjecture|
|FRL-428|[Can a Gaussian bandit rank arms independently and attain all three regret guarantees?](questions/FRL-428/v1/)|Exploration|[Lean submission](solutions/FRL-428/v1/)|
|FRL-429|[Can adversarially robust bandits attain the exact stochastic small-gap regret constant?](questions/FRL-429/v1/)|Exploration|[Lean submission](solutions/FRL-429/v1/)|
|FRL-430|[Can a bandit attain the exact logarithmic regret with only a kurtosis bound?](questions/FRL-430/v1/)|Exploration|[Lean submission](solutions/FRL-430/v1/)|
|FRL-431|[Does minimax-optimal Sequential Halving retain its instance-dependent error rate?](questions/FRL-431/v1/)|Exploration|[Lean submission](solutions/FRL-431/v1/)|
|FRL-432|[Can many tied best arms give logarithm-free minimax regret?](questions/FRL-432/v1/)|Exploration|[Lean submission](solutions/FRL-432/v1/)|
|FRL-433|[Can a learner handle changing transition steps without enumerating every block policy?](questions/FRL-433/v1/)|Exploration|Open question|
|FRL-434|[Can rewardless exploration adapt to an unknown decision gap?](questions/FRL-434/v1/)|Exploration|Open question|
|FRL-435|[Can a goal-conditioned hierarchy attain the proposed episode rate?](questions/FRL-435/v1/)|Learning theory|Open question|
|FRL-436|[Can single-goal contrastive RL reach a goal after polynomially many steps?](questions/FRL-436/v1/)|Exploration|Open question|
|FRL-437|[How quickly does cross-entropy TD approach zero successor probabilities?](questions/FRL-437/v1/)|Successor representations|[Lean submission](solutions/FRL-437/v1/)|
|FRL-438|[Does the threshold-aware distributional Bellman operator converge globally?](questions/FRL-438/v1/)|Learning theory|Open question|
|FRL-439|[What is the sharp sample cost of n-step temporal-difference prediction?](questions/FRL-439/v1/)|Learning theory|Open question|
|FRL-440|[Can naive Q-learning converge with long traces and persistent exploration?](questions/FRL-440/v1/)|Optimization|[Lean submission](solutions/FRL-440/v1/)|
|FRL-441|[Which discounts and trace lengths make clipped trajectory products converge?](questions/FRL-441/v1/)|Optimization|Open question|
|FRL-442|[Can sampled Retrace converge without commuting transition operators?](questions/FRL-442/v1/)|Optimization|[Lean submission](solutions/FRL-442/v1/)|
|FRL-443|[Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?](questions/FRL-443/v1/)|Optimization|[Lean submission](solutions/FRL-443/v1/)|
|FRL-444|[Can stochastic PPO with reverse KL retain its high-probability learning rate?](questions/FRL-444/v1/)|Optimization|Open question|
|FRL-445|[Can a single-trajectory actor-critic learn at the inverse-linear policy update rate?](questions/FRL-445/v1/)|Optimization|Open question|
|FRL-446|[Can log-barrier policy gradient retain its regret bound without a known horizon?](questions/FRL-446/v1/)|Exploration|Open question|
|FRL-447|[Does Monte Carlo policy iteration with a fixed learning rate settle into a stationary law?](questions/FRL-447/v1/)|Optimization|Open question|
|FRL-448|[Can slight changes in transition probabilities leave goal-reaching policy iteration superpolynomially slow?](questions/FRL-448/v1/)|Planning|[Lean submission](solutions/FRL-448/v1/)|
|FRL-449|[Is the state cost of planning through binary decisions optimal?](questions/FRL-449/v1/)|Planning|Open question|
|FRL-450|[Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?](questions/FRL-450/v1/)|Exploration|[Lean submission](solutions/FRL-450/v1/)|
|FRL-451|[Which hidden transition probabilities can optimal observation-goal policies reveal?](questions/FRL-451/v1/)|Partial observability|Open question|
|FRL-452|[How many eigenoptions suffice to cover every state with termination sets?](questions/FRL-452/v1/)|Successor representations|[Lean submission](solutions/FRL-452/v1/)|
|FRL-453|[Does finite-candidate TD InfoNCE fitting recover the true successor measure?](questions/FRL-453/v1/)|Successor representations|[Lean submission](solutions/FRL-453/v1/)|
|FRL-454|[Do TD-learned features converge to the leading transition subspace?](questions/FRL-454/v1/)|Representation learning|[Lean submission](solutions/FRL-454/v1/)|
|FRL-455|[Can harmonic stochastic approximation match the iterated-logarithm rate?](questions/FRL-455/v1/)|Learning theory|[Lean submission](solutions/FRL-455/v1/)|
|FRL-456|[Can unrestricted Bellman queries beat the inverse-linear error rate?](questions/FRL-456/v1/)|Planning|[Lean submission](solutions/FRL-456/v1/)|
|FRL-457|[Can multichain value iteration attain inverse-linear policy loss at every budget?](questions/FRL-457/v1/)|Planning|Open question|
|FRL-458|[Can gain-dropping time replace transient time in average-reward sample complexity?](questions/FRL-458/v1/)|Learning theory|Open question|
|FRL-459|[Can a continuing average-reward learner attain minimax regret with linear memory?](questions/FRL-459/v1/)|Learning theory|Open question|
|FRL-460|[Can downstream-dependent policy updates attain minimax regret with full reward feedback?](questions/FRL-460/v1/)|Learning theory|Open question|
|FRL-461|[Can minimax linear evaluation match its risk bound beyond kernel classes?](questions/FRL-461/v1/)|Learning theory|Conjecture|
|FRL-462|[Can optimal policy value be estimated with sublinear data and polynomial accuracy cost?](questions/FRL-462/v1/)|Learning theory|Open question|
|FRL-463|[Can discounted recursive entropic value learning avoid the extra horizon factor?](questions/FRL-463/v1/)|Learning theory|Open question|
|FRL-464|[Can online learning with recursive optimized certainty equivalents achieve square-root state dependence?](questions/FRL-464/v1/)|Learning theory|Open question|
|FRL-465|[Does one belief threshold always suffice for noisy route exploration?](questions/FRL-465/v1/)|Partial observability|Conjecture|
|FRL-466|[When is the approachability error-exponent bound tight?](questions/FRL-466/v1/)|Exploration|Open question|
|FRL-467|[Can dueling posterior sampling achieve square-root regret at finite times?](questions/FRL-467/v1/)|Learning theory|Open question|
|FRL-468|[Can KL-UCB-Switch violate the usual finite-time UCB regret bound?](questions/FRL-468/v1/)|Exploration|[Lean submission](solutions/FRL-468/v1/)|
|FRL-469|[What are the remaining critical Wald limits under variance-aware UCB?](questions/FRL-469/v1/)|Learning theory|Open question|
|FRL-470|[Can random historical bandit data yield a sharp exploration lower bound?](questions/FRL-470/v1/)|Exploration|Open question|
|FRL-471|[Can immediate multitask Thompson sampling updates retain the regret rate?](questions/FRL-471/v1/)|Exploration|Conjecture|
|FRL-472|[Does two-player bandit coordination require a square-root logarithm?](questions/FRL-472/v1/)|Learning theory|Conjecture|
|FRL-473|[Does randomized selfish KL-UCB achieve logarithmic regret with multiple players?](questions/FRL-473/v1/)|Exploration|Conjecture|
|FRL-474|[Can reward-only adversarial multiplayer bandits improve the player-count exponent?](questions/FRL-474/v1/)|Learning theory|Open question|
|FRL-475|[Can reward-only multiplayer bandits adapt to stochastic and adversarial rewards?](questions/FRL-475/v1/)|Learning theory|Open question|
|FRL-476|[Can a delayed-feedback bandit learn with only a few tracking slots?](questions/FRL-476/v1/)|Exploration|[Lean submission](solutions/FRL-476/v1/)|
|FRL-477|[Can an adaptive bandit-feedback adversary multiply realizable mistakes by the label count?](questions/FRL-477/v1/)|Learning theory|Open question|
|FRL-478|[Can randomization halve worst-case expert mistakes to within a square-root error?](questions/FRL-478/v1/)|Learning theory|[Lean submission](solutions/FRL-478/v1/)|
|FRL-479|[Can weak consistency queries make transductive prediction efficient in the VC dimension?](questions/FRL-479/v1/)|Learning theory|Open question|
|FRL-480|[Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?](questions/FRL-480/v1/)|Learning theory|[Lean submission](solutions/FRL-480/v1/)|
|FRL-481|[How does replay change the data and update costs of rescaled Q-learning?](questions/FRL-481/v1/)|Learning theory|Open question|
|FRL-482|[Can state-only logs separate trace and reset learning exponentially?](questions/FRL-482/v1/)|Learning theory|Open question|
|FRL-483|[Can reward-agnostic hybrid RL eliminate its sample burn-in?](questions/FRL-483/v1/)|Exploration|Open question|
|FRL-484|[Does the Bayesian regret game have a value for Dirichlet-product priors?](questions/FRL-484/v1/)|Learning theory|[Lean submission](solutions/FRL-484/v1/)|
|FRL-485|[Is the excess cost bound for robust linear control sharp?](questions/FRL-485/v1/)|Learning theory|Conjecture|
|FRL-486|[Can learning across visible mixtures of environments match the regret lower bound?](questions/FRL-486/v1/)|Learning theory|Open question|
|FRL-487|[Can adaptive example ordering save arbitrarily many binary mistakes?](questions/FRL-487/v1/)|Learning theory|Open question|
|FRL-488|[Can clique size bound mistakes when the learner picks the next vertex?](questions/FRL-488/v1/)|Learning theory|Conjecture|
|FRL-489|[Can self-directed apple tasting remove the logarithmic mistake penalty?](questions/FRL-489/v1/)|Learning theory|[Lean submission](solutions/FRL-489/v1/)|
|FRL-490|[Can optimal multi-source learning use only polylogarithmically many sampling rounds?](questions/FRL-490/v1/)|Learning theory|Open question|
|FRL-491|[Must multi-distribution learning pay a logarithmic VC-dimension penalty?](questions/FRL-491/v1/)|Learning theory|Open question|
|FRL-492|[Can a continuous curriculum make Hamming mixtures easy to learn?](questions/FRL-492/v1/)|Learning theory|Open question|
|FRL-493|[Can intelligent data ordering accelerate SGD without a dimension penalty?](questions/FRL-493/v1/)|Learning theory|[Lean submission](solutions/FRL-493/v1/)|
|FRL-494|[Can hybrid imitation retain the sample guarantee of behavior cloning?](questions/FRL-494/v1/)|Learning theory|[Lean submission](solutions/FRL-494/v1/)|
|FRL-495|[What is the optimal number of single-state expert labels for imitation?](questions/FRL-495/v1/)|Learning theory|[Lean submission](solutions/FRL-495/v1/)|
|FRL-496|[Can double oracle be slow on game trees even with the best tie-breaking?](questions/FRL-496/v1/)|Optimization|Open question|
|FRL-497|[Can a payoff threshold keep double oracle polynomial on game trees?](questions/FRL-497/v1/)|Optimization|Open question|
|FRL-498|[Can perturbed double oracle reach equilibrium in logarithmically many rounds?](questions/FRL-498/v1/)|Optimization|Open question|
|FRL-499|[Can we guarantee improvement after one hindsight-based greedy update?](questions/FRL-499/v1/)|Learning theory|[Lean submission](solutions/FRL-499/v1/)|
|FRL-500|[When does offline forward-KL learning leave the fast-rate regime?](questions/FRL-500/v1/)|Learning theory|[Lean submission](solutions/FRL-500/v1/)|
|FRL-501|[Can repeated task cycles achieve the optimal forgetting rate?](questions/FRL-501/v1/)|Learning theory|[Lean submission](solutions/FRL-501/v1/)|
|FRL-502|[Can pessimistic soft policy iteration reach a square-root rate?](questions/FRL-502/v1/)|Learning theory|Open question|
|FRL-503|[Can regret in tallying bandits grow with just the square root of memory?](questions/FRL-503/v1/)|Learning theory|Open question|
|FRL-504|[How much does near-optimal repetition help in a memory bandit?](questions/FRL-504/v1/)|Learning theory|Open question|
|FRL-505|[Can a shared representation tolerate entire outlier tasks?](questions/FRL-505/v1/)|Representation learning|Open question|
|FRL-506|[Can we decide the exact worst-case value across hidden environments?](questions/FRL-506/v1/)|Planning|[Lean submission](solutions/FRL-506/v1/)|
|FRL-507|[Do independent arm means rule out open-ended learning?](questions/FRL-507/v1/)|Exploration|Conjecture|
|FRL-508|[When can a new world model break ties without reversing a ranking?](questions/FRL-508/v1/)|Planning|[Lean submission](solutions/FRL-508/v1/)|
|FRL-509|[How fast can regret grow when terminal rewards are hidden?](questions/FRL-509/v1/)|Learning theory|Open question|
|FRL-510|[Do non-Gaussian rewards preserve the action-count variance bound?](questions/FRL-510/v1/)|Learning theory|Open question|
|FRL-511|[Can robust policy comparison scale with feature dimension?](questions/FRL-511/v1/)|Imitation learning|[Lean submission](solutions/FRL-511/v1/)|
|FRL-512|[How many samples recover the feasible set of optimal action values?](questions/FRL-512/v1/)|Imitation learning|Open question|
|FRL-513|[Does the Lee–Bareinboim test find every observation that can always be dropped?](questions/FRL-513/v1/)|Partial observability|Open question|
|FRL-514|[Can contextual linear bandits pay only √d per unit of corruption?](questions/FRL-514/v1/)|Learning theory|Open question|
|FRL-515|[Can generalized linear bandits pay a curvature-free corruption penalty?](questions/FRL-515/v1/)|Learning theory|Conjecture|
|FRL-516|[Can low Bellman–Eluder dimension give regret linear in total corruption?](questions/FRL-516/v1/)|Learning theory|Open question|
|FRL-517|[Can delayed reports preserve the optimal horizon dependence?](questions/FRL-517/v1/)|Learning theory|Open question|
|FRL-518|[How many comparisons are needed to rank items with several noisy judges?](questions/FRL-518/v1/)|Learning theory|[Lean submission](solutions/FRL-518/v1/)|
|FRL-519|[Can actions that only tie for best make contextual learning efficient?](questions/FRL-519/v1/)|Exploration|Conjecture|
|FRL-520|[Can paid-feedback bandits learn logarithmically without a rare-context penalty?](questions/FRL-520/v1/)|Exploration|[Lean submission](solutions/FRL-520/v1/)|
|FRL-521|[Can tabular RL keep local gap guarantees under unknown corruption?](questions/FRL-521/v1/)|Learning theory|Open question|
|FRL-522|[What is the sharp corruption penalty for Matérn bandits?](questions/FRL-522/v1/)|Learning theory|Open question|
|FRL-523|[Which tied actions keep positive probability under softmax gradient flow?](questions/FRL-523/v1/)|Optimization|[Lean submission](solutions/FRL-523/v1/)|
|FRL-524|[Can rewards be recovered from dynamic choices without exponential horizon cost?](questions/FRL-524/v1/)|Learning theory|[Lean submission](solutions/FRL-524/v1/)|
|FRL-525|[Can exact truthfulness coexist with low regret under noisy rewards?](questions/FRL-525/v1/)|Learning theory|[Lean submission](solutions/FRL-525/v1/)|
|FRL-526|[Can OptGTM keep the square-root dependence on the number of arms?](questions/FRL-526/v1/)|Learning theory|Conjecture|
|FRL-527|[Do forward–backward representations converge under exact refitting?](questions/FRL-527/v1/)|Successor representations|[Lean submission](solutions/FRL-527/v1/)|
|FRL-528|[Do particle updates for joint returns approach a stationary set?](questions/FRL-528/v1/)|Successor representations|Open question|
|FRL-529|[Can source data scale quadratically with a state-dependent task shift?](questions/FRL-529/v1/)|Representation learning|Open question|
|FRL-530|[Can transfer of both state and action features beat a quartic source cost?](questions/FRL-530/v1/)|Representation learning|Open question|
|FRL-531|[Can active reward learning skip its initial tour of the environments?](questions/FRL-531/v1/)|Imitation learning|Open question|
|FRL-532|[Do choices reveal both present bias and beliefs about future impatience?](questions/FRL-532/v1/)|Learning theory|Open question|
|FRL-533|[Can equal immediate rewards isolate discount factors in continuous states?](questions/FRL-533/v1/)|Learning theory|Conjecture|
|FRL-534|[Can greedy Bradley–Terry learning avoid an exponential regret factor?](questions/FRL-534/v1/)|Learning theory|Open question|
|FRL-535|[Must rescaled softmax action probabilities fail to converge?](questions/FRL-535/v1/)|Optimization|Conjecture|
|FRL-536|[How costly are small errors when bandit feedback can be revised?](questions/FRL-536/v1/)|Learning theory|Open question|
|FRL-537|[Can a few tracking slots preserve the regret bound for delayed gradients?](questions/FRL-537/v1/)|Optimization|Open question|
|FRL-538|[Can local queries recover the full-information rate as prices fall?](questions/FRL-538/v1/)|Exploration|Open question|
|FRL-539|[Can information-directed duels find the winner at optimal expected cost?](questions/FRL-539/v1/)|Learning theory|Open question|
|FRL-540|[Can top-k certification count only items within one confidence radius?](questions/FRL-540/v1/)|Learning theory|Open question|
|FRL-541|[Can a finite prior be least favorable for three or more Gaussian arms?](questions/FRL-541/v1/)|Learning theory|Conjecture|
|FRL-542|[Does a polynomial warm start make Thompson sampling incentive compatible?](questions/FRL-542/v1/)|Learning theory|Open question|
|FRL-543|[Can incentive-compatible exploration sample every arm at polynomial regret?](questions/FRL-543/v1/)|Learning theory|Open question|
|FRL-544|[Can a vanishing amount of control make exploration linear?](questions/FRL-544/v1/)|Markov chains|Open question|
|FRL-545|[Can a walk cover a graph quickly by aiming for the nearest unvisited vertex?](questions/FRL-545/v1/)|Markov chains|Open question|
|FRL-546|[Must a shortcut change the cover time from every starting point?](questions/FRL-546/v1/)|Markov chains|Conjecture|
|FRL-547|[Must a shortcut change the worst-case cover time?](questions/FRL-547/v1/)|Markov chains|Conjecture|
|FRL-548|[Can a walker cover changing trees in O(n√d) steps?](questions/FRL-548/v1/)|Planning|Conjecture|
|FRL-549|[Is the earliest new discovery always a good choice on changing trees?](questions/FRL-549/v1/)|Planning|Conjecture|
|FRL-550|[Does Delayed Q-learning keep its mistake bound with grouped states?](questions/FRL-550/v1/)|Representation learning|Open question|
|FRL-551|[What does one fixed location cost in a tightly packed bandit?](questions/FRL-551/v1/)|Exploration|Open question|
|FRL-552|[How much regret does learning each user’s favorite cost in dueling bandits?](questions/FRL-552/v1/)|Learning theory|Open question|
|FRL-553|[Does self-play policy gradient converge with weak KL regularization?](questions/FRL-553/v1/)|Optimization|Open question|
|FRL-554|[Is the lower bound for horizon-free tabular regret sharp?](questions/FRL-554/v1/)|Learning theory|Open question|
|FRL-555|[Can one dataset serve all reward weights at quadratic horizon cost?](questions/FRL-555/v1/)|Exploration|[Lean submission](solutions/FRL-555/v1/)|
|FRL-556|[Can a dueling bandit adapt to an unknown zooming dimension?](questions/FRL-556/v1/)|Learning theory|Open question|
|FRL-557|[Does strict truthfulness force √(NT) regret with N forecasters?](questions/FRL-557/v1/)|Learning theory|Conjecture|
|FRL-558|[Can a learner ask for fewer comparisons at the same regret?](questions/FRL-558/v1/)|Learning theory|Open question|
|FRL-559|[Can a bandit ration feedback slots without knowing the horizon or delays?](questions/FRL-559/v1/)|Exploration|[Lean submission](solutions/FRL-559/v1/)|
|FRL-560|[What is the sharp confidence cost of estimating scores with several noisy judges?](questions/FRL-560/v1/)|Learning theory|[Lean submission](solutions/FRL-560/v1/)|
|FRL-561|[Is exact cover-time comparison #P-hard on trees?](questions/FRL-561/v1/)|Markov chains|Open question|
|FRL-562|[Can we compute the farthest compatible reward score efficiently?](questions/FRL-562/v1/)|Imitation learning|[Lean submission](solutions/FRL-562/v1/)|
|FRL-563|[Can continuous dueling bandits limit the cost of arbitrary preference errors?](questions/FRL-563/v1/)|Learning theory|Open question|
|FRL-564|[What is the sharp cost ratio for finding one verified answer?](questions/FRL-564/v1/)|Exploration|[Lean submission](solutions/FRL-564/v1/)|
|FRL-565|[Can regret track slow loss changes with only episode totals?](questions/FRL-565/v1/)|Learning theory|[Lean submission](solutions/FRL-565/v1/)|
|FRL-566|[Can five feedback batches force a regret penalty with exponent 7/4?](questions/FRL-566/v1/)|Exploration|[Lean submission](solutions/FRL-566/v1/)|
|FRL-567|[Can censored budget allocation attain logarithmic regret?](questions/FRL-567/v1/)|Learning theory|[Lean submission](solutions/FRL-567/v1/)|
|FRL-568|[Can a learner choose batches as efficiently with many arms as with two?](questions/FRL-568/v1/)|Exploration|[Lean submission](solutions/FRL-568/v1/)|
|FRL-569|[Can we find the nearest change to a Pareto set efficiently?](questions/FRL-569/v1/)|Exploration|[Lean submission](solutions/FRL-569/v1/)|
|FRL-570|[How much can a hidden reward context increase the cost of exploration?](questions/FRL-570/v1/)|Partial observability|Open question|
|FRL-571|[Does coverage of short histories make passive evaluation stable?](questions/FRL-571/v1/)|Partial observability|[Lean submission](solutions/FRL-571/v1/)|
|FRL-572|[How much does an evaluator’s short-term memory cost the learner?](questions/FRL-572/v1/)|Exploration|[Lean submission](solutions/FRL-572/v1/)|
|FRL-573|[Can a Transformer learn to follow a chain from polynomially many final rewards?](questions/FRL-573/v1/)|Optimization|Open question|
|FRL-574|[Can efficient planning match the regret of rarely switched deterministic policies?](questions/FRL-574/v1/)|Learning theory|[Lean submission](solutions/FRL-574/v1/)|
|FRL-575|[How much profit is lost while learning to pay for accurate information?](questions/FRL-575/v1/)|Learning theory|[Lean submission](solutions/FRL-575/v1/)|
|FRL-576|[How do missing features and the number of available actions affect regret?](questions/FRL-576/v1/)|Partial observability|Open question|
|FRL-577|[What reward does REINFORCE approach when the environment inverts its preferences?](questions/FRL-577/v1/)|Optimization|Open question|
|FRL-578|[What is the regret exponent of policy gradient with two draws per update?](questions/FRL-578/v1/)|Optimization|[Lean submission](solutions/FRL-578/v1/)|
|FRL-579|[Does one label per item always pick the better binary classifier more often?](questions/FRL-579/v1/)|Learning theory|[Lean submission](solutions/FRL-579/v1/)|
|FRL-580|[How fast does averaged TD approach its limiting Gaussian law?](questions/FRL-580/v1/)|Optimization|[Lean submission](solutions/FRL-580/v1/)|
|FRL-581|[Are complete return cycles enough for optimal variance estimation?](questions/FRL-581/v1/)|Markov chains|[Lean submission](solutions/FRL-581/v1/)|
|FRL-582|[Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?](questions/FRL-582/v1/)|Optimization|[Lean submission](solutions/FRL-582/v1/)|
|FRL-583|[Can a peer audit and its scoring rule be optimized together?](questions/FRL-583/v1/)|Optimization|[Lean submission](solutions/FRL-583/v1/)|
|FRL-584|[Can a shared Transformer critic attain the per-prompt regret rate?](questions/FRL-584/v1/)|Learning theory|Open question|
|FRL-585|[Is RAW-UCB nearly minimax when related tasks share a depletion clock?](questions/FRL-585/v1/)|Learning theory|[Lean submission](solutions/FRL-585/v1/)|
|FRL-586|[Can peer scores make learning raters settle on a common relabeling of three signals?](questions/FRL-586/v1/)|Learning theory|[Lean submission](solutions/FRL-586/v1/)|
|FRL-587|[How does the number of latent contexts affect minimax episode complexity?](questions/FRL-587/v1/)|Partial observability|Open question|
|FRL-588|[Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?](questions/FRL-588/v1/)|Exploration|[Lean submission](solutions/FRL-588/v1/)|
|FRL-589|[How many extra steps does a walk need to visit every site of a square torus twice?](questions/FRL-589/v1/)|Markov chains|Open question|
|FRL-590|[Can repeated votes reveal the better rater without any ground truth?](questions/FRL-590/v1/)|Learning theory|[Lean submission](solutions/FRL-590/v1/)|
|FRL-591|[Can weak coverage amplify corrupted comparisons by its inverse?](questions/FRL-591/v1/)|Learning theory|[Lean submission](solutions/FRL-591/v1/)|
|FRL-592|[Can adaptive preference queries make the confidence cost depend on shortlist size?](questions/FRL-592/v1/)|Learning theory|[Lean submission](solutions/FRL-592/v1/)|
|FRL-593|[Can the log K screening factor be removed against an adaptive opponent?](questions/FRL-593/v1/)|Exploration|[Lean submission](solutions/FRL-593/v1/)|
|FRL-594|[Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?](questions/FRL-594/v1/)|Learning theory|[Lean submission](solutions/FRL-594/v1/)|
|FRL-595|[Can an online linear off-policy TD method achieve bounded approximation error with finite variance?](questions/FRL-595/v1/)|Optimization|[Lean submission](solutions/FRL-595/v1/)|
|FRL-596|[Does every finite three-player stochastic game with two non-absorbing states admit a uniform equilibrium?](questions/FRL-596/v1/)|Planning|[Lean submission](solutions/FRL-596/v1/)|
|FRL-597|[What is the exact minimax exponent of sequential binary calibration?](questions/FRL-597/v1/)|Learning theory|[Lean submission](solutions/FRL-597/v2/)|
|FRL-598|[Is there a strongly polynomial-time algorithm for discounted MDPs with a variable discount factor?](questions/FRL-598/v1/)|Optimization|[Lean submission](solutions/FRL-598/v1/)|
|FRL-599|[Can two-player zero-sum mean-payoff games and tropical linear feasibility be solved in polynomial time?](questions/FRL-599/v1/)|Planning|[Lean submission](solutions/FRL-599/v1/)|
|FRL-600|[Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?](questions/FRL-600/v1/)|Optimization|[Lean submission](solutions/FRL-600/v2/)|
|FRL-601|[Can simple stochastic games with k random vertices be solved deterministically in single-exponential 2^O(k) poly(n) time?](questions/FRL-601/v1/)|Planning|[Lean submission](solutions/FRL-601/v1/)|
|FRL-602|[What is the sharpest worst-case Puiseux ramification index in finite zero-sum stochastic games?](questions/FRL-602/v1/)|Planning|[Lean submission](solutions/FRL-602/v1/)|
|FRL-603|[Can optimal memoryless stochastic policies in discounted POMDPs be approximated to a constant factor in polynomial time?](questions/FRL-603/v1/)|Partial observability|[Lean submission](solutions/FRL-603/v1/)|
|FRL-604|[What is the exact minimax dimension exponent of bandit convex optimization on the Euclidean ball?](questions/FRL-604/v1/)|Exploration|Open question|
|FRL-605|[Can online portfolio selection achieve O(d log T) regret in poly(d, log T) time per round?](questions/FRL-605/v1/)|Optimization|[Lean submission](solutions/FRL-605/v1/)|
|FRL-606|[Can polynomial-time improper online logistic regression achieve O(d log(BT)) regret without exponential or linear B overhead?](questions/FRL-606/v1/)|Learning theory|Open question|
|FRL-607|[What is the sharp action-count dependence in locally observable finite partial monitoring?](questions/FRL-607/v1/)|Exploration|[Lean submission](solutions/FRL-607/v1/)|
|FRL-608|[What is the exact logarithmic factor in minimax regret for strongly observable undirected feedback graphs?](questions/FRL-608/v1/)|Exploration|[Lean submission](solutions/FRL-608/v1/)|
|FRL-609|[Does minimax regret for weakly observable feedback graphs depend on the fractional or integer weak domination number?](questions/FRL-609/v1/)|Exploration|[Lean submission](solutions/FRL-609/v1/)|
|FRL-610|[Can the log\|M\| radius gap between upper and lower bounds in the Constrained Decision-Estimation Coefficient be eliminated?](questions/FRL-610/v1/)|Learning theory|[Lean submission](solutions/FRL-610/v1/)|
|FRL-611|[Does two-step feature-primed least squares achieve O(k log d) online regret for k-sparse linear regression?](questions/FRL-611/v1/)|Learning theory|[Lean submission](solutions/FRL-611/v1/)|
|FRL-612|[What is the exact minimax regret of linear contextual bandits under joint differential privacy?](questions/FRL-612/v1/)|Exploration|[Lean submission](solutions/FRL-612/v1/)|
|FRL-613|[What is the assumption-free minimax regret for heavy-tailed bandits with unknown moment parameters?](questions/FRL-613/v1/)|Exploration|[Lean submission](solutions/FRL-613/v1/)|
|FRL-614|[Can online RL under linear Bellman completeness run in polynomial time when the action count A grows?](questions/FRL-614/v1/)|Learning theory|Open question|
|FRL-615|[Can a polynomial-time algorithm achieve √K regret in adversarial linear MDPs with unknown transitions and bandit feedback?](questions/FRL-615/v1/)|Exploration|Open question|
|FRL-616|[Can online self-play learn a Markovian Nash equilibrium in zero-sum Markov games with Õ(H³ S (A+B)/ε²) episodes?](questions/FRL-616/v1/)|Exploration|[Lean submission](solutions/FRL-616/v1/)|
|FRL-617|[Can an oracle-efficient offline RL algorithm achieve the O(N^(−1/2)) rate under Bellman-consistent pessimism?](questions/FRL-617/v1/)|Learning theory|[Lean submission](solutions/FRL-617/v1/)|
|FRL-618|[Do unregularized exact, categorical, or quantile distributional Q-learning converge in tabular control?](questions/FRL-618/v1/)|Optimization|[Lean submission](solutions/FRL-618/v1/)|
|FRL-619|[Can streaming asynchronous Markovian Q-learning match the instance-optimal local minimax l_∞ rate?](questions/FRL-619/v1/)|Optimization|[Lean submission](solutions/FRL-619/v1/)|
|FRL-620|[Does direct policy gradient converge globally on the noisy dynamic output-feedback LQG landscape?](questions/FRL-620/v1/)|Optimization|[Lean submission](solutions/FRL-620/v1/)|
|FRL-621|[Can online kernel-based reinforcement learning achieve order-optimal regret across all Matérn smoothness regimes?](questions/FRL-621/v1/)|Exploration|[Lean submission](solutions/FRL-621/v1/)|
|FRL-622|[Can a black-box reduction from offline nonconvex stochastic optimization to online convex optimization inherit adaptive regret?](questions/FRL-622/v1/)|Optimization|Open question|
|FRL-623|[Can Matrix Hedge achieve dimension-free second-order variance and quantum-quantile regret on the spectraplex?](questions/FRL-623/v1/)|Learning theory|[Lean submission](solutions/FRL-623/v1/)|
|FRL-624|[Can offline trajectory RL achieve polynomial runtime under linear all-policy action-value realizability and concentrability?](questions/FRL-624/v1/)|Learning theory|Open question|
|FRL-625|[Can online nonstochastic control of an unknown linear system with purely adversarial disturbances achieve square-root policy regret?](questions/FRL-625/v1/)|Optimization|[Lean submission](solutions/FRL-625/v1/)|
|FRL-626|[Does uncoupled single-timescale policy gradient descent-ascent converge globally to the Nash equilibrium in zero-sum LQ dynamic games?](questions/FRL-626/v1/)|Optimization|[Lean submission](solutions/FRL-626/v1/)|
|FRL-627|[Can a linear bandit algorithm with unknown misspecification simultaneously match linear and finite-arm minimax regret?](questions/FRL-627/v1/)|Exploration|[Lean submission](solutions/FRL-627/v1/)|
|FRL-628|[Can a polynomial-time algorithm beat the 2-approximation barrier for heterogeneous monotone restless multi-armed bandits?](questions/FRL-628/v1/)|Planning|Open question|
|FRL-629|[Can a single dueling bandit algorithm achieve best-of-both-worlds regret for von Neumann or Copeland winners without a Condorcet winner?](questions/FRL-629/v1/)|Exploration|Open question|
|FRL-630|[Can single-loop unregularized Nash learning from human feedback achieve optimal last-iterate sample complexity with degenerate-support equilibria?](questions/FRL-630/v1/)|Optimization|[Lean submission](solutions/FRL-630/v1/)|
|FRL-631|[Can oracle-free online learning solve general well-conditioned low-rank predictive state representations in quasipolynomial time?](questions/FRL-631/v1/)|Partial observability|[Lean submission](solutions/FRL-631/v1/)|
|FRL-632|[Can a model-free online constrained MDP algorithm achieve hard zero constraint violation and square-root regret with unknown Slater margin?](questions/FRL-632/v1/)|Exploration|[Lean submission](solutions/FRL-632/v1/)|
|FRL-633|[Can an ERM-oracle-efficient local-simulator RL algorithm work under plain coverability and optimal action-value realizability?](questions/FRL-633/v1/)|Exploration|[Lean submission](solutions/FRL-633/v1/)|
|FRL-634|[Can radically uncoupled learning converge in polynomial time to approximate CCE or CE in general-sum discounted Markov games?](questions/FRL-634/v1/)|Planning|Open question|
|FRL-635|[Can an offline least-squares regression oracle achieve optimal contextual bandit regret under adversarial contexts?](questions/FRL-635/v1/)|Learning theory|[Lean submission](solutions/FRL-635/v1/)|
|FRL-636|[What is the exact horizon exponent in dynamic regret for model-free non-stationary episodic MDPs with unknown variation budget?](questions/FRL-636/v1/)|Exploration|[Lean submission](solutions/FRL-636/v1/)|
|FRL-637|[What is the exact dimension exponent in dynamic regret for non-stationary linear bandits with general time-varying action sets?](questions/FRL-637/v1/)|Exploration|[Lean submission](solutions/FRL-637/v1/)|
|FRL-638|[Do N-player closed-loop Nash equilibria of non-monotone mean-field games converge at a quantitative rate and select a canonical equilibrium?](questions/FRL-638/v1/)|Markov chains|[Lean submission](solutions/FRL-638/v1/)|
|FRL-639|[What geometric conditions characterize sublinear regret for online optimization of piecewise-Lipschitz functions under bandit feedback?](questions/FRL-639/v1/)|Learning theory|Open question|
|FRL-640|[Is there a polynomial-time asymptotically instance-optimal algorithm for online best-policy identification in communicating or linear MDPs?](questions/FRL-640/v1/)|Exploration|[Lean submission](solutions/FRL-640/v1/)|
|FRL-641|[Can a tractable adaptive LQG controller close the T^(2/3) to square-root regret gap without closed-loop persistence of excitation?](questions/FRL-641/v1/)|Partial observability|[Lean submission](solutions/FRL-641/v1/)|
|FRL-642|[Can model-free continuous-time q-learning achieve non-asymptotic sublinear regret on general nonlinear controlled diffusions?](questions/FRL-642/v1/)|Exploration|[Lean submission](solutions/FRL-642/v1/)|
|FRL-643|[Can a polynomial-time online controller achieve square-root regret on unknown bilinear or adversarially switched linear dynamical systems?](questions/FRL-643/v1/)|Optimization|[Lean submission](solutions/FRL-643/v1/)|
|FRL-644|[Can a model-free oracle-efficient algorithm achieve polynomial sample complexity and sharp horizon scaling in imitation learning from observation alone?](questions/FRL-644/v1/)|Imitation learning|[Lean submission](solutions/FRL-644/v1/)|
|FRL-645|[What is the trajectory-based sample complexity and unregularized identifiability of feasible reward sets in multi-agent inverse RL?](questions/FRL-645/v1/)|Imitation learning|[Lean submission](solutions/FRL-645/v1/)|
|FRL-646|[What is the exact network-topology and instance-dependent scaling of the transient cost of learning in multi-queue queueing bandits?](questions/FRL-646/v1/)|Markov chains|[Lean submission](solutions/FRL-646/v1/)|
|FRL-647|[Can optimization-free Follow-the-Perturbed-Leader achieve best-of-both-worlds regret for non-size-invariant combinatorial semi-bandits?](questions/FRL-647/v1/)|Exploration|[Lean submission](solutions/FRL-647/v1/)|
|FRL-648|[Does plain frequentist information-directed sampling achieve a non-asymptotic finite-time instance-dependent regret bound in linear bandits?](questions/FRL-648/v1/)|Exploration|[Lean submission](solutions/FRL-648/v1/)|
|FRL-649|[Can two-player parity games be solved in polynomial time, breaking the universal-tree quasipolynomial barrier?](questions/FRL-649/v1/)|Planning|Open question|
|FRL-650|[Does adaptivity strictly improve the competitive ratio of single-item prophet secretary beyond 0.7223, and can general matching prophet secretary beat 1 − 1/e?](questions/FRL-650/v1/)|Planning|Open question|
|FRL-651|[Does an input-queued switch admit O(n/(1−ρ)) total queue-size scaling uniformly across all large-system heavy-traffic regimes?](questions/FRL-651/v1/)|Markov chains|Conjecture|
|FRL-652|[What is the exact randomized competitive ratio of general-bid AdWords and edge-weighted online bipartite matching with free disposal?](questions/FRL-652/v1/)|Planning|Open question|
|FRL-653|[Can a polynomial-time algorithm compute an ε-approximate Nash equilibrium of a two-player bimatrix game for some ε strictly below 1/3?](questions/FRL-653/v1/)|Planning|Open question|
|FRL-654|[Does the Maxmin value of a zero-sum Markov chain game with incomplete information on both sides equal cav_I vex_II of the non-revealing value?](questions/FRL-654/v1/)|Partial observability|Open question|
|FRL-655|[What is the exact adversarial selectability constant of online contention resolution schemes for the matching polytope?](questions/FRL-655/v1/)|Planning|Open question|
|FRL-656|[Is emptiness decidable for k-ambiguous probabilistic automata when k ≥ 3, and in polynomial time when k = 2?](questions/FRL-656/v1/)|Partial observability|Open question|
|FRL-657|[What is the optimal anytime single-call last-iterate convergence rate for constrained stochastic monotone variational inequalities?](questions/FRL-657/v1/)|Optimization|Open question|
|FRL-658|[What is the exact minimax regret exponent for semiparametric contextual dynamic pricing with m-smooth unknown valuation noise?](questions/FRL-658/v1/)|Learning theory|Open question|
|FRL-659|[What is the exact worst-case exploitability rate of standard alternating CFR+ in two-player zero-sum extensive-form games?](questions/FRL-659/v1/)|Optimization|Open question|
|FRL-660|[What are the tight polynomial-time approximation ratio and adaptivity gap for Pandora's Box with general DAG precedence constraints?](questions/FRL-660/v1/)|Planning|Open question|
|FRL-661|[What are the necessary and sufficient weak-continuity conditions for the average-cost optimality equation in unbounded-cost Borel-space MDPs?](questions/FRL-661/v1/)|Markov chains|Open question|
|FRL-662|[What is the exact scale-adaptive regret frontier for multi-scale adversarial bandits and countably infinite multi-scale experts?](questions/FRL-662/v1/)|Exploration|Open question|
|FRL-663|[What is the exact minimax regret-inference Pareto frontier for multi-arm (K ≥ 3) and contextual adaptive experimental design?](questions/FRL-663/v1/)|Learning theory|Open question|
|FRL-664|[Do asymptotically good constant-alphabet tree codes admit an unconditional explicit polynomial-time construction?](questions/FRL-664/v1/)|Partial observability|Open question|
|FRL-665|[What is the exact asymptotic optimal expected rank in Robbins' full-information stopping problem?](questions/FRL-665/v1/)|Planning|Open question|
|FRL-666|[Are the Skolem Problem at order 5 and the Positivity Problem at order 6 unconditionally decidable for linear dynamical systems?](questions/FRL-666/v1/)|Markov chains|Open question|
|FRL-667|[What is the exact worst-case revenue approximation constant of selling separately or grand bundling for an independent additive buyer?](questions/FRL-667/v1/)|Optimization|Open question|
|FRL-668|[When does the sequence of static numeraire e-variables form a valid e-process, and what is the sequential log-growth penalty when it fails?](questions/FRL-668/v1/)|Learning theory|Open question|
|FRL-669|[What is the exact capacity and high-deletion scaling constant of the binary i.i.d. deletion channel?](questions/FRL-669/v1/)|Partial observability|Open question|
|FRL-670|[Can quantum shadow tomography eliminate the remaining log m factor to match the classical copy complexity?](questions/FRL-670/v1/)|Learning theory|Open question|
|FRL-671|[Is the All Substitutes and Complements demand-type family maximal for polynomial critical values in combinatorial contracts?](questions/FRL-671/v1/)|Optimization|Open question|
|FRL-672|[What is the exact optimal competitive ratio of online bipartite matching with arbitrary stochastic rewards?](questions/FRL-672/v1/)|Planning|Open question|
|FRL-673|[Are multi-dimensional stochastic energy-parity games decidable, and can exact single-dimensional quantitative values be decided?](questions/FRL-673/v1/)|Planning|Open question|
|FRL-674|[What is the exact minimax detection delay of constrained-sampling multi-stream quickest change detection with an unknown sparse post-change subset?](questions/FRL-674/v1/)|Exploration|Open question|
|FRL-675|[What is the exact cost-aware and finite-sample minimax complexity of active sequential hypothesis testing?](questions/FRL-675/v1/)|Exploration|Open question|
|FRL-676|[What is the minimax regret of Markov persuasion processes when transitions, priors, and receiver utilities are jointly unknown?](questions/FRL-676/v1/)|Partial observability|Open question|
|FRL-677|[Does single-sourcing lost-sales inventory control with positive lead time admit a PTAS, and what is its optimal non-stationary censored-demand regret?](questions/FRL-677/v1/)|Planning|Open question|
|FRL-678|[What are the tight minimax regret and inventory-constrained competitive ratios for dynamic assortment optimization beyond MNL?](questions/FRL-678/v1/)|Exploration|Open question|
|FRL-679|[Does simple random walk exhibit total-variation cutoff on every sequence of finite vertex-transitive bounded-degree spectral expanders?](questions/FRL-679/v1/)|Markov chains|Conjecture|
|FRL-680|[Does single-site Glauber dynamics for uniform proper q-colorings mix rapidly on every bounded-degree graph whenever q ≥ Δ + 2?](questions/FRL-680/v1/)|Markov chains|Conjecture|
|FRL-681|[Does every fair-division instance with n ≥ 4 additive agents and indivisible goods admit a complete EFX allocation?](questions/FRL-681/v1/)|Planning|Open question|
|FRL-682|[Do Glauber and Swendsen–Wang dynamics for the critical q = 4 two-dimensional Potts and random-cluster models mix in polynomial time?](questions/FRL-682/v1/)|Markov chains|Conjecture|
|FRL-683|[What is the exact universal additive maximin share (MMS) approximation constant in [3/4 + 3/3836, 39/40] and its tight online competitive ratio?](questions/FRL-683/v1/)|Planning|Open question|
|FRL-684|[Does spiked order-p Tensor PCA below λ ≍ n^{−p/4} reduce from standard Planted Clique, or admit a polynomial-time algorithm?](questions/FRL-684/v1/)|Learning theory|Open question|
|FRL-685|[What graph invariant tightly characterizes design-based minimax risk under arbitrary network interference, and can optimal designs be computed efficiently?](questions/FRL-685/v1/)|Exploration|Open question|
|FRL-686|[What are the exact minimax and ill-posedness-adaptive convergence rates for proximal causal functional estimation in the low-smoothness regime?](questions/FRL-686/v1/)|Learning theory|Open question|
|FRL-687|[What is the exact sample–communication trade-off for heterogeneity-adaptive linear speedup in asynchronous Markovian federated TD and Q-learning?](questions/FRL-687/v1/)|Optimization|Open question|
|FRL-688|[What are the exact breakdown point and tight finite-sample minimax error for Byzantine-robust distributed RL under heterogeneous MDPs?](questions/FRL-688/v1/)|Optimization|Open question|
|FRL-689|[What is the exact minimax regret scaling in low-rank matrix bandits and higher-order low-rank tensor bandits?](questions/FRL-689/v1/)|Exploration|Open question|
|FRL-690|[What is the exact necessary-and-sufficient characterization and computational complexity of replicator attractors beyond local sources?](questions/FRL-690/v1/)|Optimization|Open question|
|FRL-691|[What is the exact r-round adaptivity versus interventional budget frontier in active causal DAG discovery?](questions/FRL-691/v1/)|Exploration|Open question|
|FRL-692|[What are the necessary and sufficient effective-rank conditions for benign overfitting in bootstrapped Markovian linear TD(0) and overparameterized LSTD?](questions/FRL-692/v1/)|Learning theory|Open question|
|FRL-693|[What is the exact communication–sample Pareto frontier for decentralized multi-agent Markov games with linear speedup and polynomial agent scaling?](questions/FRL-693/v1/)|Exploration|Open question|
|FRL-694|[What is the exact sample complexity of differentially private PAC learning, and can any finite concept class force a superpolynomial gap over VC(C) + log* \|C\|?](questions/FRL-694/v1/)|Learning theory|Open question|
|FRL-695|[Does there exist a polynomial-time, poly(d) log(1/ε)-query deterministic first-order method for geodesically convex optimization on general Hadamard manifolds?](questions/FRL-695/v1/)|Optimization|Open question|
|FRL-696|[What is the exact first-order query complexity of non-log-concave sampling in relative Fisher information, and can any sampler break the d^(1/2) dimension barrier?](questions/FRL-696/v1/)|Markov chains|Open question|
|FRL-697|[For fixed q ≥ 5 communities in the sparse symmetric Stochastic Block Model below the Kesten–Stigum threshold, is weak recovery hard under standard assumptions or solvable in polynomial time?](questions/FRL-697/v1/)|Learning theory|Conjecture|
|FRL-698|[Under what kernel and energy conditions do pure Wasserstein-2 MMD/KSD flows and low-temperature mean-field Langevin dynamics converge globally without uniform log-Sobolev inequalities?](questions/FRL-698/v1/)|Optimization|Open question|
|FRL-699|[Can an oracle-efficient online algorithm achieve the minimax Õ(T^(2/3)) cumulative ℓ1-multicalibration error, closing the gap from Õ(T^(3/4))?](questions/FRL-699/v1/)|Learning theory|Open question|
|FRL-700|[Can a differentially private algorithm attain optimal nonsmooth stochastic convex optimization risk in near-linear Õ(n) subgradient queries across all (n, d, ε) in ℓ2 and ℓ1 geometries?](questions/FRL-700/v1/)|Optimization|Open question|
|FRL-701|[Can joint differentially private linear MDPs achieve an additive poly(d, H)/ε privacy cost in regret, and what is the sharp minimax regret of ε-LDP episodic RL?](questions/FRL-701/v1/)|Exploration|Open question|
|FRL-702|[What is the minimax L2 estimation rate for discontinuous Brenier optimal transport maps, and is continuous Sinkhorn contraction 1 − Θ(λ/c_∞) or 1 − Θ(λ^2/c_∞^2) for general bounded log-densities?](questions/FRL-702/v1/)|Optimization|Open question|
|FRL-703|[What are the minimax sample and deployment complexities of finding performative optima under unknown non-parametric smooth distribution maps?](questions/FRL-703/v1/)|Optimization|Open question|
|FRL-704|[What is the exact distribution-free minimax Pareto frontier between conditional-coverage error and prediction-set efficiency over infinite-dimensional covariate-shift classes?](questions/FRL-704/v1/)|Learning theory|Open question|
|FRL-705|[Can online RL achieve dynamic performative optimality and sharp √(t_mix T) mixing-time regret in stateful performative MDPs without regularizer dominance?](questions/FRL-705/v1/)|Exploration|Open question|
|FRL-706|[What is the exact minimax (1 − 1/e)-regret exponent for online continuous monotone DR-submodular maximization under one-point bandit and delayed feedback?](questions/FRL-706/v1/)|Exploration|Open question|
|FRL-707|[What is the exact minimax trade-off between finite-window coverage error and strongly-adaptive dynamic pinball regret in online conformal prediction under delay and policy shift?](questions/FRL-707/v1/)|Learning theory|Open question|
|FRL-708|[Under what conditions beyond strong monotonicity can uncoupled learning compute Performative Nash Equilibria, and what is the sharp multi-agent stability-versus-chaos boundary?](questions/FRL-708/v1/)|Planning|Open question|
|FRL-709|[Does the weighted k-server problem admit an f(k)-competitive algorithm on general metric spaces for k ≥ 3, and what is the exact randomized exponential rate on uniform metrics?](questions/FRL-709/v1/)|Planning|Open question|
|FRL-710|[What is the exact randomized competitive ratio of online minimum-cost metric matching on general metrics between Ω(log n) and O(log^2 n), and on the line between Ω(√log n) and O(log n)?](questions/FRL-710/v1/)|Planning|Open question|
|FRL-711|[Do discounted (s, a)-rectangular L1/TV robust MDPs (at fixed γ) or variable-γ L∞/L1 robust MDPs admit a strongly polynomial-time algorithm?](questions/FRL-711/v1/)|Optimization|[Lean submission](solutions/FRL-711/v1/)|
|FRL-712|[Under adaptive adversarial injections with unknown clean distribution, is every finite-VC class sublinearly learnable with abstention, what dimension characterizes it, and can learners be ERM-oracle-efficient?](questions/FRL-712/v1/)|Learning theory|Open question|
|FRL-713|[Does general-norm convex body chasing admit a poly(d, T)-time O(d)-competitive algorithm, can nested Euclidean chasing drop √log d, and what is the sharp rate for non-quadratic-growth SOCO?](questions/FRL-713/v1/)|Optimization|Open question|
|FRL-714|[What is the exact minimax log-loss regret of sequential probability assignment in the non-Donsker regime, and what is the non-asymptotic minimax redundancy for large-alphabet Markov sources?](questions/FRL-714/v1/)|Learning theory|Open question|
|FRL-715|[What is the exact computational complexity of static CVaR and EVaR MDPs beyond augmented dynamic programming, and can polynomial-time online linear-MDP RL achieve √(K/τ) static-CVaR regret?](questions/FRL-715/v1/)|Planning|Open question|
|FRL-716|[What geometric conditions separate T^(−1/2) from T^(−1/3) rates in bandit-feedback Blackwell approachability, and what tight enlargement is achievable with non-monotone approximation oracles?](questions/FRL-716/v1/)|Exploration|Open question|
|FRL-717|[Does there exist a UTM-invariant, non-dogmatic optimality criterion and universal RL agent over computable environments, and what are sharp interactive error bounds for computable Solomonoff approximations?](questions/FRL-717/v1/)|Learning theory|Open question|
|FRL-718|[What is the sharp minimax sample complexity of online interactive KL, χ2, and Wasserstein distributionally robust MDPs without vanishing-minimal-value, generative-model, or small-radius assumptions?](questions/FRL-718/v1/)|Exploration|Open question|
|FRL-719|[Can single-agent reset-free online convex MDPs achieve Õ(√T) regret, what is the minimax rate for bandit-feedback episodic CURL, and when are single-trial GUMDPs tractable?](questions/FRL-719/v1/)|Exploration|Open question|
|FRL-720|[What are the unconditional depth–width–chain-of-thought lower bounds for multi-layer Transformers, and what separates expressivity from gradient-descent learnability?](questions/FRL-720/v1/)|Representation learning|Open question|
|FRL-721|[Can a single best-of-both-worlds Bandits with Knapsacks algorithm attain O(log(T/B)) adversarial competitiveness when B = o(T), and does oracle-efficient best-of-both-worlds contextual BwK exist?](questions/FRL-721/v1/)|Exploration|Open question|
|FRL-722|[What is the sharp objective-dimension scaling in preference-free online multi-objective MDPs, and what is the complexity of globally recovering deterministic non-convex or linear-MDP Pareto fronts?](questions/FRL-722/v1/)|Exploration|Open question|
|FRL-723|[What is the sharp pretraining task complexity for Bayes-optimal in-context RL from suboptimal trajectories, and what are the exact trajectory-only multi-task low-rank RL minimax rates?](questions/FRL-723/v1/)|Representation learning|Open question|
|FRL-724|[Can a proper offline estimation oracle yield polynomial-time online estimation and DEC-optimal interactive decision making?](questions/FRL-724/v1/)|Learning theory|Open question|
|FRL-725|[Can model-free online estimation minimize the flipped Bellman divergence, and does the Optimistic DEC admit a matching minimax lower bound?](questions/FRL-725/v1/)|Learning theory|Open question|
|FRL-726|[What complexity measure closes the quadratic convex-class gap and non-convex hull barrier between the DEC and the fractional covering number?](questions/FRL-726/v1/)|Learning theory|Open question|
|FRL-727|[Can one interactive decision-making algorithm achieve both Graves–Lai instance-optimality and DEC minimax-optimality, and is the AEC burn-in necessary for expected regret?](questions/FRL-727/v1/)|Exploration|Open question|
|FRL-728|[Does feature-covariance coverability suffice for sample-efficient online exploration with linear value function approximation?](questions/FRL-728/v1/)|Exploration|Open question|
|FRL-729|[Can a regression-oracle-efficient online RL algorithm learn under coverability and Bellman completeness without weight-function realizability?](questions/FRL-729/v1/)|Exploration|Open question|
|FRL-730|[Does algorithmic modularity under latent dynamics strictly require stronger assumptions than statistical modularity, and can self-prediction succeed without optimism?](questions/FRL-730/v1/)|Exploration|Open question|
|FRL-731|[Can agnostic policy learning in rank-d Low-Rank MDPs under hybrid resets achieve poly(d) sample complexity via policy emulators?](questions/FRL-731/v1/)|Exploration|Open question|
|FRL-732|[Does vanilla single-sample Posterior Sampling for Reinforcement Learning (PSRL) without posterior inflation achieve minimax-optimal or polynomial frequentist regret?](questions/FRL-732/v1/)|Exploration|Open question|
|FRL-733|[Can surrogate-IDS or any Information-Directed Sampling algorithm achieve the minimax-optimal Õ(√(S A H^3 L)) Bayesian regret bound in episodic tabular MDPs?](questions/FRL-733/v1/)|Exploration|Conjecture|
|FRL-734|[Do Gittins index policies satisfy provable regret bounds in Bayesian optimization and Pandora's box, and can the Gittins index be efficiently computed for continuous-state Markov chains?](questions/FRL-734/v1/)|Exploration|Open question|
|FRL-735|[What is the sharp minimax zero-shot suboptimality and exact finite-rank reachable stochastic policy polytope for rank-d Forward–Backward and Soft Forward–Backward representations?](questions/FRL-735/v1/)|Successor representations|Open question|
|FRL-736|[Can a sub-quadratic, sample-based factorized stochastic approximation algorithm achieve Bellman–Newton's environment-independent convergence rate while actively learning the top-d successor subspace?](questions/FRL-736/v1/)|Successor representations|Open question|
|FRL-737|[How tightly can Generalized Policy Improvement compress the minimal ε-optimal policy basis relative to the ε-Convex Coverage Set, and what is the computational approximability of optimal k-policy GPI library selection?](questions/FRL-737/v1/)|Successor representations|[Lean submission](solutions/FRL-737/v1/)|
|FRL-738|[What is the exact stability–approximation–sample-complexity Pareto frontier for learning reward-agnostic off-policy TD(0)-stable representations without paying the non-normal eigenbasis condition number?](questions/FRL-738/v1/)|Representation learning|Open question|
|FRL-739|[What is the minimax model-free trajectory sample complexity of learning the top-k Laplacian eigenbasis via Graph Drawing Objectives in non-reversible MDPs?](questions/FRL-739/v1/)|Representation learning|Open question|
|FRL-740|[What is the tight polynomial-time approximability and sample complexity of the minimax Value-Polytope Representation Learning Problem (Adversarial Value Functions)?](questions/FRL-740/v1/)|Representation learning|Open question|
|FRL-741|[What is the sharp minimax sample complexity of Λ_B-stable low-rank PSRs, and is polynomial-sample online PSR learning possible without prior knowledge of core test sets?](questions/FRL-741/v1/)|Partial observability|Open question|
|FRL-742|[Given a valid finite-rank Observable Operator Model or linear PSR, what is the sharp finite-state HMM/POMDP approximation error and complexity of finding an ε-close stochastic realization?](questions/FRL-742/v1/)|Partial observability|Open question|
|FRL-743|[What is the sharp worst-case distortion exponent for embedding general n-state directed MDP value quasimetrics into convex combinations of quasipartitions and Poisson Quasimetric Embeddings?](questions/FRL-743/v1/)|Representation learning|Open question|
|FRL-744|[Can an asymmetric Hilbert or Finsler-quasimetric representation simultaneously achieve low-distortion embedding of directed temporal distances and linear zero-shot policy prompting?](questions/FRL-744/v1/)|Representation learning|Open question|
|FRL-745|[What is the exact Q*-recovery objective and offline sample complexity for planning-invariant horizon generalization in stochastic MDPs via quasimetric and successor-distance representations?](questions/FRL-745/v1/)|Successor representations|Open question|
|FRL-746|[Does the sample-based Best-of-n KL estimator upper-bound true KL divergence in expectation, and does W_0(D) universally bound the discrete win-rate–KL Pareto frontier?](questions/FRL-746/v1/)|Learning theory|Conjecture|
|FRL-747|[Can computationally efficient inference-time exploration extend beyond linear softmax policies, and can non-softmax training regularizers bypass the ETH barrier for proper alignment?](questions/FRL-747/v1/)|Exploration|Open question|
|FRL-748|[Can polynomial-time autoregressive learners break the next-token misspecification barrier C_apx = Ω(H) via sublinear H^c factors, non-iterative interaction, or expert-density access?](questions/FRL-748/v1/)|Imitation learning|Open question|
|FRL-749|[Does Test-Time Training admit an unconditional separation from global learning, an optimal adaptive compute–capacity scaling law, and multi-step multilayer softmax Transformer guarantees?](questions/FRL-749/v1/)|Learning theory|Open question|
|FRL-750|[Can any stationary policy extracted from Fitted Q-Iteration iterates break the Ω(H^4) horizon barrier, and what is the sharp moderate-state-space offline horizon rate?](questions/FRL-750/v1/)|Learning theory|Open question|
|FRL-751|[Can representation-aware or train–test co-designed inference-time alignment beat the black-box coverage skyline, and what is the sharp dense-vs-sparse verifier scaling separation?](questions/FRL-751/v1/)|Learning theory|Open question|
|FRL-752|[Is horizon-free regret achievable in adversarial unknown-transition MDPs under total-return normalization Σ_h r_k(s_h, a_h) ≤ 1 and under bandit feedback?](questions/FRL-752/v1/)|Exploration|Open question|
|FRL-753|[What is the minimax adaptive curriculum complexity and finite-sample REINFORCE/GRPO complexity for compositional RLVR under general verifiers and shared representations?](questions/FRL-753/v1/)|Optimization|Open question|
|FRL-754|[What is the minimax test-time meta-RL regret under λ-separation, and what minimal identifiability conditions yield sublinear-in-tasks logarithmic regret?](questions/FRL-754/v1/)|Exploration|Open question|
|FRL-755|[Are Pareto optimality, pairwise majority consistency, and ranking separability simultaneously achievable by a linear social choice rule for RLHF?](questions/FRL-755/v1/)|Learning theory|[Lean submission](solutions/FRL-755/v1/)|
|FRL-756|[Can finding the von Neumann winner under general non-transitive trajectory preferences in multi-step MDPs be reduced to single-player stochastic RL?](questions/FRL-756/v1/)|Learning theory|Open question|
|FRL-757|[What is the exact minimal coverage condition and minimax sample complexity for offline alignment under general non-transitive preferences?](questions/FRL-757/v1/)|Learning theory|Open question|
|FRL-758|[When are latent utility distributions identifiable from pairwise comparisons under hidden context, and what is the minimax sample complexity of unobserved-group pluralistic RLHF?](questions/FRL-758/v1/)|Learning theory|Open question|
|FRL-759|[What is the sharp statistical separation between explicit global reward modeling plus RL and Direct Preference Optimization under the generation–verification gap?](questions/FRL-759/v1/)|Learning theory|Open question|
|FRL-760|[What geometric criterion characterizes unhackable proxy rewards on infinite zero-measure policy manifolds, and what is the tight non-pessimistic Goodhart regret frontier?](questions/FRL-760/v1/)|Optimization|[Lean submission](solutions/FRL-760/v1/)|
|FRL-761|[What is the complexity of minimal multidimensional Markov reward dimension and the tight scalar-Markov approximation regret for MORL and risk-sensitive tasks?](questions/FRL-761/v1/)|Planning|[Lean submission](solutions/FRL-761/v1/)|
|FRL-762|[Does local-access planning under linear v*-realizability with a constant number of actions A = O(1) admit a polynomial-time algorithm?](questions/FRL-762/v1/)|Planning|Open question|
|FRL-763|[Is offline trajectory-based RL statistically tractable under Q*-realizability alone and all-policy concentrability?](questions/FRL-763/v1/)|Learning theory|Open question|
|FRL-764|[What structural proximity condition between Weak and Strong Proximity is necessary and sufficient for polynomial-query zero-shot RL generalization?](questions/FRL-764/v1/)|Learning theory|Open question|
|FRL-765|[Can reachability-free stochastic Contextual MDPs be reduced to offline least-squares regression with √T regret, and can oracle-efficient CMDP learning extend to low-rank CMDPs?](questions/FRL-765/v1/)|Learning theory|Open question|
|FRL-766|[Can a single deployable policy achieve policy-class-independent √(log\|A\|/n) zero-shot generalization error in multi-environment offline RL, and what rates hold under non-i.i.d. curricula?](questions/FRL-766/v1/)|Learning theory|Open question|
|FRL-767|[Can an oracle-efficient algorithm achieve minimax-optimal regret in known-structure Factored MDPs, and what are the exact arbitrary-graph and unknown-structure lower bounds?](questions/FRL-767/v1/)|Exploration|[Lean submission](solutions/FRL-767/v1/)|
|FRL-768|[Can an Exogenous MDP learner identify k endogenous factors among d variables in O(d^c) time independent of k, and is polynomial dependence on minimum reachability η^(−1) unavoidable?](questions/FRL-768/v1/)|Exploration|Open question|
|FRL-769|[Can an oracle-efficient planner implement factored-span-constrained learning in continuing Factored MDPs, and can the √(W Q) minimax regret gap be closed?](questions/FRL-769/v1/)|Exploration|Open question|
|FRL-770|[How does approximate (G, ε_R, ε_P)-symmetry breaking bound optimal-policy equivariance error and the minimax sample-complexity trade-off in structured MDPs?](questions/FRL-770/v1/)|Representation learning|Open question|
|FRL-771|[What decoder-free latent world-model loss and learned-model regularity condition achieve polynomial sample complexity under state-action coverage in stochastic MDPs?](questions/FRL-771/v1/)|Learning theory|[Lean submission](solutions/FRL-771/v1/)|
|FRL-772|[Does Value-Equivalent Sampling admit a prior-independent uniform information-ratio bound, and what minimal policy set suffices for capacity-limited Proper Value Equivalence?](questions/FRL-772/v1/)|Learning theory|[Lean submission](solutions/FRL-772/v1/)|
|FRL-773|[Can observation-predictive transition world models ever achieve strictly lower worst-case regret than Value-Targeted Regression over general realizable transition classes?](questions/FRL-773/v1/)|Learning theory|[Lean submission](solutions/FRL-773/v1/)|
|FRL-774|[When do jointly trained nonlinear self-predictive latent world models converge without collapse, and what separates EMA from detached stop-gradient target encoders?](questions/FRL-774/v1/)|Representation learning|Open question|
|FRL-775|[When do multi-step deterministic latent world models exist and remain learnable for value-equivalent planning in stochastic MDPs, and can a single calibrated loss jointly learn models and values?](questions/FRL-775/v1/)|Learning theory|Open question|
|FRL-776|[What is the optimal dimension-dependent regret–query frontier for safe learning under irreversible multichain dynamics, and does sublinear counterfactual regret survive without an exact OOD oracle?](questions/FRL-776/v1/)|Exploration|[Lean submission](solutions/FRL-776/v1/)|
|FRL-777|[What is the sharp minimax regret and safety-margin scaling under instantaneous hard state-and-action constraints with zero fatal violations?](questions/FRL-777/v1/)|Exploration|[Lean submission](solutions/FRL-777/v1/)|
|FRL-778|[Can a computationally efficient algorithm achieve horizon-free minimax regret Õ(d B_* √K) in linear and linear-mixture Stochastic Shortest Path under general costs (c_min = 0) and unknown B_*?](questions/FRL-778/v1/)|Exploration|Open question|
|FRL-779|[What is the minimax regret for adversarial Stochastic Shortest Path with unknown transitions and bandit feedback, and can parameter-free high-probability bounds be achieved?](questions/FRL-779/v1/)|Exploration|Open question|
|FRL-780|[How do finite-width feature learning and non-stationary online RL data streams break the distributional equivalence among Random Network Distillation, deep ensembles, and Bayesian posteriors?](questions/FRL-780/v1/)|Exploration|Open question|
|FRL-781|[Is there a formal algorithmic separation between incremental policy-cover exploration (PC-PG) and Bellman-backup methods under local transfer-error misspecification?](questions/FRL-781/v1/)|Exploration|[Lean submission](solutions/FRL-781/v1/)|
|FRL-782|[Can computationally efficient oracle-free nonlinear reward-free exploration match the Ω(H^3 d^2 / ε^2) rate, and what is the optimal sample complexity of active per-direction feature coverage?](questions/FRL-782/v1/)|Exploration|Open question|
|FRL-783|[What is the minimax regret of learning with options in Semi-Markov Decision Processes, and do unbounded sub-exponential option durations intrinsically degrade asymptotic option regret?](questions/FRL-783/v1/)|Exploration|Open question|
|FRL-784|[What is the complexity of the State-Marginal Vertex Discovery Problem, and what unsupervised skill-pretraining objective is minimax-optimal for policy-parameter-space adaptation?](questions/FRL-784/v1/)|Representation learning|Open question|
|FRL-785|[Under what spectral and initiation-set conditions do global-initiation eigenoptions reduce the ε-greedy random-walk covering length to polynomial while point-initiation covering options fail?](questions/FRL-785/v1/)|Successor representations|[Lean submission](solutions/FRL-785/v1/)|
|FRL-786|[Can repeating-subMDP hierarchies achieve sub-exponential stochastic exit-profile complexity and online equivalence-class discovery while preserving M√K regret?](questions/FRL-786/v1/)|Planning|Open question|
|FRL-787|[What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?](questions/FRL-787/v1/)|Partial observability|[Lean submission](solutions/FRL-787/v1/)|
|FRL-788|[Which parallel-trainable sequence architectures simultaneously achieve exact state tracking and polynomial online exploration in NC^1-complete non-mixing POMDPs?](questions/FRL-788/v1/)|Partial observability|[Lean submission](solutions/FRL-788/v1/)|
|FRL-789|[What structural invariant is necessary and sufficient for polynomial-sample and tractable POMDP off-policy evaluation under history-dependent logging?](questions/FRL-789/v1/)|Partial observability|Open question|
|FRL-790|[What model-free Bellman-error structural complexity measure and computationally efficient algorithm solve Hindsight-Observable POMDPs without revealing assumptions?](questions/FRL-790/v1/)|Partial observability|Open question|
|FRL-791|[Do nonlinear loss-of-plasticity manifolds trap finite-step SGD, what normal-curvature law governs escape time, and does recovery restore fresh-initialization generalization?](questions/FRL-791/v1/)|Optimization|[Lean submission](solutions/FRL-791/v1/)|
|FRL-792|[What stochastic gradient dynamics drive Hessian spectral collapse across continual tasks, and how do they generalize to non-symmetric bootstrapped RL semi-gradients?](questions/FRL-792/v1/)|Optimization|[Lean submission](solutions/FRL-792/v1/)|
|FRL-793|[What are the exact finite-width nonlinear effective-rank collapse dynamics in bootstrapped Q-learning, and what minimal regularizer guarantees both non-collapse and convergence to Q*?](questions/FRL-793/v1/)|Representation learning|[Lean submission](solutions/FRL-793/v1/)|
|FRL-794|[Can value-based deep RL compute–data–UTD power laws and optimal weight-reset and decay schedules be derived from first principles?](questions/FRL-794/v1/)|Optimization|Open question|
|FRL-795|[Why does unmodified gradient descent on self-attention over an experience-replay context prevent continual loss of plasticity while RNNs and MLPs collapse?](questions/FRL-795/v1/)|Optimization|[Lean submission](solutions/FRL-795/v1/)|
|FRL-796|[Can a single hybrid RL algorithm simultaneously beat offline-only and online-only minimax rates without single-policy concentrability, and are optimism and pessimism strictly beneficial?](questions/FRL-796/v1/)|Learning theory|Conjecture|
|FRL-797|[What structural conditions are necessary for pretrained value adaptation, and can online adaptation avoid linear misspecification regret and close the dH scaling gap?](questions/FRL-797/v1/)|Learning theory|Open question|
|FRL-798|[What is the tight consistency–robustness Pareto frontier for learning-augmented RL with untrusted value or structural advice under function approximation?](questions/FRL-798/v1/)|Exploration|Open question|
|FRL-799|[What is the exact query complexity and structural capacity dimension of Test-Time Training for approximate sampling from tilted sequence distributions?](questions/FRL-799/v1/)|Learning theory|[Lean submission](solutions/FRL-799/v1/)|
|FRL-800|[What is the sharp horizon–particle frontier, N-rate, and weaker-than-χ^2 accuracy law for parallel particle filtering with imperfect process verifiers?](questions/FRL-800/v1/)|Exploration|[Lean submission](solutions/FRL-800/v1/)|
|FRL-801|[What distribution-level threshold separates multi-class finite-sample convergence from class collapse in unsupervised Test-Time Adaptation, and does momentum accelerate recovery?](questions/FRL-801/v1/)|Optimization|Open question|
|FRL-802|[What governs the stability–expressivity–capacity frontier and silent rank collapse of deep Test-Time-Training memory layers with momentum and nonconvex inner losses?](questions/FRL-802/v1/)|Representation learning|Open question|
|FRL-803|[What is the exact parallel-versus-sequential test-time compute frontier for bounded-depth Transformers and sequential reward-filtered inference?](questions/FRL-803/v1/)|Learning theory|[Lean submission](solutions/FRL-803/v1/)|
|FRL-804|[What coupled phase-transition threshold separates stable learning from collapse in label-free majority-voting Test-Time RL, and how can adaptive TTRL be certified anytime?](questions/FRL-804/v1/)|Optimization|Open question|
|FRL-805|[When do non-convex neural optimization dynamics achieve coherence-based Bregman self-improvement, and how does generator-invariant rigidity extend to general convex sets?](questions/FRL-805/v1/)|Learning theory|[Lean submission](solutions/FRL-805/v1/)|
|FRL-806|[What are the arbitrary-query lower bounds, neural representation dynamics, and generator–verifier compute laws for amortized self-improvement?](questions/FRL-806/v1/)|Learning theory|Open question|
|FRL-807|[Does gradient flow on multi-layer non-looped, small-context looped, or softmax Transformers globally converge to multi-step in-context gradient descent with test-time loop extrapolation?](questions/FRL-807/v1/)|Optimization|Open question|
|FRL-808|[What governs the end-to-end nonlinear ICL-versus-TTT separation and trajectory-level Bayes-optimal test-time adaptation beyond frozen kernels?](questions/FRL-808/v1/)|Learning theory|Open question|
|FRL-809|[Can random-order continual linear classification, convex POCS, and smooth interpolating last-iterate SGD achieve a logarithm-free O(1/k) rate?](questions/FRL-809/v1/)|Optimization|[Lean submission](solutions/FRL-809/v2/)|
|FRL-810|[How do deep network architectures determine the regularity moduli and non-exponential-in-depth convergence basins of continual learning in homogeneous DNNs?](questions/FRL-810/v1/)|Optimization|Open question|
|FRL-811|[Does any O(D^2)-memory quadratic weighting scheme prevent forgetting in continual linear classification, and what is the exact implicit bias of early-stopped continual gradient flow?](questions/FRL-811/v1/)|Learning theory|[Lean submission](solutions/FRL-811/v1/)|
|FRL-812|[What are the necessary and sufficient task-subspace geometric conditions for sample replay to reduce rather than increase forgetting in continual linear regression?](questions/FRL-812/v1/)|Learning theory|[Lean submission](solutions/FRL-812/v1/)|
|FRL-813|[Does weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) force memory growth with the task count T under a finite-precision bit model?](questions/FRL-813/v1/)|Learning theory|[Lean submission](solutions/FRL-813/v1/)|
|FRL-814|[What is the minimax memory–accuracy frontier for improper continual feature extraction with shared nonlinear representations?](questions/FRL-814/v1/)|Representation learning|Open question|
|FRL-815|[Is the matrix-PSD condition necessary for zero incrementality loss in capacity-constrained LQG continual learning, and what is the optimal low-capacity rate-distortion and continual-RL frontier?](questions/FRL-815/v1/)|Learning theory|[Lean submission](solutions/FRL-815/v1/)|
|FRL-816|[Can a parameter-free algorithm attain minimax-optimal dynamic regret in infinite-horizon average-reward non-stationary MDPs when L, Δ, and D_max are all simultaneously unknown?](questions/FRL-816/v1/)|Exploration|Open question|
|FRL-817|[Can model-free Natural Actor-Critic attain the minimax Õ(Δ_T^(1/3) T^(2/3)) dynamic regret in non-stationary average-reward MDPs?](questions/FRL-817/v1/)|Optimization|Conjecture|
|FRL-818|[Can a state-space-free poly(d, H, A, K)-time algorithm attain minimax-optimal dynamic regret in adversarial linear mixture MDPs with unknown transitions?](questions/FRL-818/v1/)|Exploration|Open question|
|FRL-819|[Under SETH, does dynamic ε-value maintenance under local updates in linear or function-approximation MDPs require near-linear-in-d amortized update time?](questions/FRL-819/v1/)|Planning|Conjecture|
|FRL-820|[Can non-stationary MDPs with general function approximation achieve the sharp L^(1/3) variation-budget exponent without knowing local transition variations?](questions/FRL-820/v1/)|Exploration|Open question|
|FRL-821|[Are Xiao's strong gradient-mapping domination and the proximal Polyak–Łojasiewicz condition mutually equivalent, and what quantitative gradient dominance holds in finite-horizon MDPs?](questions/FRL-821/v1/)|Optimization|[Lean submission](solutions/FRL-821/v1/)|
|FRL-822|[Can computationally tractable parametric Policy Mirror Descent overcome contextual coupling for deterministic and implicit generative (diffusion) policies?](questions/FRL-822/v1/)|Optimization|Open question|
|FRL-823|[Does single-timescale Actor-Critic admit an explicit O(μ^(−1)/√t) discrete-time Lyapunov function, and can first-order single-loop PG achieve Õ(ε^(−2)) global sample complexity without uniform Fisher non-degeneracy?](questions/FRL-823/v1/)|Optimization|Conjecture|
|FRL-824|[Does online actor–critic coupling induce a persistent finite-width bias across NTK-to-mean-field scalings β in (1/2, 1], and what are the optimal layerwise scalings for deep neural Actor-Critic?](questions/FRL-824/v1/)|Optimization|Conjecture|
|FRL-825|[Does standard unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no explicit KL trust region converge globally, and what is its sharp closed-loop stability boundary?](questions/FRL-825/v1/)|Optimization|[Lean submission](solutions/FRL-825/v1/)|
|FRL-826|[What is the minimax horizon–group-size–staleness frontier for synchronous and asynchronous GRPO under trajectory versus token importance correction and finite-G normalization bias?](questions/FRL-826/v1/)|Optimization|[Lean submission](solutions/FRL-826/v1/)|
|FRL-827|[What first-principles theory governs the entropy–performance law, optimal entropy trajectory, and pass-at-1 versus pass-at-k inversion and support-expansion frontier in RLVR?](questions/FRL-827/v1/)|Exploration|[Lean submission](solutions/FRL-827/v1/)|
|FRL-828|[When do target networks alone (η = 0) overcome the deadly triad, is the truncated projected Bellman fixed point unique, and can finite-sample DQN converge without Bellman completeness?](questions/FRL-828/v1/)|Optimization|[Lean submission](solutions/FRL-828/v1/)|
|FRL-829|[Under Asadi et al.'s changing-objective optimization paradigm for TD, does semi-gradient TD enjoy free monotonic residual descent, and how does it extend to stochastic K-step and non-convex neural TD?](questions/FRL-829/v1/)|Optimization|[Lean submission](solutions/FRL-829/v1/)|
|FRL-830|[Can standard Q-learning with overestimation bias admit multiple non-optimal approximate fixed points, and what is the finite-time sample complexity of correlated Clipped Double Q-learning?](questions/FRL-830/v1/)|Optimization|Open question|
|FRL-831|[Can finite-width, discrete-time stochastic neural TD and soft Q-learning converge with vanishing noise bias in the mean-field regime and provably beat NTK on general MDPs?](questions/FRL-831/v1/)|Representation learning|Open question|
|FRL-832|[What is the optimal instance-dependent sample complexity for finding an ε-approximate Nash equilibrium in general noisy two-player zero-sum matrix games?](questions/FRL-832/v1/)|Learning theory|[Lean submission](solutions/FRL-832/v1/)|
|FRL-833|[Does Online Sabotaged Shortest Path admit a polynomial-time collapsed algorithm with low specialist regret?](questions/FRL-833/v1/)|Optimization|[Lean submission](solutions/FRL-833/v1/)|
|FRL-834|[Must every non-adaptive stochastic approximation algorithm query suboptimal iterates infinitely often?](questions/FRL-834/v1/)|Optimization|[Lean submission](solutions/FRL-834/v1/)|
|FRL-835|[What is the optimal gap-dependent pseudo-regret for stochastic decision-theoretic online learning under pure ε-differential privacy?](questions/FRL-835/v1/)|Learning theory|[Lean submission](solutions/FRL-835/v1/)|
|FRL-836|[Can fixed-confidence pure exploration match Theorem 33.5 in finite time without ad-hoc forced exploration, and what characterizes instance-dependent simple regret?](questions/FRL-836/v1/)|Exploration|[Lean submission](solutions/FRL-836/v1/)|
|FRL-837|[Can local policy optimization under unknown transitions achieve first-order best-of-both-worlds regret and eliminate the comparator corruption penalty C(π)?](questions/FRL-837/v1/)|Exploration|Open question|
|FRL-838|[What is the optimal non-asymptotic sample complexity of partially observed linear system identification under process noise, and how do weighted subspace realizations compare?](questions/FRL-838/v1/)|Partial observability|[Lean submission](solutions/FRL-838/v1/)|
|FRL-839|[What is the exact system-theoretic parameter dependence in finite-sample adaptive LQR regret?](questions/FRL-839/v1/)|Optimization|[Lean submission](solutions/FRL-839/v1/)|
|FRL-840|[What are the sharp horizon, localized-cost, and minimax lower bounds for the Kernelized Nonlinear Regulator, and can PE-free adaptive nonlinear control produce admissible disturbances?](questions/FRL-840/v1/)|Optimization|Conjecture|
|FRL-841|[Can constrained nonlinear Model Predictive Control with learned dynamics simultaneously guarantee recursive feasibility, reference-free terminal design, and tight dynamic regret?](questions/FRL-841/v1/)|Planning|Open question|
|FRL-842|[How hard is it to certify a reward model’s training distribution?](questions/FRL-842/v1/)|Optimization|[Lean submission](solutions/FRL-842/v1/)|
|FRL-843|[How many audits suffice to pool proxy scores across sampling budgets?](questions/FRL-843/v1/)|Learning theory|Open question|
|FRL-844|[Which policy limits regret when the proxy’s correlation with true reward is unknown?](questions/FRL-844/v1/)|Optimization|[Lean submission](solutions/FRL-844/v1/)|
|FRL-845|[When are an evaluator’s partial observations enough to learn a good policy?](questions/FRL-845/v1/)|Learning theory|Open question|
|FRL-846|[Do comparisons of sampled returns identify the best policies?](questions/FRL-846/v1/)|Learning theory|Open question|
|FRL-847|[When must policy-preserving reward shaping come from a potential?](questions/FRL-847/v1/)|Planning|[Lean submission](solutions/FRL-847/v1/)|
|FRL-848|[Can preference learning match both the best query exponent and the smaller dimension?](questions/FRL-848/v1/)|Learning theory|Open question|
|FRL-849|[Can one learner adapt to both stable and adversarial action preferences?](questions/FRL-849/v1/)|Learning theory|Open question|
|FRL-850|[What is the best regret rate for kernel MDPs with trajectory comparisons?](questions/FRL-850/v1/)|Learning theory|Open question|
|FRL-851|[Can one expert action per visit suffice for agnostic online imitation?](questions/FRL-851/v1/)|Imitation learning|[Lean submission](solutions/FRL-851/v1/)|
|FRL-852|[Can expert variance control regret when imitation stops early?](questions/FRL-852/v1/)|Imitation learning|Open question|
|FRL-853|[Which missing time steps preserve the Reset Cliff imitation guarantee?](questions/FRL-853/v1/)|Imitation learning|Open question|
|FRL-854|[Which transition kernels give the same optimal actions for every state reward?](questions/FRL-854/v1/)|Representation learning|Open question|
|FRL-855|[Can the same deployments achieve both stability guarantees?](questions/FRL-855/v1/)|Learning theory|Open question|
|FRL-856|[How does the unavoidable cost of policy-dependent dynamics scale with the horizon?](questions/FRL-856/v1/)|Learning theory|Open question|
|FRL-857|[How many policies are needed to preserve a mixture’s global stability?](questions/FRL-857/v1/)|Learning theory|Open question|
|FRL-858|[Can directed feedback graphs achieve small-loss regret without time logarithms?](questions/FRL-858/v1/)|Learning theory|Open question|
|FRL-859|[What controls logarithmic regret in hard partial monitoring games?](questions/FRL-859/v1/)|Learning theory|Open question|
|FRL-860|[Can underestimating delayed rewards cause linear regret in DUCRL2?](questions/FRL-860/v1/)|Learning theory|[Lean submission](solutions/FRL-860/v1/)|

Open questions and conjectures reflect a dated literature search. A conjecture includes a proposed answer by the original authors. A preprint claim means that a public manuscript reports an answer under the recorded assumptions and proof review is pending. Further evidence may change any label.

The [reward learning guide](https://frontierrltheory.com/paths.html#reward-learning) groups questions on incomplete supervision, reward noise and reward hacking. [FRL-295](questions/FRL-295/v2/) records an external AI-generated claim about KL-regularized planning. The report addresses the narrower linear-inequality question, while the authors’ broader regularization problem extends beyond that case. Its source digest covers the raw Markdown file in the cited commit. Schema 1 treats that unpaginated report as one document, with a section in the evidence locator.

[Full edition ZIP](https://frontierrltheory.com/downloads/frontierrl-2026.37.zip) · [Latest complete JSON](https://frontierrltheory.com/downloads/catalogue.json) · [Question index](data/catalogue.json) · [Complete BibTeX](https://frontierrltheory.com/downloads/sources.bib) · [Part 1](data/sources.bib) · [Part 2](data/sources-02.bib) · [Part 3](data/sources-03.bib) · [Verification](VERIFICATION.md) · [Contributing](CONTRIBUTING.md)

Joining the BibTeX parts in order with one blank line between them reproduces the complete download. The ZIP includes the complete schema 1 catalogue. From edition 2026.7, the GitHub index uses schema 2. It lists each question’s path and SHA-256 digest alongside the digest of the complete catalogue. Every revision and its sources remain available in this repository.

To reconstruct the complete JSON offline, read the indexed files in order, collect each `question` into `questions` and merge their `sources` by key into `papers`. Use `schema` 1 with the index’s `edition` and `as_of`. Serialize as compact UTF-8 JSON with sorted object keys, unescaped Unicode and one final newline.
