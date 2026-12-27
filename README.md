# FrontierRL

[Research library](https://frontierrltheory.com/) · [Open questions](https://frontierrltheory.com/?scope=open#questions) · [Bandits](https://frontierrltheory.com/?topic=Bandits#questions) · [Reward learning](https://frontierrltheory.com/?topic=Reward+learning#questions) · [Results](https://frontierrltheory.com/results) · [Data](https://frontierrltheory.com/data)

Edition 2026.36 · Reviewed 27 Dec 2026

The 841 questions come from the reinforcement learning literature. **689** have no listed answer, **141** have a FrontierRL Lean submission and **3** have an answer published elsewhere. Another **8** have external claims awaiting proof review. Seven are preprints. [FRL-295](questions/FRL-295/v2/) records an AI-generated report in the same catalogue category. It has no FrontierRL proof. The original question files preserve the literature review at the time of each revision.

## FrontierRL solutions

These submissions include partial results and answers under explicit assumptions. Lean checked the named propositions. Each article identifies the questions that remain open. **Human technical review is pending.** Each entry separates the result from prior work and identifies the scope of the formal proof. We make no claim of priority.

[Submissions index](data/submissions.json) · [Check the proofs](VERIFICATION.md) · [Report earlier work](CONTRIBUTING.md)

[**FRL-014 · Sharp memory bounds for partially observed control**](solutions/FRL-014/v1/) · Proof

Yes. A controller can need on the order of (log K)² bits even if each observation reveals the state with probability at least 99%. At perfect sensing, the current observation and clock suffice.

[One-pager](solutions/FRL-014/v1/summary.md) · [Paper](solutions/FRL-014/v1/manuscript.md) · [Lean](solutions/FRL-014/v1/lean/Solution.lean) · [Prior work](solutions/FRL-014/v1/review/literature.md)

[**FRL-022 · An exploration threshold for QV-learning**](solutions/FRL-022/v1/) · Disproof

No. In a three-state game, both tables converge but the greedy policy can be wrong. With the same visit-count step on both updates, changing only how fast exploration decays reverses the learned preference.

[One-pager](solutions/FRL-022/v1/summary.md) · [Paper](solutions/FRL-022/v1/manuscript.md) · [Lean](solutions/FRL-022/v1/lean/Solution.lean) · [Prior work](solutions/FRL-022/v1/review/literature.md)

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

[**FRL-068 · How much data reveals the long-run variance of rewards?**](solutions/FRL-068/v1/) · Lower bounds

The cost jumps at three states. With Poisson norm at most one and a gap floor a satisfying aS ≤ 1/8, accuracy ε ≤ 2⁻¹⁸ costs order 1/ε² transitions on two states and 1/(aε²) from three states on.

[One-pager](solutions/FRL-068/v1/summary.md) · [Paper](solutions/FRL-068/v1/manuscript.md) · [Lean](solutions/FRL-068/v1/lean/Solution.lean) · [Prior work](solutions/FRL-068/v1/review/literature.md)

[**FRL-070 · Must greedy preference learning pay an exponential cost?**](solutions/FRL-070/v1/) · Lower bound

Yes. With a fixed reference sampler, just three actions and two possible preference models can force an exponential cost. Even breaking every likelihood tie in favor of the truth cannot prevent it.

[One-pager](solutions/FRL-070/v1/summary.md) · [Paper](solutions/FRL-070/v1/manuscript.md) · [Lean](solutions/FRL-070/v1/lean/Solution.lean) · [Prior work](solutions/FRL-070/v1/review/literature.md)

[**FRL-084 · Efficient control from one score per episode**](solutions/FRL-084/v1/) · Proof

Yes. A learner can match the optimal leading regret rate in polynomial time after a large polynomial startup. Lean checks the regret bound. The bit-time proof is written.

[One-pager](solutions/FRL-084/v1/summary.md) · [Paper](solutions/FRL-084/v1/manuscript.md) · [Lean](solutions/FRL-084/v1/lean/Solution.lean) · [Prior work](solutions/FRL-084/v1/review/literature.md)

[**FRL-086 · A test for stable but suboptimal predictive features**](solutions/FRL-086/v1/) · Characterization

A worse feature space is stable exactly when every action preserves it and each retained eigenvalue profile has a larger dot product with itself than with any distinct omitted profile.

[One-pager](solutions/FRL-086/v1/summary.md) · [Paper](solutions/FRL-086/v1/manuscript.md) · [Lean](solutions/FRL-086/v1/lean/Solution.lean) · [Prior work](solutions/FRL-086/v1/review/literature.md)

[**FRL-158 · Can the same local shortcut help on one map and hurt on another?**](solutions/FRL-158/v1/) · Construction

Yes. At every observation radius, two trees of equal size can look identical around the start and shortcut endpoints, yet the edge speeds up coverage on one and slows it down on the other. Even their degree counts can agree.

[One-pager](solutions/FRL-158/v1/summary.md) · [Paper](solutions/FRL-158/v1/manuscript.md) · [Lean](solutions/FRL-158/v1/lean/Solution.lean) · [Prior work](solutions/FRL-158/v1/review/literature.md)

[**FRL-194 · A three-step cycle in ordinary cross-entropy policy updates**](solutions/FRL-194/v1/) · Disproof

No. In a six-state example, the best action changes at every step. After three updates the logits and exact action values return to where they started. Every state receives positive weight and has a unique optimal action.

[One-pager](solutions/FRL-194/v1/summary.md) · [Paper](solutions/FRL-194/v1/manuscript.md) · [Lean](solutions/FRL-194/v1/lean/Solution.lean) · [Prior work](solutions/FRL-194/v1/review/literature.md)

[**FRL-202 · The value of a second well-sampled arm**](solutions/FRL-202/v1/) · Proof

Two tests on expected arm counts give the minimax loss up to logarithmic factors. With two winners among three arms, shifting samples between the two most common arms can turn a vanishing loss into a permanent error.

[One-pager](solutions/FRL-202/v1/summary.md) · [Paper](solutions/FRL-202/v1/manuscript.md) · [Lean](solutions/FRL-202/v1/lean/Solution.lean) · [Prior work](solutions/FRL-202/v1/review/literature.md)

[**FRL-275 · When hindsight training forgets a goal**](solutions/FRL-275/v1/) · Disproof

No. With arbitrarily small transition noise, every accumulation point of the policy chooses the wrong switch at one command. At zero noise the agent learns the right switch in one update. The average score from the original starts still approaches the optimum.

[One-pager](solutions/FRL-275/v1/summary.md) · [Paper](solutions/FRL-275/v1/manuscript.md) · [Lean](solutions/FRL-275/v1/lean/Solution.lean) · [Prior work](solutions/FRL-275/v1/review/literature.md)

[**FRL-276 · Local sampling bounds for truncated successor representations**](solutions/FRL-276/v1/) · Proof

Yes. With known positive invariant weights, a singular value gap and enough independent samples per state, the sampling penalty need only compare neighbors. In a corridor, this can replace an exponential factor by a constant.

[One-pager](solutions/FRL-276/v1/summary.md) · [Paper](solutions/FRL-276/v1/manuscript.md) · [Lean](solutions/FRL-276/v1/lean/Solution.lean) · [Prior work](solutions/FRL-276/v1/review/literature.md)

[**FRL-302 · At which beliefs can a finite-block forgetting bound vanish?**](solutions/FRL-302/v1/) · Proof

The rate can approach zero in two ways. The occupied components can have linearly dependent word probabilities. Or a missing state can avoid every occupied joint outcome and share each of its words with a state whose joint outcomes are disjoint from its own.

[One-pager](solutions/FRL-302/v1/summary.md) · [Paper](solutions/FRL-302/v1/manuscript.md) · [Lean](solutions/FRL-302/v1/lean/Solution.lean) · [Prior work](solutions/FRL-302/v1/review/literature.md)

[**FRL-316 · When LUCB1 has a polynomial stopping tail**](solutions/FRL-316/v1/) · Disproof

No. With one 75% coin and two fair coins, the stopping time has a polynomial tail. Lower one fair coin’s chance of heads to 49% and the tail eventually falls exponentially.

[One-pager](solutions/FRL-316/v1/summary.md) · [Paper](solutions/FRL-316/v1/manuscript.md) · [Lean](solutions/FRL-316/v1/lean/Solution.lean) · [Prior work](solutions/FRL-316/v1/review/literature.md)

[**FRL-317 · Ordinary averages after adaptive Neyman allocation**](solutions/FRL-317/v1/) · Proof

Yes. With two Gaussian arms and fixed variance bounds, clipped Neyman allocation and ordinary sample means attain the local error exponent of an allocation that knows both variances.

[One-pager](solutions/FRL-317/v1/summary.md) · [Paper](solutions/FRL-317/v1/manuscript.md) · [Lean](solutions/FRL-317/v1/lean/Solution.lean) · [Prior work](solutions/FRL-317/v1/review/literature.md)

[**FRL-318 · How often does a bounded bandit keep pulling the wrong arm?**](solutions/FRL-318/v1/) · Proof

Yes. A moment of the better arm gives the exact exponent. It also predicts when rare runs make the second moment of pseudo-regret grow polynomially.

[One-pager](solutions/FRL-318/v1/summary.md) · [Paper](solutions/FRL-318/v1/manuscript.md) · [Lean](solutions/FRL-318/v1/lean/Solution.lean) · [Prior work](solutions/FRL-318/v1/review/literature.md)

[**FRL-319 · The cost of a slow duplicate test in nested UCB**](solutions/FRL-319/v1/) · Disproof

No. With three types, a duplicate can look different for so long that the learner keeps missing the best type. A second check on when to explore restores logarithmic regret.

[One-pager](solutions/FRL-319/v1/summary.md) · [Paper](solutions/FRL-319/v1/manuscript.md) · [Lean](solutions/FRL-319/v1/lean/Solution.lean) · [Prior work](solutions/FRL-319/v1/review/literature.md)

[**FRL-320 · Does full-count Maillard sampling attain optimal regret for exponential rewards?**](solutions/FRL-320/v1/) · Disproof

No. For any two distinct positive means, rare runs after a small reward from the better arm add a second logarithmic cost. Even the lower limit of regret divided by log T exceeds the optimal coefficient.

[One-pager](solutions/FRL-320/v1/summary.md) · [Paper](solutions/FRL-320/v1/manuscript.md) · [Lean](solutions/FRL-320/v1/lean/Solution.lean) · [Prior work](solutions/FRL-320/v1/review/literature.md)

[**FRL-321 · Can clipped Gaussian Thompson sampling attain both optimal regret rates?**](solutions/FRL-321/v1/) · Proof

Yes. With α = 4 and ρ = 1, clipped Gaussian scores attain the optimal worst-case rate up to initialization and the exact long-run regret coefficient. The same settings work for every number of arms and every horizon in the question.

[One-pager](solutions/FRL-321/v1/summary.md) · [Paper](solutions/FRL-321/v1/manuscript.md) · [Lean](solutions/FRL-321/v1/lean/Solution.lean) · [Prior work](solutions/FRL-321/v1/review/literature.md)

[**FRL-394 · Can every fixed emphasis decay still permit unstable average-reward TD?**](solutions/FRL-394/v1/) · Proof

Yes. For every fixed decay 0 < β < 1, one four-state example has an unstable mean update for every positive reward-rate gain. In a second example, the online estimates can diverge even with bounded traces and nearly identical policies.

[One-pager](solutions/FRL-394/v1/summary.md) · [Paper](solutions/FRL-394/v1/manuscript.md) · [Lean](solutions/FRL-394/v1/lean/Solution.lean) · [Prior work](solutions/FRL-394/v1/review/literature.md)

[**FRL-431 · Does minimax-optimal Sequential Halving retain its instance-dependent error rate?**](solutions/FRL-431/v1/) · Disproof

No. Two arms can reach the final round with certainty, yet the fresh comparison gets too few samples. The error probability stays at least 3/32 as the proposed bound tends to zero. A different allocation achieves both rates up to logarithmic factors.

[One-pager](solutions/FRL-431/v1/summary.md) · [Paper](solutions/FRL-431/v1/manuscript.md) · [Lean](solutions/FRL-431/v1/lean/Solution.lean) · [Prior work](solutions/FRL-431/v1/review/literature.md)

[**FRL-432 · Can many tied best arms give logarithm-free minimax regret?**](solutions/FRL-432/v1/) · Proof

Yes. Sampling arm labels with replacement and keeping a separate estimate for each position gives the sharp regret rate, even when almost all arms are optimal. The policy uses the known number of optimal arms.

[One-pager](solutions/FRL-432/v1/summary.md) · [Paper](solutions/FRL-432/v1/manuscript.md) · [Lean](solutions/FRL-432/v1/lean/Solution.lean) · [Prior work](solutions/FRL-432/v1/review/literature.md)

[**FRL-452 · How many eigenoptions suffice to cover every state with termination sets?**](solutions/FRL-452/v1/) · Proof

No finite library always suffices. With ternary weights and a fixed basis, every library can fail at a single state. When coverage is possible, the largest minimum grows linearly with the number of states.

[One-pager](solutions/FRL-452/v1/summary.md) · [Paper](solutions/FRL-452/v1/manuscript.md) · [Lean](solutions/FRL-452/v1/lean/Solution.lean) · [Prior work](solutions/FRL-452/v1/review/literature.md)

[**FRL-453 · Does finite-candidate TD InfoNCE fitting recover the true successor measure?**](solutions/FRL-453/v1/) · Counterexample

No. In a two-state chain with two candidates, every exact fit sequence converges to the wrong future distribution. The limiting maximum row error in ℓ₁ is 2/99.

[One-pager](solutions/FRL-453/v1/summary.md) · [Paper](solutions/FRL-453/v1/manuscript.md) · [Lean](solutions/FRL-453/v1/lean/Solution.lean) · [Prior work](solutions/FRL-453/v1/review/literature.md)

[**FRL-476 · Can a delayed-feedback bandit learn with only a few tracking slots?**](solutions/FRL-476/v1/) · Upper bound

Yes. If the current delay is announced before each play, the learner reaches the target regret bound with any positive number of tracking slots. It can run without knowing the horizon or total delay.

[One-pager](solutions/FRL-476/v1/summary.md) · [Paper](solutions/FRL-476/v1/manuscript.md) · [Lean](solutions/FRL-476/v1/lean/Solution.lean) · [Prior work](solutions/FRL-476/v1/review/literature.md)

[**FRL-484 · Does the Bayesian regret game have a value for Dirichlet-product priors?**](solutions/FRL-484/v1/) · Counterexample

No. With two states and two actions, committing to the prior first gives worst-case regret ¼. Committing to the policy first gives ½. Mixing the independent priors can erase the gap.

[One-pager](solutions/FRL-484/v1/summary.md) · [Paper](solutions/FRL-484/v1/manuscript.md) · [Lean](solutions/FRL-484/v1/lean/Solution.lean) · [Prior work](solutions/FRL-484/v1/review/literature.md)

[**FRL-494 · Can hybrid imitation retain the sample guarantee of behavior cloning?**](solutions/FRL-494/v1/) · Counterexample

No. With n demonstrations and n interactive rounds, drawing a fresh policy at each step can cost at least a quarter of the reward. Drawing once per episode from the same weights loses at most 1/(4n) on the same family.

[One-pager](solutions/FRL-494/v1/summary.md) · [Paper](solutions/FRL-494/v1/manuscript.md) · [Lean](solutions/FRL-494/v1/lean/Solution.lean) · [Prior work](solutions/FRL-494/v1/review/literature.md)

[**FRL-499 · Can we guarantee improvement after one hindsight-based greedy update?**](solutions/FRL-499/v1/) · Counterexample

No. In two rooms, the chance of being at the requested goal falls from 41/64 to 1/2 after one exact greedy update. The return drops for every positive Gaussian bandwidth.

[One-pager](solutions/FRL-499/v1/summary.md) · [Paper](solutions/FRL-499/v1/manuscript.md) · [Lean](solutions/FRL-499/v1/lean/Solution.lean) · [Prior work](solutions/FRL-499/v1/review/literature.md)

[**FRL-508 · When can a new world model break ties without reversing a ranking?**](solutions/FRL-508/v1/) · Characterization

Look for a model where every state is reachable, two policies tie and a third earns a different return. At positive discount the tie can break precisely when the policies differ and their one-step reward vectors are not the same constant vector. At zero discount no ranking changes.

[One-pager](solutions/FRL-508/v1/summary.md) · [Paper](solutions/FRL-508/v1/manuscript.md) · [Lean](solutions/FRL-508/v1/lean/Solution.lean) · [Prior work](solutions/FRL-508/v1/review/literature.md)

[**FRL-511 · Can robust policy comparison scale with feature dimension?**](solutions/FRL-511/v1/) · Upper and lower bounds

Yes. In a linear model, the learner can estimate both the center and radius of the policy comparison interval without a cost that grows with the number of states. One exploration dataset per expert environment can serve both endpoints.

[One-pager](solutions/FRL-511/v1/summary.md) · [Paper](solutions/FRL-511/v1/manuscript.md) · [Lean](solutions/FRL-511/v1/lean/Solution.lean) · [Prior work](solutions/FRL-511/v1/review/literature.md)

[**FRL-518 · How many comparisons are needed to rank items with several noisy judges?**](solutions/FRL-518/v1/) · Matching bounds

The cost at a fixed instance is governed, up to logarithms, by the best way to distinguish each pair of neighbors. Even a near tie can be cheap if the two items perform very differently against a third.

[One-pager](solutions/FRL-518/v1/summary.md) · [Paper](solutions/FRL-518/v1/manuscript.md) · [Lean](solutions/FRL-518/v1/lean/Solution.lean) · [Prior work](solutions/FRL-518/v1/review/literature.md)

[**FRL-520 · Can paid-feedback bandits learn logarithmically without a rare-context penalty?**](solutions/FRL-520/v1/) · Upper and lower bounds

Yes. With a fixed positive query price, one rule achieves logarithmic expected regret for fixed losses with a gap and a worst-case rate of T²ᐟ³ against an oblivious adversary. The constants stay uniform as the rarest context becomes less likely.

[One-pager](solutions/FRL-520/v1/summary.md) · [Paper](solutions/FRL-520/v1/manuscript.md) · [Lean](solutions/FRL-520/v1/lean/Solution.lean) · [Prior work](solutions/FRL-520/v1/review/literature.md)

[**FRL-523 · Which tied actions keep positive probability under softmax gradient flow?**](solutions/FRL-523/v1/) · Characterization

When at least one action pays less, only the reward maximizers with the highest initial logit survive. They split the limiting probability equally. Even a tiny lead can decide the outcome.

[One-pager](solutions/FRL-523/v1/summary.md) · [Paper](solutions/FRL-523/v1/manuscript.md) · [Lean](solutions/FRL-523/v1/lean/Solution.lean) · [Prior work](solutions/FRL-523/v1/review/literature.md)

[**FRL-524 · Can rewards be recovered from dynamic choices without exponential horizon cost?**](solutions/FRL-524/v1/) · Lower and upper bounds

No. Two rewards can differ by one even when exponentially many demonstrations look the same. The sharp exponential factor in the stated reward error bound is exp(H/2).

[One-pager](solutions/FRL-524/v1/summary.md) · [Paper](solutions/FRL-524/v1/manuscript.md) · [Lean](solutions/FRL-524/v1/lean/Solution.lean) · [Prior work](solutions/FRL-524/v1/review/literature.md)

[**FRL-566 · Can five feedback batches force a regret penalty with exponent 7/4?**](solutions/FRL-566/v1/) · Lower bound

Yes. Five imposed batches can force a penalty of order α^(7/4) relative to the sum of inverse gaps. Allowing more arms and batches gives a quadratic lower bound.

[One-pager](solutions/FRL-566/v1/summary.md) · [Paper](solutions/FRL-566/v1/manuscript.md) · [Lean](solutions/FRL-566/v1/lean/Solution.lean) · [Prior work](solutions/FRL-566/v1/review/literature.md)

[**FRL-567 · Can censored budget allocation attain logarithmic regret?**](solutions/FRL-567/v1/) · Matching bounds

Yes. With known power curves and positive reward means, expected regret grows at most logarithmically. A two-task family gives a matching worst-case rate even with full reward feedback.

[One-pager](solutions/FRL-567/v1/summary.md) · [Paper](solutions/FRL-567/v1/manuscript.md) · [Lean](solutions/FRL-567/v1/lean/Solution.lean) · [Prior work](solutions/FRL-567/v1/review/literature.md)

[**FRL-568 · Can a learner choose batches as efficiently with many arms as with two?**](solutions/FRL-568/v1/) · Upper bound

Yes. A learner that chooses when to see rewards can keep the same horizon factor as in the two-arm result. One constant works for any number of arms and every batch limit from 1 to T.

[One-pager](solutions/FRL-568/v1/summary.md) · [Paper](solutions/FRL-568/v1/manuscript.md) · [Lean](solutions/FRL-568/v1/lean/Solution.lean) · [Prior work](solutions/FRL-568/v1/review/literature.md)

[**FRL-571 · Does coverage of short histories make passive evaluation stable?**](solutions/FRL-571/v1/) · Counterexample

No. Two reward models can be exponentially hard to distinguish in a log even when the logger covers every triple. The target policy earns at least 1/12 more in one model than the other.

[One-pager](solutions/FRL-571/v1/summary.md) · [Paper](solutions/FRL-571/v1/manuscript.md) · [Lean](solutions/FRL-571/v1/lean/Solution.lean) · [Prior work](solutions/FRL-571/v1/review/literature.md)

[**FRL-572 · How much does an evaluator’s short-term memory cost the learner?**](solutions/FRL-572/v1/) · Matching bounds

When the memory window spans the horizon, regret grows as the cube root of T² log T for fixed gaps and arm count. The proof gives matching bounds for every window size.

[One-pager](solutions/FRL-572/v1/summary.md) · [Paper](solutions/FRL-572/v1/manuscript.md) · [Lean](solutions/FRL-572/v1/lean/Solution.lean) · [Prior work](solutions/FRL-572/v1/review/literature.md)

[**FRL-579 · Does one label per item always pick the better binary classifier more often?**](solutions/FRL-579/v1/) · Proof

Yes. One label per fresh item beats a fixed odd group size above one at every matched budget in the binary model. This extends the earlier GameSetMatch case. In the broader vote model, the guarantee holds through 80% disagreement and this cap is sharp.

[One-pager](solutions/FRL-579/v1/summary.md) · [Paper](solutions/FRL-579/v1/manuscript.md) · [Lean](solutions/FRL-579/v1/lean/Solution.lean) · [Prior work](solutions/FRL-579/v1/review/literature.md)

[**FRL-580 · How fast does averaged TD approach its limiting Gaussian law?**](solutions/FRL-580/v1/) · Sharp rate

The Gaussian approximation error is of order T⁻¹⁄⁴ at step exponent 3/4. A shift from successive updates and a change in the approximating Gaussian’s covariance determine the leading constant. Balancing the two contributions comes within 8.9% of the optimum over fixed positive coefficients when both effects are present.

[One-pager](solutions/FRL-580/v1/summary.md) · [Paper](solutions/FRL-580/v1/manuscript.md) · [Lean](solutions/FRL-580/v1/lean/Solution.lean) · [Prior work](solutions/FRL-580/v1/review/literature.md)

[**FRL-581 · Are complete return cycles enough for optimal variance estimation?**](solutions/FRL-581/v1/) · Matching bounds

Yes. Complete return cycles attain the best worst-case order of mean squared error. With n transitions and a bound h on the expected time to hit or return to the chosen state, that order is the smaller of h² and h³/n.

[One-pager](solutions/FRL-581/v1/summary.md) · [Paper](solutions/FRL-581/v1/manuscript.md) · [Lean](solutions/FRL-581/v1/lean/Solution.lean) · [Prior work](solutions/FRL-581/v1/review/literature.md)

[**FRL-590 · Can repeated votes reveal the better rater without any ground truth?**](solutions/FRL-590/v1/) · Matching bounds

Yes. Repeated binary reports allow sublinear expected ranking loss at every fixed positive Poisson intensity. When that intensity falls with the number of items, the minimax expected loss per item vanishes exactly when the intensity times the square root of the item count diverges.

[One-pager](solutions/FRL-590/v1/summary.md) · [Paper](solutions/FRL-590/v1/manuscript.md) · [Lean](solutions/FRL-590/v1/lean/Solution.lean) · [Prior work](solutions/FRL-590/v1/review/literature.md)

[**FRL-591 · Can weak coverage amplify corrupted comparisons by its inverse?**](solutions/FRL-591/v1/) · Matching bounds

Yes. A fraction α of altered labels can cause policy loss of order α divided by coverage ξ. With two features and diameter one, the limiting loss has slope two in α/ξ at zero and saturates at one half.

[One-pager](solutions/FRL-591/v1/summary.md) · [Paper](solutions/FRL-591/v1/manuscript.md) · [Lean](solutions/FRL-591/v1/lean/Solution.lean) · [Prior work](solutions/FRL-591/v1/review/literature.md)

**Model design** · OpenAI (Codex, GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

The research record for each submission gives the available model attribution.

[**FRL-220 · Can adaptive level sampling make the final policy nearly stationary?**](solutions/FRL-220/v1/) · Disproof

No. An explicit smooth rational one-dimensional witness q(x) = x^2 / (4(1+x^2)) escapes into (5/16, 1/2] with |Phi'(x_K)| > 1/5 for every choice of step sizes, batch sizes, and horizon.

[One-pager](solutions/FRL-220/v1/summary.md) · [Paper](solutions/FRL-220/v1/manuscript.md) · [Lean](solutions/FRL-220/v1/lean/Solution.lean) · [Prior work](solutions/FRL-220/v1/review/literature.md)

[**FRL-440 · Can naive Q-learning converge with long traces and persistent exploration?**](solutions/FRL-440/v1/) · Proof

Yes. Exact naive Q(lambda) control converges geometrically to Q* on every finite discounted MDP for all lambda in [0, 1] whenever the persistent off-policy L1 mismatch satisfies lambda gamma epsilon < 2(1 - gamma)^2 (1 - lambda gamma).

[One-pager](solutions/FRL-440/v1/summary.md) · [Paper](solutions/FRL-440/v1/manuscript.md) · [Lean](solutions/FRL-440/v1/lean/Solution.lean) · [Prior work](solutions/FRL-440/v1/review/literature.md)

[**FRL-443 · Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?**](solutions/FRL-443/v1/) · Disproof

No. A single universal 4-state, 2-action deterministic MDP with zero-mean period-2 evaluation errors refutes signed error cancellation for every finite evaluation depth m >= 2 (whereas m = 1 converges).

[One-pager](solutions/FRL-443/v1/summary.md) · [Paper](solutions/FRL-443/v1/manuscript.md) · [Lean](solutions/FRL-443/v1/lean/Solution.lean) · [Prior work](solutions/FRL-443/v1/review/literature.md)

[**FRL-450 · Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?**](solutions/FRL-450/v1/) · Proof

Yes. Exact finite-horizon Bayes-optimal three-arm Gaussian best-arm identification achieves exponential simple-regret decay liminf -(1/T) log R_mu(T) >= Delta_min^4 / (393216 Delta_max^2) > 0 at every pairwise-distinct mean vector, hence for Lebesgue-almost every mu in R^3.

[One-pager](solutions/FRL-450/v1/summary.md) · [Paper](solutions/FRL-450/v1/manuscript.md) · [Lean](solutions/FRL-450/v1/lean/Solution.lean) · [Prior work](solutions/FRL-450/v1/review/literature.md)

[**FRL-454 · Do TD-learned features converge to the leading transition subspace?**](solutions/FRL-454/v1/) · Disproof

No. On an explicit minimal 3-state, 2-dimensional rational upper-triangular transition matrix satisfying Assumption 1, a non-leading subspace attracts a positive-measure open set of initializations.

[One-pager](solutions/FRL-454/v1/summary.md) · [Paper](solutions/FRL-454/v1/manuscript.md) · [Lean](solutions/FRL-454/v1/lean/Solution.lean) · [Prior work](solutions/FRL-454/v1/review/literature.md)

[**FRL-455 · Can harmonic stochastic approximation match the iterated-logarithm rate?**](solutions/FRL-455/v1/) · Proof

Yes. Harmonic stochastic approximation for nonlinear nonsmooth kappa-contractions under an arbitrary norm and abstract measurable Markov noise achieves the almost-sure iterated-logarithm rate limsup n ||theta_n - theta_*||^2 / log log n <= C_* < infinity.

[One-pager](solutions/FRL-455/v1/summary.md) · [Paper](solutions/FRL-455/v1/manuscript.md) · [Lean](solutions/FRL-455/v1/lean/Solution.lean) · [Prior work](solutions/FRL-455/v1/review/literature.md)

[**FRL-456 · Can unrestricted Bellman queries beat the inverse-linear error rate?**](solutions/FRL-456/v1/) · Disproof

No. For every deterministic adaptive k-query Bellman-oracle algorithm without span restrictions, an online resisting oracle forces worst-case residual k E_k >= (1/2)(1 - 1/(k+1))^(k+1) >= 1/8 and liminf k E_k >= 1/(2e) > 0.

[One-pager](solutions/FRL-456/v1/summary.md) · [Paper](solutions/FRL-456/v1/manuscript.md) · [Lean](solutions/FRL-456/v1/lean/Solution.lean) · [Prior work](solutions/FRL-456/v1/review/literature.md)

[**FRL-468 · Can KL-UCB-Switch violate the usual finite-time UCB regret bound?**](solutions/FRL-468/v1/) · Proof

Yes. On a two-mean family with T = K^3 and n_0 = K^2, KL-UCB-Switch traps the optimal arm with probability above 1/8 when MOSS collapses, forcing a regret ratio of order K / log K -> infinity.

[One-pager](solutions/FRL-468/v1/summary.md) · [Paper](solutions/FRL-468/v1/manuscript.md) · [Lean](solutions/FRL-468/v1/lean/Solution.lean) · [Prior work](solutions/FRL-468/v1/review/literature.md)

[**FRL-478 · Can randomization halve worst-case expert mistakes to within a square-root error?**](solutions/FRL-478/v1/) · Disproof

No. An Advice-Alternation Learner gives M_D(n, k) <= 2k + 2^(n-1) - 1 while a finite-uniform involution lower bound gives M(n, k) >= k + Omega(sqrt(k ln n)), refuting M(n, k) <= (1/2) M_D(n, k) + C sqrt(M_D(n, k)) for every finite constant C.

[One-pager](solutions/FRL-478/v1/summary.md) · [Paper](solutions/FRL-478/v1/manuscript.md) · [Lean](solutions/FRL-478/v1/lean/Solution.lean) · [Prior work](solutions/FRL-478/v1/review/literature.md)

[**FRL-480 · Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?**](solutions/FRL-480/v1/) · Proof

Yes. Constant-step unprojected linear TD with a FIFO replay buffer achieves the sharper B^(-1/2) + L^(-1/2) RMS error rate, which implies the conjectured B^(-1/4) + L^(-1/4) bound.

[One-pager](solutions/FRL-480/v1/summary.md) · [Paper](solutions/FRL-480/v1/manuscript.md) · [Lean](solutions/FRL-480/v1/lean/Solution.lean) · [Prior work](solutions/FRL-480/v1/review/literature.md)

[**FRL-501 · Can repeated task cycles achieve the optimal forgetting rate?**](solutions/FRL-501/v1/) · Disproof

No. A Bloch-sphere holonomy construction on C^(2M) with a spatial cliff forces cyclic forgetting of order (T/m) ln T, refuting any universal C T / m bound.

[One-pager](solutions/FRL-501/v1/summary.md) · [Paper](solutions/FRL-501/v1/manuscript.md) · [Lean](solutions/FRL-501/v1/lean/Solution.lean) · [Prior work](solutions/FRL-501/v1/review/literature.md)

[**FRL-559 · Can a bandit ration feedback slots without knowing the horizon or delays?**](solutions/FRL-559/v1/) · Disproof

No. Multi-scale silent-execution slot clogging forces linear regret at least (1 - C/M)(1 - 1/K) T for every K >= 2 and capacity C >= 1, refuting sublinear horizon- and delay-oblivious rationing.

[One-pager](solutions/FRL-559/v1/summary.md) · [Paper](solutions/FRL-559/v1/manuscript.md) · [Lean](solutions/FRL-559/v1/lean/Solution.lean) · [Prior work](solutions/FRL-559/v1/review/literature.md)

[**FRL-582 · Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?**](solutions/FRL-582/v1/) · Disproof

No (assuming P != NP). An explicit deterministic polynomial-time Karp reduction from Exact Cover by 3-Sets establishes strong NP-hardness with an inverse-quadratic promise gap 1/(6 m^2) over all real contracts.

[One-pager](solutions/FRL-582/v1/summary.md) · [Paper](solutions/FRL-582/v1/manuscript.md) · [Lean](solutions/FRL-582/v1/lean/Solution.lean) · [Prior work](solutions/FRL-582/v1/review/literature.md)

[**FRL-437 · How quickly does cross-entropy TD approach zero successor probabilities?**](solutions/FRL-437/v1/) · Sharp rate

Cross-entropy TD successor learning exhibits four sharp rate regimes: 0, Theta(k^(-b)), Theta(k^(-2(1-b))), and Theta(k^(-min(b, 2(1-b)))) with crossover at b = 2/3, and zero successor entries always decay at Theta(k^(-2(1-b))).

[One-pager](solutions/FRL-437/v1/summary.md) · [Paper](solutions/FRL-437/v1/manuscript.md) · [Lean](solutions/FRL-437/v1/lean/Solution.lean) · [Prior work](solutions/FRL-437/v1/review/literature.md)

[**FRL-442 · Can sampled Retrace converge without commuting transition operators?**](solutions/FRL-442/v1/) · Disproof

No. On an explicit 2-state, 2-action episodic MDP with non-commuting transitions and predictable per-pair Robbins-Monro gains, sampled Retrace is trapped near a spurious Filippov sliding equilibrium at distance > 31 from Q* with probability >= 1 - epsilon.

[One-pager](solutions/FRL-442/v1/summary.md) · [Paper](solutions/FRL-442/v1/manuscript.md) · [Lean](solutions/FRL-442/v1/lean/Solution.lean) · [Prior work](solutions/FRL-442/v1/review/literature.md)

[**FRL-495 · What is the optimal number of single-state expert labels for imitation?**](solutions/FRL-495/v1/) · Matching bounds

The sharp minimax sample complexity of single-state expert imitation satisfies (1/427) Psi <= R(N, H, B, mu) <= 4 Psi with Psi = min(H, HB/N, mu H ln B / (N ln(mu + 1))) and zero polylogarithmic gap.

[One-pager](solutions/FRL-495/v1/summary.md) · [Paper](solutions/FRL-495/v1/manuscript.md) · [Lean](solutions/FRL-495/v1/lean/Solution.lean) · [Prior work](solutions/FRL-495/v1/review/literature.md)

[**FRL-500 · When does offline forward-KL learning leave the fast-rate regime?**](solutions/FRL-500/v1/) · Matching bounds

Offline forward-KL learning achieves the sharp three-regime minimax rate M = min(1, sqrt(CSA/n), eta SAC^2/n) up to logarithmic factors, leaving the fast-rate regime at the exact crossover n ~ eta^2 C^3 SA.

[One-pager](solutions/FRL-500/v1/summary.md) · [Paper](solutions/FRL-500/v1/manuscript.md) · [Lean](solutions/FRL-500/v1/lean/Solution.lean) · [Prior work](solutions/FRL-500/v1/review/literature.md)

[**FRL-506 · Can we decide the exact worst-case value across hidden environments?**](solutions/FRL-506/v1/) · Disproof

No. Deciding the exact universal worst-case threshold V_uni >= lambda across finite rational multiple-environment MDPs is undecidable (Pi_1^0-complete) already at |E| = 16 environments and |A| = 2 actions for both reachability and parity objectives.

[One-pager](solutions/FRL-506/v1/summary.md) · [Paper](solutions/FRL-506/v1/manuscript.md) · [Lean](solutions/FRL-506/v1/lean/Solution.lean) · [Prior work](solutions/FRL-506/v1/review/literature.md)

[**FRL-525 · Can exact truthfulness coexist with low regret under noisy rewards?**](solutions/FRL-525/v1/) · Disproof

No. At K = 2 under pure Gaussian noise, every truthful Nash-equilibrium mechanism (behavioral or arbitrarily correlated randomized) incurs linear regret at least Delta(1 - Delta) / (2(3 + Delta)) T (and sharp supremum Delta(1 - Delta) / (2(1 + Delta)) T).

[One-pager](solutions/FRL-525/v1/summary.md) · [Paper](solutions/FRL-525/v1/manuscript.md) · [Lean](solutions/FRL-525/v1/lean/Solution.lean) · [Prior work](solutions/FRL-525/v1/review/literature.md)

[**FRL-555 · Can one dataset serve all reward weights at quadratic horizon cost?**](solutions/FRL-555/v1/) · Proof

Yes. A single deterministic preference-free exploration-and-planning algorithm (PF-UCB-B) serves all convex reward weights simultaneously using O_tilde((min(d, S) H^2 S A / epsilon^2) + (H^2 S^2 A / epsilon)) episodes with quadratic horizon dependence.

[One-pager](solutions/FRL-555/v1/summary.md) · [Paper](solutions/FRL-555/v1/manuscript.md) · [Lean](solutions/FRL-555/v1/lean/Solution.lean) · [Prior work](solutions/FRL-555/v1/review/literature.md)

[**FRL-560 · What is the sharp confidence cost of estimating scores with several noisy judges?**](solutions/FRL-560/v1/) · Matching bounds

The sharp minimax l_p confidence cost satisfies (1/1500) Psi_{p,delta} <= Q_{p,delta} <= 5600 Psi_{p,delta} uniformly over all K, J >= 1, p in [1, infinity], and delta in (0, 1/4] in the explicit large-budget regime.

[One-pager](solutions/FRL-560/v1/summary.md) · [Paper](solutions/FRL-560/v1/manuscript.md) · [Lean](solutions/FRL-560/v1/lean/Solution.lean) · [Prior work](solutions/FRL-560/v1/review/literature.md)

[**FRL-564 · What is the sharp cost ratio for finding one verified answer?**](solutions/FRL-564/v1/) · Sharp constant

The sharp universal cost ratio for finding one verified answer is exactly C* = 2, with exact price-dependent ratio C*(g, v) = 1 + v / (g + v) for every g, v > 0.

[One-pager](solutions/FRL-564/v1/summary.md) · [Paper](solutions/FRL-564/v1/manuscript.md) · [Lean](solutions/FRL-564/v1/lean/Solution.lean) · [Prior work](solutions/FRL-564/v1/review/literature.md)

[**FRL-578 · What is the regret exponent of policy gradient with two draws per update?**](solutions/FRL-578/v1/) · Sharp rate

Both two-draw leave-one-out REINFORCE and two-draw group-mean centering obey the exact regret power law E[R_T] = Theta(T^(1 - Lambda / (K eta))) on every K-armed bandit (K >= 3) with strictly decreasing means and finite starvation constant Lambda.

[One-pager](solutions/FRL-578/v1/summary.md) · [Paper](solutions/FRL-578/v1/manuscript.md) · [Lean](solutions/FRL-578/v1/lean/Solution.lean) · [Prior work](solutions/FRL-578/v1/review/literature.md)

[**FRL-585 · Is RAW-UCB nearly minimax when related tasks share a depletion clock?**](solutions/FRL-585/v1/) · Proof

Yes. RAW-UCB is nearly minimax across all shared-depletion-clock partitions with universal constants C = 1350 and logarithmic exponent b = 2/3 (and b = 1), matching the optimal rate uniformly.

[One-pager](solutions/FRL-585/v1/summary.md) · [Paper](solutions/FRL-585/v1/manuscript.md) · [Lean](solutions/FRL-585/v1/lean/Solution.lean) · [Prior work](solutions/FRL-585/v1/review/literature.md)

[**FRL-592 · Can adaptive preference queries make the confidence cost depend on shortlist size?**](solutions/FRL-592/v1/) · Proof

Yes. A single sequential randomized preference-comparison algorithm achieves expected sample complexity O(sum_i g_i^(-2) [log(k/delta) + log log(e^e / g_i)]) with confidence cost depending on shortlist size k rather than total pool size n.

[One-pager](solutions/FRL-592/v1/summary.md) · [Paper](solutions/FRL-592/v1/manuscript.md) · [Lean](solutions/FRL-592/v1/lean/Solution.lean) · [Prior work](solutions/FRL-592/v1/review/literature.md)

[**FRL-594 · Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?**](solutions/FRL-594/v1/) · Proof

Yes. A single deterministic, path-only controller driving exact full-score Euclidean softmax REINFORCE with an exploration bonus from episode totals learns an epsilon-optimal policy with probability at least 5/6 in polynomially many episodes on every finite tabular MDP.

[One-pager](solutions/FRL-594/v1/summary.md) · [Paper](solutions/FRL-594/v1/manuscript.md) · [Lean](solutions/FRL-594/v1/lean/Solution.lean) · [Prior work](solutions/FRL-594/v1/review/literature.md)

[**FRL-140 · Can a learner predict a long computation from polylogarithmically many state labels?**](solutions/FRL-140/v1/) · Proof

Yes. Proper non-adaptive end-to-end ERM using only terminal-state queries achieves n_s = n_q <= O((1/epsilon) (d log(d T |S| / epsilon) + log(1/delta))), uniformly bounded by one degree-3 polynomial in d, log(2|S|), 1/epsilon, log(1/delta), and log(2T).

[One-pager](solutions/FRL-140/v1/summary.md) · [Paper](solutions/FRL-140/v1/manuscript.md) · [Lean](solutions/FRL-140/v1/lean/Solution.lean) · [Prior work](solutions/FRL-140/v1/review/literature.md)

[**FRL-145 · Does good coverage make clipped fine-tuning efficient?**](solutions/FRL-145/v1/) · Proof

Yes. Staged Proximal-Mirror Subspace-Tracking Clipped Ascent (SPMSCA) obeys the raw-reward clipped update rule with adaptive scalar steps and returns an epsilon-optimal policy with probability >= 1 - delta in poly(C_0, d, B_phi, B_*, 1/epsilon, log(1/delta)) samples and steps.

[One-pager](solutions/FRL-145/v1/summary.md) · [Paper](solutions/FRL-145/v1/manuscript.md) · [Lean](solutions/FRL-145/v1/lean/Solution.lean) · [Prior work](solutions/FRL-145/v1/review/literature.md)

[**FRL-177 · Which finite return statistics have exact Bellman recursions?**](solutions/FRL-177/v1/) · Sharp characterization

Unrestricted Bellman closure is equivalent to a semigroup quotient with unique affine-compatible representation; under weak or Wasserstein-p continuity every finite Bellman-closed statistic is a continuous function of finite exponential-polynomial moments, yielding a five-family scalar dichotomy.

[One-pager](solutions/FRL-177/v1/summary.md) · [Paper](solutions/FRL-177/v1/manuscript.md) · [Lean](solutions/FRL-177/v1/lean/Solution.lean) · [Prior work](solutions/FRL-177/v1/review/literature.md)

[**FRL-344 · Can independent symmetric noise reproduce two-arm Tsallis exploration?**](solutions/FRL-344/v1/) · Proof

Yes. There exists a unique symmetric Borel probability distribution D on R whose independent perturbations reproduce two-arm half-Tsallis FTRL exactly; D is infinitely divisible with a smooth even positive density and finite first moment.

[One-pager](solutions/FRL-344/v1/summary.md) · [Paper](solutions/FRL-344/v1/manuscript.md) · [Lean](solutions/FRL-344/v1/lean/Solution.lean) · [Prior work](solutions/FRL-344/v1/review/literature.md)

[**FRL-387 · Can goal-reaching regret depend only on the optimal policy's return scale?**](solutions/FRL-387/v1/) · Sharp characterization

No burn-in-free all-K bound holds (single-episode regret is Omega(R_* (S + A)) for signed rewards), whereas SM-OVO achieves minimax leading-term regret 130 R_* sqrt(S A K) Lambda_max + 102000 R_* S^2 A Lambda_max^2 depending on non-optimal horizon T_max only logarithmically.

[One-pager](solutions/FRL-387/v1/summary.md) · [Paper](solutions/FRL-387/v1/manuscript.md) · [Lean](solutions/FRL-387/v1/lean/Solution.lean) · [Prior work](solutions/FRL-387/v1/review/literature.md)

[**FRL-139 · What does a learner lose when it sees only the exact episode total?**](solutions/FRL-139/v1/) · Sharp characterization

No. Exact episode-total feedback cannot match the step-labeled O_tilde(H sqrt(C log(|M|/delta) / n)) rate uniformly: the exact minimax rate is Theta_tilde(min(H, H sqrt(C log(|M|/delta)/n) + H^(3/2) C log(|M|/delta)/n)) with sharp uniform exponent alpha* = 5/4.

[One-pager](solutions/FRL-139/v1/summary.md) · [Paper](solutions/FRL-139/v1/manuscript.md) · [Lean](solutions/FRL-139/v1/lean/Solution.lean) · [Prior work](solutions/FRL-139/v1/review/literature.md)

[**FRL-160 · Can exploration before seeing any rewards avoid a burn-in cost?**](solutions/FRL-160/v1/) · Proof

Yes. Unified Monotone Bernstein Q-Learning with dyadic bucketing and two-fold subsampling VI-LCB achieves reward-agnostic exploration in at most 1.5e12 (S A H^3 / epsilon^2) ln^2(eH) ln^2(SAHM / (epsilon delta)) total episodes with zero burn-in cost.

[One-pager](solutions/FRL-160/v1/summary.md) · [Paper](solutions/FRL-160/v1/manuscript.md) · [Lean](solutions/FRL-160/v1/lean/Solution.lean) · [Prior work](solutions/FRL-160/v1/review/literature.md)

[**FRL-330 · How does minimax regret depend on the number of structured arms?**](solutions/FRL-330/v1/) · Proof

Yes. For every d >= 2 and d <= K <= 2^d, there exists a fixed full-rank K-arm set X in R^d such that liminf_{T -> infinity} R(d, K, T) / sqrt(T) >= (1/400) sqrt(d max(1, log(K/d))), matching Ito's upper bound.

[One-pager](solutions/FRL-330/v1/summary.md) · [Paper](solutions/FRL-330/v1/manuscript.md) · [Lean](solutions/FRL-330/v1/lean/Solution.lean) · [Prior work](solutions/FRL-330/v1/review/literature.md)

[**FRL-588 · Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?**](solutions/FRL-588/v1/) · Proof

Yes. Damped time-homogeneous maximum-coverage exploration paired with dual-bound empirical-Bernstein VI achieves epsilon-optimal planning for a post-revealed reward with known gap rho in at most ceil(10^6 (H^2 S A / (rho epsilon)) log^3(e S A H / (rho epsilon delta))) episodes.

[One-pager](solutions/FRL-588/v1/summary.md) · [Paper](solutions/FRL-588/v1/manuscript.md) · [Lean](solutions/FRL-588/v1/lean/Solution.lean) · [Prior work](solutions/FRL-588/v1/review/literature.md)

[**FRL-593 · Can the log K screening factor be removed against an adaptive opponent?**](solutions/FRL-593/v1/) · Disproof

No. A reverse-KL deterioration-floor obstruction forces Delta / lambda >= (45/16) B ln(K/epsilon) - 3 B ln 2 - 4 for every valid adaptive rule and every partition (even singleton groups K_max = 1), so the log K screening factor cannot be removed.

[One-pager](solutions/FRL-593/v1/summary.md) · [Paper](solutions/FRL-593/v1/manuscript.md) · [Lean](solutions/FRL-593/v1/lean/Solution.lean) · [Prior work](solutions/FRL-593/v1/review/literature.md)

[**FRL-562 · Can we compute the farthest compatible reward score efficiently?**](solutions/FRL-562/v1/) · Disproof

No (assuming P != NP). Computing the farthest compatible reward score is strongly NP-complete and admits no FPTAS, via a direct polynomial-time reduction from 3SAT producing an explicit rational constant-gap MDP family.

[One-pager](solutions/FRL-562/v1/summary.md) · [Paper](solutions/FRL-562/v1/manuscript.md) · [Lean](solutions/FRL-562/v1/lean/Solution.lean) · [Prior work](solutions/FRL-562/v1/review/literature.md)

[**FRL-569 · Can we find the nearest change to a Pareto set efficiently?**](solutions/FRL-569/v1/) · Sharp characterization

No polynomial-time algorithm in (K, d) exists under W[1] != FPT or ETH_R (and unconditionally P_R^0 != DNP_R^0), while for fixed d a tie-proof exact O_d(K^(d+1)) algorithm computes the minimum perturbation to the Pareto set.

[One-pager](solutions/FRL-569/v1/summary.md) · [Paper](solutions/FRL-569/v1/manuscript.md) · [Lean](solutions/FRL-569/v1/lean/Solution.lean) · [Prior work](solutions/FRL-569/v1/review/literature.md)

[**FRL-583 · Can a peer audit and its scoring rule be optimized together?**](solutions/FRL-583/v1/) · Disproof

No (assuming P != NP). Joint optimization of a peer audit and its scoring rule is NP-hard with an inverse-polynomial gap Delta > 1/(9600 n^3), via an explicit exchangeable latent-mixture reduction from CLIQUE.

[One-pager](solutions/FRL-583/v1/summary.md) · [Paper](solutions/FRL-583/v1/manuscript.md) · [Lean](solutions/FRL-583/v1/lean/Solution.lean) · [Prior work](solutions/FRL-583/v1/review/literature.md)

[**FRL-586 · Can peer scores make learning raters settle on a common relabeling of three signals?**](solutions/FRL-586/v1/) · Proof

Yes. An explicit bounded peer-prediction mechanism with k = 5 alternating super-exponential epochs drives Hedge raters on three signals to settle almost surely on a common relabeling.

[One-pager](solutions/FRL-586/v1/summary.md) · [Paper](solutions/FRL-586/v1/manuscript.md) · [Lean](solutions/FRL-586/v1/lean/Solution.lean) · [Prior work](solutions/FRL-586/v1/review/literature.md)

[**FRL-132 · Does convergence of game values let players earn their payoff steadily?**](solutions/FRL-132/v1/) · Proof

Yes. Whenever finite-stage game values converge uniformly to v on S, players can choose epsilon-optimal strategies whose expected cumulative payoff tracks t v(s) uniformly within (33/32) epsilon < 3 epsilon across all t in [0, 1].

[One-pager](solutions/FRL-132/v1/summary.md) · [Paper](solutions/FRL-132/v1/manuscript.md) · [Lean](solutions/FRL-132/v1/lean/Solution.lean) · [Prior work](solutions/FRL-132/v1/review/literature.md)

[**FRL-493 · Can intelligent data ordering accelerate SGD without a dimension penalty?**](solutions/FRL-493/v1/) · Disproof

No. An explicit C-infinity mu-strongly convex L-smooth simplex-coupled family forces final suboptimality at least c_abs min(d - 3, n) L nu^2 / (mu^2 n^2 K^2) for every constant step size and every ordering sequence, ruling out dimension-free acceleration.

[One-pager](solutions/FRL-493/v1/summary.md) · [Paper](solutions/FRL-493/v1/manuscript.md) · [Lean](solutions/FRL-493/v1/lean/Solution.lean) · [Prior work](solutions/FRL-493/v1/review/literature.md)

[**FRL-575 · How much profit is lost while learning to pay for accurate information?**](solutions/FRL-575/v1/) · Sharp characterization

The sharp minimax cumulative regret order in T is Theta_tilde(sqrt(T)), proving that the T^(2/3) upper rate is not tight: DOUBLING-GAUGE-UCB achieves O(sqrt(T log(2T))) uniformly while every adaptive policy incurs at least (1/60) sqrt(T).

[One-pager](solutions/FRL-575/v1/summary.md) · [Paper](solutions/FRL-575/v1/manuscript.md) · [Lean](solutions/FRL-575/v1/lean/Solution.lean) · [Prior work](solutions/FRL-575/v1/review/literature.md)

[**FRL-120 · Which rewards rank every feasible trajectory the same way?**](solutions/FRL-120/v1/) · Sharp characterization

Two rewards rank every feasible discounted trajectory identically iff their GDIFS return compacts admit a Bellman-conjugate strictly increasing homeomorphism; interval SCCs force affine-plus-potential rigidity (with sharp thresholds gamma >= 1/3 for single-state or successor-independent complete graphs and gamma >= 1/2 in full R), while for every gamma in (0, 1) the equivalence and rigid locus are non-semialgebraic via the Target Discounted-Sum problem.

[One-pager](solutions/FRL-120/v1/summary.md) · [Paper](solutions/FRL-120/v1/manuscript.md) · [Lean](solutions/FRL-120/v1/lean/Solution.lean) · [Prior work](solutions/FRL-120/v1/review/literature.md)

[**FRL-527 · Do forward–backward representations converge under exact refitting?**](solutions/FRL-527/v1/) · Disproof

No. On a 3-state cyclic MDP with rank r = 2 (and a 4-state, 2-action spanning-task extension), exact forward-backward refitting has no fixed points at all for any gamma in (0, 1) and follows an exact singleton period-6 limit cycle whose product G_k has period 3.

[One-pager](solutions/FRL-527/v1/summary.md) · [Paper](solutions/FRL-527/v1/manuscript.md) · [Lean](solutions/FRL-527/v1/lean/Solution.lean) · [Prior work](solutions/FRL-527/v1/review/literature.md)

[**FRL-565 · Can regret track slow loss changes with only episode totals?**](solutions/FRL-565/v1/) · Proof

Yes. Algorithm KO-OMD achieves the target dynamic-regret guarantee with explicit constant 320000 (ln T)^3 using only trajectory and exact episode-total feedback, without knowing V_1, Q, or the transition kernel.

[One-pager](solutions/FRL-565/v1/summary.md) · [Paper](solutions/FRL-565/v1/manuscript.md) · [Lean](solutions/FRL-565/v1/lean/Solution.lean) · [Prior work](solutions/FRL-565/v1/review/literature.md)

[**FRL-574 · Can efficient planning match the regret of rarely switched deterministic policies?**](solutions/FRL-574/v1/) · Proof

Yes. Algorithm B-LAE-GOpt deploys one deterministic Markov policy per pre-scheduled block with at most 66 H S A (1 + ln ln(K H)) switches, achieves high-probability regret O_tilde(sqrt(H^5 S^2 A K) + S^3 A^2 H^5 K^(1/4)), and runs in polynomial unit-cost arithmetic time.

[One-pager](solutions/FRL-574/v1/summary.md) · [Paper](solutions/FRL-574/v1/manuscript.md) · [Lean](solutions/FRL-574/v1/lean/Solution.lean) · [Prior work](solutions/FRL-574/v1/review/literature.md)

[**FRL-123 · Does first-visit Monte Carlo control converge at high discounts?**](solutions/FRL-123/v1/) · Disproof

No. On an explicit 3-state finite MDP with 21 actions at s, uniformly bounded transition-dependent rewards, gamma = 99/100 >= 1/2, fixed full-support reset law mu_0, and exploration exponent theta = 3/5, Delattre-Fournier Algorithm 2 initialized at Q_0 = 0 fails to converge to V* with positive probability (sustaining a persistent suboptimality gap >= 9005/199).

[One-pager](solutions/FRL-123/v1/summary.md) · [Paper](solutions/FRL-123/v1/manuscript.md) · [Lean](solutions/FRL-123/v1/lean/Solution.lean) · [Prior work](solutions/FRL-123/v1/review/literature.md)

[**FRL-399 · Is inverse-linear greedy-policy loss unavoidable in average-reward planning?**](solutions/FRL-399/v1/) · Proof

Yes. For every k >= 0, there exists an explicit communicating and even strictly ergodic (k+2)-state, 2-action average-reward MDP with rewards in [0, 1] and bias span D in (0, 1] on which every span-constrained iterate sequence (V^0, ..., V^k) and every greedy policy pi_k suffers policy loss Omega(1/(k+1)), with worst-case supremum at least 2/(k+1) for k >= 1 and 1 for k = 0.

[One-pager](solutions/FRL-399/v1/summary.md) · [Paper](solutions/FRL-399/v1/manuscript.md) · [Lean](solutions/FRL-399/v1/lean/Solution.lean) · [Prior work](solutions/FRL-399/v1/review/literature.md)

[**FRL-080 · When does a fixed learning rate leave a square-root bias?**](solutions/FRL-080/v1/) · Sharp characterization

Square-root bias requires three strictly separated structural conditions (nonlinearity of H on the noise-reachable H-invariant subspace V_inv, a nontrivial quotient-equivariant mean cone M_adm, and failure of exact Gaussian-circulation cancellation); for one-sided dominated operators (including asynchronous tabular Q-learning with possibly singular noise) nonlinearity on V_inv is both necessary and sufficient, whereas in every dimension d >= 2 no purely local or symmetry-based criterion is both necessary and sufficient for general non-convex H.

[One-pager](solutions/FRL-080/v1/summary.md) · [Paper](solutions/FRL-080/v1/manuscript.md) · [Lean](solutions/FRL-080/v1/lean/Solution.lean) · [Prior work](solutions/FRL-080/v1/review/literature.md)

[**FRL-335 · Does the finite-horizon Gittins rule attain the exact logarithmic regret?**](solutions/FRL-335/v1/) · Proof

Yes. For every fixed number of arms d >= 2, real mean vector mu, and independent proper Gaussian priors N(mu_{i,0}, v_{i,0}) with v_{i,0} > 0, the exact undiscounted finite-horizon Gittins index strategy attains the exact Lai-Robbins logarithmic regret lim_{n -> infinity} R_mu(n) / log n = sum_{i : Delta_i > 0} 2 / Delta_i.

[One-pager](solutions/FRL-335/v1/summary.md) · [Paper](solutions/FRL-335/v1/manuscript.md) · [Lean](solutions/FRL-335/v1/lean/Solution.lean) · [Prior work](solutions/FRL-335/v1/review/literature.md)

[**FRL-410 · How many mistakes are unavoidable with fallible experts and correctness-only feedback?**](solutions/FRL-410/v1/) · Matching bounds

The tight joint asymptotic mistake bound with fallible experts and correctness-only feedback is M(n, k, r) = Theta(k log_k n + r) across all integers n >= k >= 2 and r >= 0, with explicit bounds (1/8) k log_k n + (1/2) r <= M(n, k, r) <= 19 k log_k n + 32 r and a budget-agnostic stage-doubling learner achieving the same optimal order.

[One-pager](solutions/FRL-410/v1/summary.md) · [Paper](solutions/FRL-410/v1/manuscript.md) · [Lean](solutions/FRL-410/v1/lean/Solution.lean) · [Prior work](solutions/FRL-410/v1/review/literature.md)

[**FRL-428 · Can a Gaussian bandit rank arms independently and attain all three regret guarantees?**](solutions/FRL-428/v1/) · Proof

Yes. An explicit deterministic measurable hybrid clock-and-count true-index policy for Gaussian bandits simultaneously attains minimax regret <= 3120 sqrt(K T), sub-UCB instance-dependent regret <= 1.1e9 sum_{Delta_i > 0} (Delta_i + log(T) / Delta_i), and exact Lai-Robbins asymptotic optimality lim_{T -> infinity} R_T(mu) / log T = sum_{Delta_i > 0} 2 / Delta_i.

[One-pager](solutions/FRL-428/v1/summary.md) · [Paper](solutions/FRL-428/v1/manuscript.md) · [Lean](solutions/FRL-428/v1/lean/Solution.lean) · [Prior work](solutions/FRL-428/v1/review/literature.md)

[**FRL-429 · Can adversarially robust bandits attain the exact stochastic small-gap regret constant?**](solutions/FRL-429/v1/) · Proof

Yes. For every K >= 2, an explicit anytime Best-of-Both-Worlds policy (Hybrid Ada-Tsallis + Monotone Epoch-Adaptive Log-Barrier FTRL) achieves adversarial regret <= 50 sqrt(K T) against all adaptive adversaries, O_{K,Delta}(log T) stochastic regret on every [0, 1]^K law, and exact small-gap Bernoulli leading constant <= 1/2.

[One-pager](solutions/FRL-429/v1/summary.md) · [Paper](solutions/FRL-429/v1/manuscript.md) · [Lean](solutions/FRL-429/v1/lean/Solution.lean) · [Prior work](solutions/FRL-429/v1/review/literature.md)

[**FRL-430 · Can a bandit attain the exact logarithmic regret with only a kurtosis bound?**](solutions/FRL-430/v1/) · Proof

Yes. For every known kurtosis bound kappa_0 > 1 and K >= 2 arms, the explicit Borel-measurable anytime policy Kurtosis-KL_inf-UCB is consistent on H_{kappa_0}^K and attains the exact Burnetas-Katehakis logarithmic regret limsup_{n -> infinity} R_n / log n <= sum_{i : Delta_i > 0} Delta_i / D_{kappa_0}(nu_i, mu*).

[One-pager](solutions/FRL-430/v1/summary.md) · [Paper](solutions/FRL-430/v1/manuscript.md) · [Lean](solutions/FRL-430/v1/lean/Solution.lean) · [Prior work](solutions/FRL-430/v1/review/literature.md)

[**FRL-771 · What decoder-free latent world-model loss and learned-model regularity condition achieve polynomial sample complexity under state-action coverage in stochastic MDPs?**](solutions/FRL-771/v1/) · Construction

Two minimax-debiased one-step latent objectives (MLE-DF and DVL-Bellman) break both self-predictive collapse and open-loop compounding simultaneously to achieve polynomial offline sample complexity under state-action coverage C_sa(pi) with zero observation decoder, paired with verifiable model-side coverage C_M(pi) and Lipschitz value smoothness L_M (while a sharp counterexample refutes rescuing open-loop reward prediction via C_M and 1-Lipschitz V_M alone).

[One-pager](solutions/FRL-771/v1/summary.md) · [Paper](solutions/FRL-771/v1/manuscript.md) · [Lean](solutions/FRL-771/v1/lean/Solution.lean) · [Prior work](solutions/FRL-771/v1/review/literature.md)

[**FRL-812 · What are the necessary and sufficient task-subspace geometric conditions for sample replay to reduce rather than increase forgetting in continual linear regression?**](solutions/FRL-812/v1/) · Sharp characterization

At T = 2 under isotropic task weights, sample replay of any rank is benign if and only if rank-1 replay is benign, equivalently k <= 1 or active principal-angle spread theta_max - theta_min <= pi/4, with globally optimal top-m spectral coreset maximizing lambda_i(1 - lambda_i); for T >= 3, universal rank-1 reduction holds, no pairwise principal-angle threshold prevents harmful replay whenever d >= T + 1 (sharp), and a causal online spectral coreset guarantees Loewner dominance Sigma_tilde_t <= Sigma_t at every step.

[One-pager](solutions/FRL-812/v1/summary.md) · [Paper](solutions/FRL-812/v1/manuscript.md) · [Lean](solutions/FRL-812/v1/lean/Solution.lean) · [Prior work](solutions/FRL-812/v1/review/literature.md)

[**FRL-813 · Does weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) force memory growth with the task count T under a finite-precision bit model?**](solutions/FRL-813/v1/) · Sharp characterization

Yes. Whenever RL/epsilon >= 3/2 in any dimension d >= 2, weakly optimal continual learning of linear regression slabs on a b-bit fixed-point grid forces linear-in-T memory growth Omega_d(T b) up to T <= c_d 2^((d-1)/(d+1) b) and saturates at the exact exponential lattice-polytope ceiling Theta_d(2^(d(d-1)/(d+1) b)), strictly refuting O(poly(d, b))-bit summaries (with an explicit integer paraboloid lower bound at least c_d 2^((d-1)/2 b) bits, a sharp 0-bit boundary at RL/epsilon <= 1, and finite-state impossibility on continuous [-R, R]^d even at T = 1).

[One-pager](solutions/FRL-813/v1/summary.md) · [Paper](solutions/FRL-813/v1/manuscript.md) · [Lean](solutions/FRL-813/v1/lean/Solution.lean) · [Prior work](solutions/FRL-813/v1/review/literature.md)

[**FRL-821 · Are Xiao's strong gradient-mapping domination and the proximal Polyak–Łojasiewicz condition mutually equivalent, and what quantitative gradient dominance holds in finite-horizon MDPs?**](solutions/FRL-821/v1/) · Proof

Yes. For every L-smooth f and proper closed convex Psi on any real inner product space, proximal-PL, Xiao's strong gradient-mapping domination, and global KL_{1/2} are globally equivalent with exact unimprovable constants mu_GM = mu_PL / 4 and mu_PL = L mu_GM / (L + 3 mu_GM) and a sharp exponent trichotomy over theta in (0, 1]; in finite-horizon MDPs for all gamma in (0, 1], closed policy classes satisfy O(H)-mismatch gradient dominance while non-closed classes satisfy global degree-1 and factor-e local PL bounds under kernel-gradient sensitivity with matching Omega((gamma Lambda)^(H-1)) lower bounds.

[One-pager](solutions/FRL-821/v1/summary.md) · [Paper](solutions/FRL-821/v1/manuscript.md) · [Lean](solutions/FRL-821/v1/lean/Solution.lean) · [Prior work](solutions/FRL-821/v1/review/literature.md)

[**FRL-829 · Under Asadi et al.'s changing-objective optimization paradigm for TD, does semi-gradient TD enjoy free monotonic residual descent, and how does it extend to stochastic K-step and non-convex neural TD?**](solutions/FRL-829/v1/) · Sharp characterization

Under force dominance eta = F_theta / F_w < 1, deterministic semi-gradient TD unconditionally contracts both the Euclidean gradient residual and parameter distance monotonically at exact sharp rate tau_K(alpha) < sigma_K < 1 for all K >= 1 and K = infinity (Open Question I), multi-dimensional (Phi, D) stability splits into convex spectrahedral LMIs versus non-convex D_spec and a d = 1 numerical-radius versus d >= 2 operator-norm dichotomy (Open Question II), and non-convex mu-PL preserves contraction for K = infinity and K > K_0 while failing at K = 1 (Open Question IV); stochastic and Markovian minibatches (Open Question III) remain open.

[One-pager](solutions/FRL-829/v1/summary.md) · [Paper](solutions/FRL-829/v1/manuscript.md) · [Lean](solutions/FRL-829/v1/lean/Solution.lean) · [Prior work](solutions/FRL-829/v1/review/literature.md)

[**FRL-833 · Does Online Sabotaged Shortest Path admit a polynomial-time collapsed algorithm with low specialist regret?**](solutions/FRL-833/v1/) · Disproof

No. On simple planar treewidth-2 series-parallel DAGs, any learner (even computationally unbounded) suffers unconditional minimax specialist regret >= 0.0660 K sqrt(T ln D), proving adversarial sabotage destroys the sqrt(K) range-factor improvement of unsabotaged Component Hedge (resolving Part B, open for 11 years); computationally, Part A's DNF-hardness reduction for sleeping shortest paths was previously established by Kale, Lee, and Pal (NIPS 2016, arXiv:1509.03600), and we formally certify DNF, noisy Theta(log n)-parity, and noisy decision-tree reductions on treewidth-2 DAGs alongside exact rank-1 and decoupled barriers and the Neu-Valko positive dichotomy.

[One-pager](solutions/FRL-833/v1/summary.md) · [Paper](solutions/FRL-833/v1/manuscript.md) · [Lean](solutions/FRL-833/v1/lean/Solution.lean) · [Prior work](solutions/FRL-833/v1/review/literature.md)

[**FRL-773 · Can observation-predictive transition world models ever achieve strictly lower worst-case regret than Value-Targeted Regression over general realizable transition classes?**](solutions/FRL-773/v1/) · Protocol-specific counterexample

Full next-state likelihood can beat scalar value-targeted regression when the learner retains only the regression statistics and current state. A forced move to a common decision state hides the informative observation. The comparison leaves policies with full history outside its scope.

[One-pager](solutions/FRL-773/v1/summary.md) · [Paper](solutions/FRL-773/v1/manuscript.md) · [Lean](solutions/FRL-773/v1/lean/Solution.lean) · [Prior work](solutions/FRL-773/v1/review/literature.md)

[**FRL-785 · Under what spectral and initiation-set conditions do global-initiation eigenoptions reduce the ε-greedy random-walk covering length to polynomial while point-initiation covering options fail?**](solutions/FRL-785/v1/) · Separation and counterexamples

On a center-biased path, two signed eigenoptions give linear-time coverage while the primitive walk and a pair of point options take exponential time. A reset mechanism shows why global initiation alone can fail.

[One-pager](solutions/FRL-785/v1/summary.md) · [Paper](solutions/FRL-785/v1/manuscript.md) · [Lean](solutions/FRL-785/v1/lean/Solution.lean) · [Prior work](solutions/FRL-785/v1/review/literature.md)

[**FRL-787 · What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?**](solutions/FRL-787/v1/) · Partial characterization

Support-preserving quantization gives a control bound beyond the stated total-variation condition. Exact curves hold for an exogenous reveal model and for a high-cost active probe. The general finite-memory curve remains open.

[One-pager](solutions/FRL-787/v1/summary.md) · [Paper](solutions/FRL-787/v1/manuscript.md) · [Lean](solutions/FRL-787/v1/lean/Solution.lean) · [Prior work](solutions/FRL-787/v1/review/literature.md)

[**FRL-809 · Can random-order continual linear classification, convex POCS, and smooth interpolating last-iterate SGD achieve a logarithm-free O(1/k) rate?**](solutions/FRL-809/v1/) · Partial bounds

For interpolating quadratic SGD, a noncommuting tree example separates the risk from the commuting rate near the stability boundary. Half-space projections refute a pathwise proof extension. The random convex projection rate remains open.

[One-pager](solutions/FRL-809/v1/summary.md) · [Paper](solutions/FRL-809/v1/manuscript.md) · [Lean](solutions/FRL-809/v1/lean/Solution.lean) · [Prior work](solutions/FRL-809/v1/review/literature.md)

[**FRL-828 · When do target networks alone (η = 0) overcome the deadly triad, is the truncated projected Bellman fixed point unique, and can finite-sample DQN converge without Bellman completeness?**](solutions/FRL-828/v1/) · Partial characterization

A clipped projected Bellman iteration can cycle even with a unique fixed point. Fixed-behavior linear evaluation admits exact stability tests for two target-network models. General control with changing behavior remains open.

[One-pager](solutions/FRL-828/v1/summary.md) · [Paper](solutions/FRL-828/v1/manuscript.md) · [Lean](solutions/FRL-828/v1/lean/Solution.lean) · [Prior work](solutions/FRL-828/v1/review/literature.md)

[**FRL-799 · What is the exact query complexity and structural capacity dimension of Test-Time Training for approximate sampling from tilted sequence distributions?**](solutions/FRL-799/v1/) · Partial bounds

Conditional prediction gives approximate sampling with fifth-power dependence on prefix distortion for finite classes. Exact leaf queries attain the optimal linear order in the small-class regime. A cutting-plane argument covers log-concave conditional models with a parameter margin.

[One-pager](solutions/FRL-799/v1/summary.md) · [Paper](solutions/FRL-799/v1/manuscript.md) · [Lean](solutions/FRL-799/v1/lean/Solution.lean) · [Prior work](solutions/FRL-799/v1/review/literature.md)

[**FRL-805 · When do non-convex neural optimization dynamics achieve coherence-based Bregman self-improvement, and how does generator-invariant rigidity extend to general convex sets?**](solutions/FRL-805/v1/) · Scoped guarantees

A uniform trajectory bound yields convergence of sampled SGD for shared logits with a full-row-rank feature path. Finite interpolation tests detect rigidity on arbitrary closed convex constraints. A convex program learns a mixture of candidate transformations under a bound on task distortion.

[One-pager](solutions/FRL-805/v1/summary.md) · [Paper](solutions/FRL-805/v1/manuscript.md) · [Lean](solutions/FRL-805/v1/lean/Solution.lean) · [Prior work](solutions/FRL-805/v1/review/literature.md)

[**FRL-815 · Is the matrix-PSD condition necessary for zero incrementality loss in capacity-constrained LQG continual learning, and what is the optimal low-capacity rate-distortion and continual-RL frontier?**](solutions/FRL-815/v1/) · Variational solution and control bounds

A precision inequality on the filtered signal is necessary and sufficient for zero incremental loss. A posterior optimization gives the exact value and an optimal learner at finite horizons. In the 300-coordinate example the gap is positive exactly up to a threshold between 99.048 and 99.049 bits. A scalar action cost can force a strict gap from directed-information control.

[One-pager](solutions/FRL-815/v1/summary.md) · [Paper](solutions/FRL-815/v1/manuscript.md) · [Lean](solutions/FRL-815/v1/lean/Solution.lean) · [Prior work](solutions/FRL-815/v1/review/literature.md)

[**FRL-834 · Must every non-adaptive stochastic approximation algorithm query suboptimal iterates infinitely often?**](solutions/FRL-834/v1/) · Sharp quadratic query bounds

The best asymptotic loss at precommitted streaming least-squares queries costs a square-root condition factor over a separate estimate. With no curvature floor the sharp uniform anytime rates are t^(−2/3) for excess loss and t^(−4/5) for squared gradient on quadratics under their respective noise bounds. A variational formula gives the leading scalar-coefficient constant.

[One-pager](solutions/FRL-834/v1/summary.md) · [Paper](solutions/FRL-834/v1/manuscript.md) · [Lean](solutions/FRL-834/v1/lean/Solution.lean) · [Prior work](solutions/FRL-834/v1/review/literature.md)

[**FRL-595 · Can an online linear off-policy TD method achieve bounded approximation error with finite variance?**](solutions/FRL-595/v1/) · Resolution by reward class

Waiting for returns to observed states yields an online off-policy TD learner with linear work and storage, a feature-independent approximation factor and mean-square error of order 1/t in the original stream. The guarantee uses finite conditional reward second moments. With arbitrary finite-mean rewards a single-law obstruction defeats the rate.

[One-pager](solutions/FRL-595/v1/summary.md) · [Paper](solutions/FRL-595/v1/manuscript.md) · [Lean](solutions/FRL-595/v1/lean/Solution.lean) · [Prior work](solutions/FRL-595/v1/review/literature.md)

[**FRL-618 · Do unregularized exact, categorical, or quantile distributional Q-learning converge in tabular control?**](solutions/FRL-618/v1/) · Convergence criteria and counterexamples

With a unique optimal policy, exact laws and unclipped categorical updates converge under the stated sampling conditions. Clipped C51 and sampled quantile regression can cycle almost surely in three states despite strict true action gaps. The limiting action gaps trace a six-sided polygon. A separate theorem gives point convergence for sampled policy evaluation.

[One-pager](solutions/FRL-618/v1/summary.md) · [Paper](solutions/FRL-618/v1/manuscript.md) · [Lean](solutions/FRL-618/v1/lean/Solution.lean) · [Prior work](solutions/FRL-618/v1/review/literature.md)

[**FRL-825 · Does standard unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no explicit KL trust region converge globally, and what is its sharp closed-loop stability boundary?**](solutions/FRL-825/v1/) · Convergence criteria and counterexamples

With a learned TD critic, a second PPO-Clip epoch can drive a two-action softmax policy to the strictly worse action almost surely. The binary family has an exact worst-case threshold for a zero liminf value gap. In layered tabular problems, an iterated logarithm test controls global convergence. Small effective steps give an inverse-square-root stationarity and critic tracking rate at fixed batch size.

[One-pager](solutions/FRL-825/v1/summary.md) · [Paper](solutions/FRL-825/v1/manuscript.md) · [Lean](solutions/FRL-825/v1/lean/Solution.lean) · [Prior work](solutions/FRL-825/v1/review/literature.md)

[**FRL-826 · What is the minimax horizon–group-size–staleness frontier for synchronous and asynchronous GRPO under trajectory versus token importance correction and finite-G normalization bias?**](solutions/FRL-826/v1/) · Minimax bounds and convergence criteria

When a verifier is accessible only through samples, the effective batch size can count prompts, responses, or the smaller of the two group dimensions. The stationarity bounds match up to logarithms for sufficiently long horizons. With independent logits, refreshed finite-group updates converge almost surely under the stated step schedule. With a shared logit, two clipped passes can select the worse policy.

[One-pager](solutions/FRL-826/v1/summary.md) · [Paper](solutions/FRL-826/v1/manuscript.md) · [Lean](solutions/FRL-826/v1/lean/Solution.lean) · [Prior work](solutions/FRL-826/v1/review/literature.md)

[**FRL-827 · What first-principles theory governs the entropy–performance law, optimal entropy trajectory, and pass-at-1 versus pass-at-k inversion and support-expansion frontier in RLVR?**](solutions/FRL-827/v1/) · Interference threshold and coverage tradeoffs

A shared policy can represent near-perfect answers to all prompts and still stop learning one of them permanently. For binary logits with a positive definite feature Gram matrix and nonpositive cross terms, an exact test classifies the possible outcomes. The two-prompt model gives a sharp rescue exponent. A three-prompt example separates per-prompt floors from the optimal aggregate pass-at-k tradeoff.

[One-pager](solutions/FRL-827/v1/summary.md) · [Paper](solutions/FRL-827/v1/manuscript.md) · [Lean](solutions/FRL-827/v1/lean/Solution.lean) · [Prior work](solutions/FRL-827/v1/review/literature.md)

[**FRL-811 · Does any O(D^2)-memory quadratic weighting scheme prevent forgetting in continual linear classification, and what is the exact implicit bias of early-stopped continual gradient flow?**](solutions/FRL-811/v1/) · Memory bounds and early-stopping limits

In three dimensions a single new example can force a learner to recover any chosen bit of the history. With unit-bounded inputs, a positive margin and sufficiently fine dyadic precision, a compressed geometric table gives matching retained-bit bounds at fixed dimension. For exponential and logistic gradient flow, a finite polygonal procedure determines the early-stopping limit. Either method can preserve an old label that the other loses.

[One-pager](solutions/FRL-811/v1/summary.md) · [Paper](solutions/FRL-811/v1/manuscript.md) · [Lean](solutions/FRL-811/v1/lean/Solution.lean) · [Prior work](solutions/FRL-811/v1/review/literature.md)

[**FRL-835 · What is the optimal gap-dependent pseudo-regret for stochastic decision-theoretic online learning under pure ε-differential privacy?**](solutions/FRL-835/v1/) · Sharp rates across private expert gap profiles

For every horizon and list of gaps, including ties, a binomial calculation determines the minimax pseudo-regret up to universal factors when action losses are independent. Three noisy selection rules attain this rate after Bernoulli conversion. With a unique best action, a simpler horizon-free formula also covers dependence within each round. Two actions and two records expose a privacy calibration error.

[One-pager](solutions/FRL-835/v1/summary.md) · [Paper](solutions/FRL-835/v1/manuscript.md) · [Lean](solutions/FRL-835/v1/lean/Solution.lean) · [Prior work](solutions/FRL-835/v1/review/literature.md)

[**FRL-839 · What is the exact system-theoretic parameter dependence in finite-sample adaptive LQR regret?**](solutions/FRL-839/v1/) · Sharp local regret for state-feedback LQR

For a fully observed linear system with both dynamics matrices unknown, full-rank Gaussian noise and a Riccati terminal cost, the manuscript derives exact leading regret constants on shrinking neighborhoods. It also gives bounds within universal factors at every shrinking radius, a policy that needs no known stabilizer, and a sharp cost for isotropic residual excitation.

[One-pager](solutions/FRL-839/v1/summary.md) · [Paper](solutions/FRL-839/v1/manuscript.md) · [Lean](solutions/FRL-839/v1/lean/Solution.lean) · [Prior work](solutions/FRL-839/v1/review/literature.md)

[**FRL-836 · Can fixed-confidence pure exploration match Theorem 33.5 in finite time without ad-hoc forced exploration, and what characterizes instance-dependent simple regret?**](solutions/FRL-836/v1/) · Finite confidence bounds and exact Gaussian exploration prices

For unit-variance Gaussian arms the manuscript gives a fixed-confidence bound with the exact leading coefficient, lower bounds on its additive cost and a sharp two-arm range law. At fixed budget it describes attainable recommendation tails over permutation and translation families and gives exact worst-case pointwise error prices for two benchmarks at every fixed arm count.

[One-pager](solutions/FRL-836/v1/summary.md) · [Paper](solutions/FRL-836/v1/manuscript.md) · [Lean](solutions/FRL-836/v1/lean/Solution.lean) · [Prior work](solutions/FRL-836/v1/review/literature.md)

[**FRL-347 · Can deterministic Top Two explore every arm quickly enough without forced exploration?**](solutions/FRL-347/v1/) · Exponential exploration without forced pulls for distinct Gaussian means

The original deterministic rule has a finite expected time to permanent correct leadership and sufficient exploration. The tail decays exponentially, and all counts eventually grow at least linearly. The manuscript also determines when an added logarithmic challenger penalty restores a finite mean in the presence of inferior ties and gives a pairwise stopping test with a sharp second term.

[One-pager](solutions/FRL-347/v1/summary.md) · [Paper](solutions/FRL-347/v1/manuscript.md) · [Lean](solutions/FRL-347/v1/lean/Solution.lean) · [Prior work](solutions/FRL-347/v1/review/literature.md)

[**FRL-348 · Can one fixed-budget learner attain the best error exponent on every thresholding instance?**](solutions/FRL-348/v2/) · No universal optimum for Gaussian signs. The sharp simultaneous fraction is 4K/(K+1)²

Version 1 proved nonexistence and a sharp upper bound on simultaneous performance. Version 2 attains that bound and gives a single rule beating the static oracle at every fixed instance. It also brackets the finite-budget minimax error within K−1 observations and quantifies the cost of allowing the worst instance to vary with the budget.

[One-pager](solutions/FRL-348/v2/summary.md) · [Paper](solutions/FRL-348/v2/manuscript.md) · [Lean](solutions/FRL-348/v2/lean/Solution.lean) · [Prior work](solutions/FRL-348/v2/review/literature.md)

[**FRL-314 · Can adaptive sampling universally beat equal allocation with three or more Bernoulli arms?**](solutions/FRL-314/v1/) · Two batches beat equal allocation on every Bernoulli instance with at least three arms

Use an equal pilot, shorten one arm according to the second-largest pilot count, then compare all empirical means. The error exponent strictly improves at every unique-best instance. On [δ, 1−δ] the relative improvement is at least δ/[8(K−1)]. No positive percentage holds over the full open interval. The worst-case price against an oracle that chooses static weights is exactly K.

[One-pager](solutions/FRL-314/v1/summary.md) · [Paper](solutions/FRL-314/v1/manuscript.md) · [Lean](solutions/FRL-314/v1/lean/Solution.lean) · [Prior work](solutions/FRL-314/v1/review/literature.md)

[**FRL-050 · Can a learner find a best arm without losing a logarithm?**](solutions/FRL-050/v1/) · Adapting to an unknown gap costs a logarithm even when a quarter of the arms are optimal

Three Bernoulli means suffice. The learner must spread its error exponent over possible gap scales. Some scale loses a full logarithm in the budget, even if the fraction of optimal arms is known. A tournament and a noisy vote attain the matching rate using only the budget.

[One-pager](solutions/FRL-050/v1/summary.md) · [Paper](solutions/FRL-050/v1/manuscript.md) · [Lean](solutions/FRL-050/v1/lean/Solution.lean) · [Prior work](solutions/FRL-050/v1/review/literature.md)

[**FRL-608 · What is the exact logarithmic factor in minimax regret for strongly observable undirected feedback graphs?**](solutions/FRL-608/v1/) · The upper logarithm is sharp for the worst graph. A revealing hub changes the rate.

A horizon-dependent optimization gives matching bounds on every forest, on stars of cliques and on bipartite graphs once the observation scale reaches log K. For a single star it identifies the exact logarithmic correction to the cost of using the hub. Different graphs with identical action counts and independence numbers can have different rates.

[One-pager](solutions/FRL-608/v1/summary.md) · [Paper](solutions/FRL-608/v1/manuscript.md) · [Lean](solutions/FRL-608/v1/lean/Solution.lean) · [Prior work](solutions/FRL-608/v1/review/literature.md)

[**FRL-607 · What is the sharp action-count dependence in locally observable finite partial monitoring?**](solutions/FRL-607/v1/) · With a linear outcome factor the sharp action exponent is one half, up to logarithms.

Every nondegenerate locally observable game admits regret at most 64 m √(kn log k). A family with shared outcomes forces the product of m and √(kn), up to the horizon cap. With a fixed number of outcomes a different learner removes all dependence on the number of actions.

[One-pager](solutions/FRL-607/v1/summary.md) · [Paper](solutions/FRL-607/v1/manuscript.md) · [Lean](solutions/FRL-607/v1/lean/Solution.lean) · [Prior work](solutions/FRL-607/v1/review/literature.md)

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
| [FRL-001](questions/FRL-001/v3/) | [Do realizability and coverage suffice for online exploration?](questions/FRL-001/v3/) | Exploration | Preprint claim |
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
| [FRL-014](questions/FRL-014/v1/) | [How many bits must a controller remember?](questions/FRL-014/v1/) | Partial observability | [Lean submission](solutions/FRL-014/v1/) |
| [FRL-015](questions/FRL-015/v1/) | [Can an observable POMDP be learned with fewer episodes?](questions/FRL-015/v1/) | Partial observability | Open question |
| [FRL-016](questions/FRL-016/v1/) | [Can regret grow as the square root of episodes in latent MDPs?](questions/FRL-016/v1/) | Partial observability | Open question |
| [FRL-017](questions/FRL-017/v1/) | [Can we decide the exact chance of reaching a goal?](questions/FRL-017/v1/) | Planning | Open question |
| [FRL-018](questions/FRL-018/v1/) | [Does covering an optimal policy reduce the price of Bellman error?](questions/FRL-018/v1/) | Learning theory | Open question |
| [FRL-019](questions/FRL-019/v1/) | [Is latent coverage enough to learn from rich observations?](questions/FRL-019/v1/) | Exploration | Open question |
| [FRL-020](questions/FRL-020/v1/) | [Can the latent state count disappear from the episode bound?](questions/FRL-020/v1/) | Exploration | Open question |
| [FRL-021](questions/FRL-021/v1/) | [Can efficient imitation use fewer queries and rollouts together?](questions/FRL-021/v1/) | Learning theory | Open question |
| [FRL-022](questions/FRL-022/v1/) | [Does QV-learning converge as the policy turns greedy?](questions/FRL-022/v1/) | Optimization | [Lean submission](solutions/FRL-022/v1/) |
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
| [FRL-038](questions/FRL-038/v2/) | [How often must a learner ask an expert what to do?](questions/FRL-038/v2/) | Imitation learning | Preprint claim |
| [FRL-039](questions/FRL-039/v2/) | [How many episodes certify a good hierarchy of skills?](questions/FRL-039/v2/) | Exploration | Open question |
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
| [FRL-050](questions/FRL-050/v1/) | [Can a learner find a best arm without losing a logarithm?](questions/FRL-050/v1/) | Exploration | [Lean submission](solutions/FRL-050/v1/) |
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
| [FRL-068](questions/FRL-068/v1/) | [How much data reveals the long-run variance of rewards?](questions/FRL-068/v1/) | Markov chains | [Lean submission](solutions/FRL-068/v1/) |
| [FRL-069](questions/FRL-069/v1/) | [How much do repeated demonstrations reveal about hidden rewards?](questions/FRL-069/v1/) | Imitation learning | Open question |
| [FRL-070](questions/FRL-070/v1/) | [Must greedy preference learning pay an exponential cost?](questions/FRL-070/v1/) | Learning theory | [Lean submission](solutions/FRL-070/v1/) |
| [FRL-071](questions/FRL-071/v1/) | [How many noisy payoffs reveal which actions an equilibrium uses?](questions/FRL-071/v1/) | Learning theory | Open question |
| [FRL-072](questions/FRL-072/v1/) | [Can independent players learn a strict equilibrium at the optimal rate?](questions/FRL-072/v1/) | Learning theory | Open question |
| [FRL-073](questions/FRL-073/v1/) | [Does Thompson sampling stay fast when a game has several equilibria?](questions/FRL-073/v1/) | Learning theory | Open question |
| [FRL-074](questions/FRL-074/v1/) | [Can a grid planner beat a factor of 1.5 with fewer robots?](questions/FRL-074/v1/) | Planning | Open question |
| [FRL-075](questions/FRL-075/v1/) | [Can a few robots take optimal routes through any grid maze?](questions/FRL-075/v1/) | Planning | Conjecture |
| [FRL-076](questions/FRL-076/v1/) | [How hard is it to tell whether every step of a plan could be necessary?](questions/FRL-076/v1/) | Planning | Open question |
| [FRL-077](questions/FRL-077/v1/) | [Can a learner handle long memory when hidden states are noisy?](questions/FRL-077/v1/) | Partial observability | Open question |
| [FRL-078](questions/FRL-078/v1/) | [How much does a longer episode cost when the dynamics are smooth?](questions/FRL-078/v1/) | Learning theory | Open question |
| [FRL-079](questions/FRL-079/v1/) | [How long does quantile TD take to approach its target?](questions/FRL-079/v1/) | Optimization | Open question |
| [FRL-080](questions/FRL-080/v1/) | [When does a fixed learning rate leave a square-root bias?](questions/FRL-080/v1/) | Optimization | [Lean submission](solutions/FRL-080/v1/) |
| [FRL-081](questions/FRL-081/v1/) | [Can reusing the same trajectories save a horizon factor in policy evaluation?](questions/FRL-081/v1/) | Learning theory | Open question |
| [FRL-082](questions/FRL-082/v1/) | [Can an offline learner use trajectories from a mix of policies?](questions/FRL-082/v1/) | Learning theory | Open question |
| [FRL-083](questions/FRL-083/v1/) | [Can imitation avoid a horizon penalty if the model fits the expert’s values?](questions/FRL-083/v1/) | Imitation learning | Open question |
| [FRL-084](questions/FRL-084/v1/) | [Can an efficient learner match optimal regret with one score per episode?](questions/FRL-084/v1/) | Learning theory | [Lean submission](solutions/FRL-084/v1/) |
| [FRL-085](questions/FRL-085/v1/) | [How many recordings suffice when two players act almost alike?](questions/FRL-085/v1/) | Representation learning | Open question |
| [FRL-086](questions/FRL-086/v1/) | [Which predictive features can remain stable despite being suboptimal?](questions/FRL-086/v1/) | Representation learning | [Lean submission](solutions/FRL-086/v1/) |
| [FRL-087](questions/FRL-087/v1/) | [Do optimal action values suffice when a short history reveals the state?](questions/FRL-087/v1/) | Partial observability | Open question |
| [FRL-088](questions/FRL-088/v1/) | [Can a learner exploit Euclidean separation of beliefs about hidden states?](questions/FRL-088/v1/) | Partial observability | Open question |
| [FRL-089](questions/FRL-089/v1/) | [Can short observation sequences make planning efficient?](questions/FRL-089/v1/) | Partial observability | Open question |
| [FRL-090](questions/FRL-090/v1/) | [Can players plan an equilibrium efficiently with informative private signals?](questions/FRL-090/v1/) | Partial observability | Open question |
| [FRL-091](questions/FRL-091/v1/) | [Does revealing a learner’s random draws make limited memory more costly?](questions/FRL-091/v1/) | Learning theory | Open question |
| [FRL-092](questions/FRL-092/v1/) | [Can a fixed search order keep up with adaptive navigation?](questions/FRL-092/v1/) | Planning | Conjecture |
| [FRL-093](questions/FRL-093/v1/) | [How far should a traveler trust a forecast of road closures?](questions/FRL-093/v1/) | Planning | Conjecture |
| [FRL-094](questions/FRL-094/v1/) | [Does tree search error grow only linearly with depth?](questions/FRL-094/v1/) | Planning | Conjecture |
| [FRL-095](questions/FRL-095/v1/) | [How fast can a fixed search budget reveal the best first move?](questions/FRL-095/v1/) | Planning | Open question |
| [FRL-096](questions/FRL-096/v1/) | [Can a few agents take optimal routes through any tree?](questions/FRL-096/v1/) | Planning | Conjecture |
| [FRL-097](questions/FRL-097/v1/) | [Can a player compute its best long-run payoff against Hedge?](questions/FRL-097/v1/) | Planning | Open question |
| [FRL-098](questions/FRL-098/v1/) | [Can random tie-breaking still make double oracle take exponential time?](questions/FRL-098/v1/) | Optimization | Open question |
| [FRL-099](questions/FRL-099/v1/) | [Can a fast learner keep square-root regret when opposing moves are hidden?](questions/FRL-099/v1/) | Learning theory | Open question |
| [FRL-100](questions/FRL-100/v1/) | [How small can swap regret be with one loss observation per round?](questions/FRL-100/v1/) | Learning theory | Open question |
| [FRL-101](questions/FRL-101/v1/) | [Can optimistic gradient descent compete with nonconvex proximal maps?](questions/FRL-101/v1/) | Optimization | Open question |
| [FRL-102](questions/FRL-102/v1/) | [Can linear features give square-root regret and constraint violation?](questions/FRL-102/v1/) | Learning theory | Open question |
| [FRL-103](questions/FRL-103/v1/) | [Can adaptive control compete with the best safe policy?](questions/FRL-103/v1/) | Learning theory | Open question |
| [FRL-104](questions/FRL-104/v1/) | [Can a learner control coupled coordinates safely with square-root regret?](questions/FRL-104/v1/) | Learning theory | Open question |
| [FRL-105](questions/FRL-105/v1/) | [What does it cost to preserve an offline recommendation score?](questions/FRL-105/v1/) | Learning theory | Open question |
| [FRL-106](questions/FRL-106/v1/) | [Can efficient fine-tuning work with poorly conditioned features?](questions/FRL-106/v1/) | Learning theory | Open question |
| [FRL-107](questions/FRL-107/v1/) | [Can a nonlinear learner explore in a number of deployments linear in the horizon?](questions/FRL-107/v1/) | Exploration | Open question |
| [FRL-108](questions/FRL-108/v1/) | [Can low V-type Bellman eluder dimension give square-root regret?](questions/FRL-108/v1/) | Exploration | Open question |
| [FRL-109](questions/FRL-109/v2/) | [Which feedback graphs keep early exploration costs low?](questions/FRL-109/v2/) | Exploration | Preprint claim |
| [FRL-110](questions/FRL-110/v1/) | [Can one agent learn periodic control without resets?](questions/FRL-110/v1/) | Exploration | Open question |
| [FRL-111](questions/FRL-111/v1/) | [Can an agent learn its own features and keep square-root regret?](questions/FRL-111/v1/) | Representation learning | Open question |
| [FRL-112](questions/FRL-112/v1/) | [Can average-reward TD diverge almost surely with a global clock?](questions/FRL-112/v1/) | Optimization | Open question |
| [FRL-113](questions/FRL-113/v1/) | [Can mixing give a fourth-power bound for synchronous Q-learning?](questions/FRL-113/v1/) | Optimization | Open question |
| [FRL-114](questions/FRL-114/v1/) | [How fast does softmax policy gradient learn without a fixed budget?](questions/FRL-114/v1/) | Optimization | Open question |
| [FRL-115](questions/FRL-115/v1/) | [How fast can a mean-field policy gradient approach optimal return?](questions/FRL-115/v1/) | Optimization | Open question |
| [FRL-116](questions/FRL-116/v1/) | [When does signed trajectory regret preserve the free-energy law?](questions/FRL-116/v1/) | Learning theory | Open question |
| [FRL-117](questions/FRL-117/v1/) | [Can deep TD converge from a wide neighborhood without projecting its weights?](questions/FRL-117/v1/) | Optimization | Conjecture |
| [FRL-118](questions/FRL-118/v1/) | [Can a policy oracle learn at the square-root rate from duels alone?](questions/FRL-118/v1/) | Learning theory | Open question |
| [FRL-119](questions/FRL-119/v1/) | [Can one batch of trajectory comparisons avoid the extra dimension cost?](questions/FRL-119/v1/) | Learning theory | Open question |
| [FRL-120](questions/FRL-120/v1/) | [Which rewards rank every feasible trajectory the same way?](questions/FRL-120/v1/) | Learning theory | [Lean submission](solutions/FRL-120/v1/) |
| [FRL-121](questions/FRL-121/v1/) | [Does choosing clips after an episode improve reward learning?](questions/FRL-121/v1/) | Learning theory | Open question |
| [FRL-122](questions/FRL-122/v1/) | [Can a learner train both levels of an option hierarchy without a coverage penalty?](questions/FRL-122/v1/) | Learning theory | Open question |
| [FRL-123](questions/FRL-123/v1/) | [Does first-visit Monte Carlo control converge at high discounts?](questions/FRL-123/v1/) | Learning theory | [Lean submission](solutions/FRL-123/v1/) |
| [FRL-124](questions/FRL-124/v1/) | [How fast can linear SARSA approach a bounded region without projection?](questions/FRL-124/v1/) | Optimization | Open question |
| [FRL-125](questions/FRL-125/v1/) | [How fast does emphatic TD learn with its full trace?](questions/FRL-125/v1/) | Learning theory | Open question |
| [FRL-126](questions/FRL-126/v1/) | [Can an algorithm recognize a high limit-superior average reward?](questions/FRL-126/v1/) | Partial observability | Open question |
| [FRL-127](questions/FRL-127/v1/) | [Can occasional glimpses of the state make an exact reward threshold decidable?](questions/FRL-127/v1/) | Partial observability | Open question |
| [FRL-128](questions/FRL-128/v1/) | [Can the gradient certify optimal control from a finite input and output history?](questions/FRL-128/v1/) | Optimization | Open question |
| [FRL-129](questions/FRL-129/v1/) | [Can one noisy record identify an explosive system’s input response?](questions/FRL-129/v1/) | Partial observability | Open question |
| [FRL-130](questions/FRL-130/v1/) | [Can a fast estimator attain the best error rate for sparse dynamics?](questions/FRL-130/v1/) | Learning theory | Open question |
| [FRL-131](questions/FRL-131/v1/) | [When does one way of intervening always earn at least as much as another?](questions/FRL-131/v1/) | Planning | Open question |
| [FRL-132](questions/FRL-132/v1/) | [Does convergence of game values let players earn their payoff steadily?](questions/FRL-132/v1/) | Planning | [Lean submission](solutions/FRL-132/v1/) |
| [FRL-133](questions/FRL-133/v1/) | [Can a player in the Big Match beat the log-log memory bound?](questions/FRL-133/v1/) | Planning | Open question |
| [FRL-134](questions/FRL-134/v1/) | [How hard is reaching a goal by pulling blocks that can fall?](questions/FRL-134/v1/) | Planning | Open question |
| [FRL-135](questions/FRL-135/v1/) | [Can a planner efficiently decide whether every passage can be crossed on one trip?](questions/FRL-135/v1/) | Planning | Open question |
| [FRL-136](questions/FRL-136/v1/) | [Can a planner efficiently find a simple grid path through required vertices?](questions/FRL-136/v1/) | Planning | Open question |
| [FRL-137](questions/FRL-137/v1/) | [Does avoiding immediate reversals make random goals quicker to reach?](questions/FRL-137/v1/) | Markov chains | Conjecture |
| [FRL-138](questions/FRL-138/v1/) | [Do two reset points minimize mean Brownian search time?](questions/FRL-138/v1/) | Planning | Conjecture |
| [FRL-139](questions/FRL-139/v1/) | [What does a learner lose when it sees only the exact episode total?](questions/FRL-139/v1/) | Learning theory | [Lean submission](solutions/FRL-139/v1/) |
| [FRL-140](questions/FRL-140/v1/) | [Can a learner predict a long computation from polylogarithmically many state labels?](questions/FRL-140/v1/) | Learning theory | [Lean submission](solutions/FRL-140/v1/) |
| [FRL-141](questions/FRL-141/v2/) | [Can horizon-free regret avoid a polynomial cost in the early episodes?](questions/FRL-141/v2/) | Learning theory | Preprint claim |
| [FRL-142](questions/FRL-142/v1/) | [Can an efficient learner save samples by comparing policies?](questions/FRL-142/v1/) | Exploration | Open question |
| [FRL-143](questions/FRL-143/v1/) | [Can a posterior test replace scheduled exploration?](questions/FRL-143/v1/) | Exploration | Conjecture |
| [FRL-144](questions/FRL-144/v1/) | [Does satisficing Thompson sampling attain square-root regret?](questions/FRL-144/v1/) | Exploration | Conjecture |
| [FRL-145](questions/FRL-145/v1/) | [Does good coverage make clipped fine-tuning efficient?](questions/FRL-145/v1/) | Optimization | [Lean submission](solutions/FRL-145/v1/) |
| [FRL-146](questions/FRL-146/v1/) | [Can a learner estimate one return without paying for the full function class?](questions/FRL-146/v1/) | Learning theory | Open question |
| [FRL-147](questions/FRL-147/v1/) | [Can offline policy learning adapt when every model class is incomplete?](questions/FRL-147/v1/) | Learning theory | Open question |
| [FRL-148](questions/FRL-148/v1/) | [Can a small change in dynamics and constraints expose a hidden reward difference?](questions/FRL-148/v1/) | Imitation learning | Conjecture |
| [FRL-149](questions/FRL-149/v1/) | [Which shifts of time-dependent choice scores can a stationary reward realize?](questions/FRL-149/v1/) | Imitation learning | Open question |
| [FRL-150](questions/FRL-150/v1/) | [Can policy iteration cycle when it regroups similar states?](questions/FRL-150/v1/) | Representation learning | Open question |
| [FRL-151](questions/FRL-151/v1/) | [Can refining a bisimilarity explanation take exponentially many updates?](questions/FRL-151/v1/) | Planning | Conjecture |
| [FRL-152](questions/FRL-152/v1/) | [Can short observation tests make hidden-state learning quasipolynomial?](questions/FRL-152/v1/) | Partial observability | Open question |
| [FRL-153](questions/FRL-153/v1/) | [How many Gaussian perturbations let an ensemble match linear UCB?](questions/FRL-153/v1/) | Exploration | Open question |
| [FRL-154](questions/FRL-154/v1/) | [Can a safe learner match the square-root dependence on the state count?](questions/FRL-154/v1/) | Exploration | Open question |
| [FRL-155](questions/FRL-155/v2/) | [Can a learner ignore distractions that persist across steps?](questions/FRL-155/v2/) | Representation learning | Open question |
| [FRL-156](questions/FRL-156/v1/) | [Can values for different goals reveal the transition law?](questions/FRL-156/v1/) | Representation learning | Conjecture |
| [FRL-157](questions/FRL-157/v1/) | [Is choosing shortcuts that minimize cover time NP-hard?](questions/FRL-157/v1/) | Exploration | Conjecture |
| [FRL-158](questions/FRL-158/v1/) | [Can the same local shortcut help on one map and hurt on another?](questions/FRL-158/v1/) | Markov chains | [Lean submission](solutions/FRL-158/v1/) |
| [FRL-159](questions/FRL-159/v1/) | [When do skill values converge if they also set switching costs?](questions/FRL-159/v1/) | Optimization | Open question |
| [FRL-160](questions/FRL-160/v1/) | [Can exploration before seeing any rewards avoid a burn-in cost?](questions/FRL-160/v1/) | Exploration | [Lean submission](solutions/FRL-160/v1/) |
| [FRL-161](questions/FRL-161/v1/) | [Can each hidden context cost just one factor of the state–action count?](questions/FRL-161/v1/) | Partial observability | Open question |
| [FRL-162](questions/FRL-162/v1/) | [How hard is testing a hidden Markov model for identifiability?](questions/FRL-162/v1/) | Partial observability | Open question |
| [FRL-163](questions/FRL-163/v1/) | [Can noisy imitation avoid a cost for each candidate policy?](questions/FRL-163/v1/) | Imitation learning | Open question |
| [FRL-164](questions/FRL-164/v1/) | [Can efficient value-based imitation learn a stationary policy?](questions/FRL-164/v1/) | Imitation learning | Open question |
| [FRL-165](questions/FRL-165/v1/) | [Can projected gradient find the best two-layer predictor?](questions/FRL-165/v1/) | Optimization | Open question |
| [FRL-166](questions/FRL-166/v1/) | [Can a finite-state generator match a static prediction codebook?](questions/FRL-166/v1/) | Representation learning | Open question |
| [FRL-167](questions/FRL-167/v1/) | [What determines regret with hidden rewards and a continuum of actions?](questions/FRL-167/v1/) | Learning theory | Open question |
| [FRL-168](questions/FRL-168/v1/) | [Can delayed bandit reports cost only one logarithmic factor in the number of arms?](questions/FRL-168/v1/) | Learning theory | Open question |
| [FRL-169](questions/FRL-169/v1/) | [Does learning the dynamics cost extra when actions compete in pairs?](questions/FRL-169/v1/) | Learning theory | Open question |
| [FRL-170](questions/FRL-170/v1/) | [How large must a group be to expose a failure of synchronization?](questions/FRL-170/v1/) | Planning | Conjecture |
| [FRL-171](questions/FRL-171/v1/) | [Is safety decidable when a state distribution must avoid the boundary?](questions/FRL-171/v1/) | Planning | Conjecture |
| [FRL-172](questions/FRL-172/v1/) | [How does mixing time limit linear TD learning?](questions/FRL-172/v1/) | Learning theory | Open question |
| [FRL-173](questions/FRL-173/v1/) | [Do online gated eligibility traces converge?](questions/FRL-173/v1/) | Optimization | Open question |
| [FRL-174](questions/FRL-174/v1/) | [Can Q-learning certify when to refresh its frozen target?](questions/FRL-174/v1/) | Optimization | Open question |
| [FRL-175](questions/FRL-175/v1/) | [Can easy examples teach long paths in a mixed curriculum?](questions/FRL-175/v1/) | Optimization | Conjecture |
| [FRL-176](questions/FRL-176/v2/) | [Can softmax policy gradient keep its regret coefficient at larger steps?](questions/FRL-176/v2/) | Optimization | Preprint claim |
| [FRL-177](questions/FRL-177/v1/) | [Which finite return statistics have exact Bellman recursions?](questions/FRL-177/v1/) | Representation learning | [Lean submission](solutions/FRL-177/v1/) |
| [FRL-178](questions/FRL-178/v1/) | [Does the cost of learning rewards grow quadratically with the state count?](questions/FRL-178/v1/) | Imitation learning | Open question |
| [FRL-179](questions/FRL-179/v1/) | [Can a low-memory bandit get square-root regret with high probability?](questions/FRL-179/v1/) | Learning theory | Open question |
| [FRL-180](questions/FRL-180/v1/) | [How precisely can one trajectory reveal the average mixing time?](questions/FRL-180/v1/) | Markov chains | Open question |
| [FRL-181](questions/FRL-181/v1/) | [Can remembering a direction give a square-root gain in spectral gap?](questions/FRL-181/v1/) | Markov chains | Conjecture |
| [FRL-182](questions/FRL-182/v1/) | [Does Zig-Zag sampling attain its limiting rate on Student-t targets?](questions/FRL-182/v1/) | Markov chains | Open question |
| [FRL-183](questions/FRL-183/v1/) | [Can we compute the query growth rate of a recursive decision tree?](questions/FRL-183/v1/) | Planning | Open question |
| [FRL-184](questions/FRL-184/v1/) | [Does Exp3 keep payoff estimates nearly unbiased in tree search?](questions/FRL-184/v1/) | Planning | Conjecture |
| [FRL-185](questions/FRL-185/v1/) | [Does side-view Sokoban with gravity have polynomial-size certificates?](questions/FRL-185/v1/) | Planning | Open question |
| [FRL-186](questions/FRL-186/v1/) | [Do reachability games admit pure memoryless subgame-perfect equilibria?](questions/FRL-186/v1/) | Planning | Open question |
| [FRL-187](questions/FRL-187/v1/) | [How hard is it to combine safety and reachability goals?](questions/FRL-187/v1/) | Planning | Open question |
| [FRL-188](questions/FRL-188/v1/) | [Must players take turns changing their top action in a stable cycle?](questions/FRL-188/v1/) | Optimization | Conjecture |
| [FRL-189](questions/FRL-189/v1/) | [When can learning rules anticipate each other exactly?](questions/FRL-189/v1/) | Optimization | Open question |
| [FRL-190](questions/FRL-190/v1/) | [Can independent learners match coordinated learning under a shared budget?](questions/FRL-190/v1/) | Learning theory | Open question |
| [FRL-191](questions/FRL-191/v2/) | [Can online RL learn efficiently when every policy has linear action values?](questions/FRL-191/v2/) | Learning theory | Preprint claim |
| [FRL-192](questions/FRL-192/v1/) | [Can value iteration tolerate signed Bellman errors without replaying policies?](questions/FRL-192/v1/) | Exploration | Open question |
| [FRL-193](questions/FRL-193/v1/) | [How does capping the replay buffer change Q-learning’s convergence rate?](questions/FRL-193/v1/) | Learning theory | Open question |
| [FRL-194](questions/FRL-194/v1/) | [Does the ordinary cross-entropy update reach optimal action values?](questions/FRL-194/v1/) | Optimization | [Lean submission](solutions/FRL-194/v1/) |
| [FRL-195](questions/FRL-195/v1/) | [Can two decisions predict how memory changes success on long episodes?](questions/FRL-195/v1/) | Learning theory | Conjecture |
| [FRL-196](questions/FRL-196/v1/) | [Can slower step-size decay make any gain work in average-reward Q-learning?](questions/FRL-196/v1/) | Learning theory | Conjecture |
| [FRL-197](questions/FRL-197/v1/) | [Can averaging remove the penalty for using two learning rates?](questions/FRL-197/v1/) | Optimization | Open question |
| [FRL-198](questions/FRL-198/v1/) | [Can a learner under Markov noise get a tighter error bound at every step?](questions/FRL-198/v1/) | Markov chains | Open question |
| [FRL-199](questions/FRL-199/v1/) | [Can linear-time learning attain square-root regret with average rewards?](questions/FRL-199/v1/) | Learning theory | Open question |
| [FRL-200](questions/FRL-200/v1/) | [Can an efficient learner gather evidence for a near-optimal policy at the best rate?](questions/FRL-200/v1/) | Exploration | Open question |
| [FRL-201](questions/FRL-201/v1/) | [Can learning from trajectory comparisons avoid the extra horizon cost?](questions/FRL-201/v1/) | Learning theory | Open question |
| [FRL-202](questions/FRL-202/v2/) | [How much do many optimal actions help when the data are uneven?](questions/FRL-202/v2/) | Learning theory | [Lean submission](solutions/FRL-202/v1/) |
| [FRL-203](questions/FRL-203/v1/) | [How much can extra responses reduce the data needed to match several rewards at once?](questions/FRL-203/v1/) | Imitation learning | Open question |
| [FRL-204](questions/FRL-204/v1/) | [Does an arbitrary start make the next state harder to predict?](questions/FRL-204/v1/) | Markov chains | Open question |
| [FRL-205](questions/FRL-205/v1/) | [Must a uniquely ergodic filter have a rank-one observation limit?](questions/FRL-205/v1/) | Markov chains | Open question |
| [FRL-206](questions/FRL-206/v1/) | [Can a densely perturbed hidden cycle be learned from a few colors?](questions/FRL-206/v1/) | Partial observability | Open question |
| [FRL-207](questions/FRL-207/v1/) | [How hard is reaching a goal when observations track each possible state?](questions/FRL-207/v1/) | Planning | Open question |
| [FRL-208](questions/FRL-208/v1/) | [How hard is POMDP planning when the horizon is written in binary?](questions/FRL-208/v1/) | Planning | Open question |
| [FRL-209](questions/FRL-209/v1/) | [Can we decide bisimilarity of two state distributions in polynomial time?](questions/FRL-209/v1/) | Representation learning | Open question |
| [FRL-210](questions/FRL-210/v1/) | [How many reconstruction steps let latent feedback stabilize the original system?](questions/FRL-210/v1/) | Representation learning | Open question |
| [FRL-211](questions/FRL-211/v1/) | [How early can a control certificate fail as the cost limit rises?](questions/FRL-211/v1/) | Optimization | Open question |
| [FRL-212](questions/FRL-212/v1/) | [With two suppliers, does the bias span grow at most linearly with delivery time?](questions/FRL-212/v1/) | Markov chains | Open question |
| [FRL-213](questions/FRL-213/v1/) | [Can planning for every goal share work when action discounts vary?](questions/FRL-213/v1/) | Planning | Open question |
| [FRL-214](questions/FRL-214/v1/) | [Can DONQ-learning keep its expected regret rate with high probability?](questions/FRL-214/v1/) | Learning theory | Open question |
| [FRL-215](questions/FRL-215/v1/) | [Can posterior sampling keep policy regret low against an adapting opponent?](questions/FRL-215/v1/) | Partial observability | Open question |
| [FRL-216](questions/FRL-216/v1/) | [Does visit-based exploration approach equilibrium in zero-sum games?](questions/FRL-216/v1/) | Learning theory | Open question |
| [FRL-217](questions/FRL-217/v1/) | [Can fixed-step natural policy gradient beat a quadratic horizon cost?](questions/FRL-217/v1/) | Optimization | Open question |
| [FRL-218](questions/FRL-218/v1/) | [Can a policy-gradient diffusion keep a larger step without paying more regret?](questions/FRL-218/v1/) | Optimization | Open question |
| [FRL-219](questions/FRL-219/v1/) | [Can a learner use visible contexts to reach the square-root horizon bound?](questions/FRL-219/v1/) | Learning theory | Open question |
| [FRL-220](questions/FRL-220/v2/) | [Can adaptive level sampling make the final policy nearly stationary?](questions/FRL-220/v2/) | Optimization | [Lean submission](solutions/FRL-220/v1/) |
| [FRL-221](questions/FRL-221/v1/) | [Can the regret bound grow sublinearly in the number of possible dependency sets?](questions/FRL-221/v1/) | Learning theory | Open question |
| [FRL-222](questions/FRL-222/v1/) | [Can reward-free exploration cover a Block MDP with fewer episodes?](questions/FRL-222/v1/) | Exploration | Open question |
| [FRL-223](questions/FRL-223/v1/) | [Can one imitation rule learn quickly under either value model?](questions/FRL-223/v1/) | Imitation learning | Open question |
| [FRL-224](questions/FRL-224/v1/) | [Can minimax imitation of an optimal expert scale linearly with horizon?](questions/FRL-224/v1/) | Imitation learning | Conjecture |
| [FRL-225](questions/FRL-225/v1/) | [Can offline imitation learn faster with a nonconvex critic?](questions/FRL-225/v1/) | Imitation learning | Open question |
| [FRL-226](questions/FRL-226/v1/) | [Can recursive reweighting avoid a class-size penalty under adaptive logging?](questions/FRL-226/v1/) | Learning theory | Open question |
| [FRL-227](questions/FRL-227/v1/) | [Can offline policy learning keep its variance advantage without a horizon cost?](questions/FRL-227/v1/) | Learning theory | Conjecture |
| [FRL-228](questions/FRL-228/v1/) | [Can a planner optimize a logged model without an extra state-count penalty?](questions/FRL-228/v1/) | Learning theory | Conjecture |
| [FRL-229](questions/FRL-229/v1/) | [Can local policy updates match the optimal regret from statewise duels?](questions/FRL-229/v1/) | Learning theory | Open question |
| [FRL-230](questions/FRL-230/v1/) | [How far must expert histories extend to rule out incompatible reward machines?](questions/FRL-230/v1/) | Learning theory | Open question |
| [FRL-231](questions/FRL-231/v1/) | [How does the number of noisy sensor outcomes affect regret?](questions/FRL-231/v1/) | Partial observability | Open question |
| [FRL-232](questions/FRL-232/v1/) | [Can a finite partition of beliefs guide near-optimal long-run control?](questions/FRL-232/v1/) | Partial observability | Open question |
| [FRL-233](questions/FRL-233/v1/) | [Can a controller designed from sampled sensors achieve near-optimal average cost?](questions/FRL-233/v1/) | Partial observability | Open question |
| [FRL-234](questions/FRL-234/v1/) | [Does the value of a Kalman observation have a continuous limit as discounting vanishes?](questions/FRL-234/v1/) | Partial observability | Conjecture |
| [FRL-235](questions/FRL-235/v1/) | [Can one trajectory cover every state repeatedly without an extra logarithm?](questions/FRL-235/v1/) | Markov chains | Conjecture |
| [FRL-236](questions/FRL-236/v1/) | [Can reversible identity testing keep its sample bound when stationary laws differ?](questions/FRL-236/v1/) | Markov chains | Open question |
| [FRL-237](questions/FRL-237/v1/) | [Does gated Howard always finish in polynomially many updates?](questions/FRL-237/v1/) | Planning | Open question |
| [FRL-238](questions/FRL-238/v1/) | [Can short optimal plans require superpolynomially many conjunctions?](questions/FRL-238/v1/) | Planning | Conjecture |
| [FRL-239](questions/FRL-239/v1/) | [Can ghost-point diffusion maps recover Dirichlet eigenfunctions at a provable rate?](questions/FRL-239/v1/) | Representation learning | Open question |
| [FRL-240](questions/FRL-240/v1/) | [Does predictive regret matching converge when the players update in turn?](questions/FRL-240/v1/) | Optimization | Open question |
| [FRL-241](questions/FRL-241/v1/) | [Does optimistic fictitious play keep total regret bounded in every finite zero-sum game?](questions/FRL-241/v1/) | Learning theory | Open question |
| [FRL-242](questions/FRL-242/v1/) | [Can smooth fictitious play approach exact equilibrium as exploration fades?](questions/FRL-242/v1/) | Learning theory | Open question |
| [FRL-243](questions/FRL-243/v1/) | [Can one test whether every intervention target can matter in the same causal model?](questions/FRL-243/v1/) | Exploration | Open question |
| [FRL-244](questions/FRL-244/v1/) | [Can a memory threshold make robust POMDP planning NP-complete?](questions/FRL-244/v1/) | Partial observability | Open question |
| [FRL-245](questions/FRL-245/v1/) | [Can square-root regret survive forbidden transitions under noisy sensing?](questions/FRL-245/v1/) | Partial observability | Open question |
| [FRL-246](questions/FRL-246/v1/) | [Can cubic preparation suffice to estimate the best return in a new context?](questions/FRL-246/v1/) | Learning theory | Open question |
| [FRL-247](questions/FRL-247/v1/) | [Can a linear MDP learner keep square-root regret with very few feedback batches?](questions/FRL-247/v1/) | Learning theory | Open question |
| [FRL-248](questions/FRL-248/v1/) | [Can log-log query batches estimate a policy’s action values?](questions/FRL-248/v1/) | Learning theory | Open question |
| [FRL-249](questions/FRL-249/v1/) | [Can full-data evaluation match the independent-data rate under adaptive logging?](questions/FRL-249/v1/) | Learning theory | Open question |
| [FRL-250](questions/FRL-250/v1/) | [Can adaptive exploration lower the regret exponent for a controlled diffusion?](questions/FRL-250/v1/) | Exploration | Open question |
| [FRL-251](questions/FRL-251/v1/) | [Can online prediction lose less as the angular gap narrows?](questions/FRL-251/v1/) | Representation learning | Open question |
| [FRL-252](questions/FRL-252/v1/) | [Can past observations give a reliable hint for unknown oscillatory modes?](questions/FRL-252/v1/) | Partial observability | Open question |
| [FRL-253](questions/FRL-253/v1/) | [Can deeper minimax lookahead preserve infinitely many win probabilities?](questions/FRL-253/v1/) | Planning | Open question |
| [FRL-254](questions/FRL-254/v1/) | [Can randomized search attain the priced-leaf certificate bound at every depth?](questions/FRL-254/v1/) | Planning | Open question |
| [FRL-255](questions/FRL-255/v1/) | [Can solved searches teach where to restart Levin tree search?](questions/FRL-255/v1/) | Planning | Open question |
| [FRL-256](questions/FRL-256/v1/) | [Does full-domain MaxMinLCB keep its anytime dueling-regret bound?](questions/FRL-256/v1/) | Exploration | Conjecture |
| [FRL-257](questions/FRL-257/v1/) | [How do more choices affect regret for a person and an assistant learning together?](questions/FRL-257/v1/) | Learning theory | Open question |
| [FRL-258](questions/FRL-258/v1/) | [Can players reach approximate equilibrium while near-best responders keep their policies?](questions/FRL-258/v1/) | Learning theory | Conjecture |
| [FRL-259](questions/FRL-259/v1/) | [How fast does optimistic multiplicative weights first reach low exploitability?](questions/FRL-259/v1/) | Optimization | Open question |
| [FRL-260](questions/FRL-260/v1/) | [Does a one-sided regret prediction keep returning to pure play?](questions/FRL-260/v1/) | Optimization | Conjecture |
| [FRL-261](questions/FRL-261/v1/) | [Does sampled self-play reach one policy at high entropy?](questions/FRL-261/v1/) | Partial observability | Conjecture |
| [FRL-262](questions/FRL-262/v1/) | [Does switching axes with positive probability make a walker revisit every site?](questions/FRL-262/v1/) | Exploration | Conjecture |
| [FRL-263](questions/FRL-263/v1/) | [How fast can a walker discover new sites when it favors familiar edges?](questions/FRL-263/v1/) | Exploration | Open question |
| [FRL-264](questions/FRL-264/v1/) | [Can choosing the less visited of two neighbors speed up grid coverage by an unbounded factor?](questions/FRL-264/v1/) | Exploration | Conjecture |
| [FRL-265](questions/FRL-265/v1/) | [Can a fixed shortcut budget approximate the shortest average round trip?](questions/FRL-265/v1/) | Optimization | Open question |
| [FRL-266](questions/FRL-266/v1/) | [Can agents pool experience at the task-dissimilarity threshold?](questions/FRL-266/v1/) | Exploration | Conjecture |
| [FRL-267](questions/FRL-267/v1/) | [Can sequential bandits learn a shared subspace at the square-root transfer rate?](questions/FRL-267/v1/) | Representation learning | Open question |
| [FRL-268](questions/FRL-268/v1/) | [Must the cost of sharing a policy grow linearly with the horizon?](questions/FRL-268/v1/) | Learning theory | Conjecture |
| [FRL-269](questions/FRL-269/v1/) | [Can a learner efficiently match return distributions without knowing the reward?](questions/FRL-269/v1/) | Imitation learning | Open question |
| [FRL-270](questions/FRL-270/v1/) | [How many outcome queries does fully on-policy language-model fine-tuning need?](questions/FRL-270/v1/) | Optimization | Open question |
| [FRL-271](questions/FRL-271/v2/) | [Do extra bad arms force smaller steps for logarithmic policy-gradient regret?](questions/FRL-271/v2/) | Optimization | Preprint claim |
| [FRL-272](questions/FRL-272/v1/) | [Can entropy-regularized policy identification pay only a quadratic horizon cost?](questions/FRL-272/v1/) | Exploration | Conjecture |
| [FRL-273](questions/FRL-273/v1/) | [Can maximum trajectory entropy be learned at a cubic horizon rate?](questions/FRL-273/v1/) | Exploration | Conjecture |
| [FRL-274](questions/FRL-274/v1/) | [Can visitation entropy be learned with an inverse-linear accuracy cost?](questions/FRL-274/v1/) | Exploration | Conjecture |
| [FRL-275](questions/FRL-275/v1/) | [Can hindsight training stay near optimal when deterministic moves become slightly noisy?](questions/FRL-275/v1/) | Optimization | [Lean submission](solutions/FRL-275/v1/) |
| [FRL-276](questions/FRL-276/v1/) | [Can local visitation imbalances control low-rank successor-measure error?](questions/FRL-276/v1/) | Successor representations | [Lean submission](solutions/FRL-276/v1/) |
| [FRL-277](questions/FRL-277/v1/) | [Must ordinary equivariant learners mislearn sparsely labeled distances?](questions/FRL-277/v1/) | Representation learning | Open question |
| [FRL-278](questions/FRL-278/v1/) | [How well can a reusable skill library approximate the smallest PAC cost bound?](questions/FRL-278/v1/) | Learning theory | Open question |
| [FRL-279](questions/FRL-279/v1/) | [How closely can a planner match the best choice of general options?](questions/FRL-279/v1/) | Planning | Open question |
| [FRL-280](questions/FRL-280/v1/) | [Can efficient multitask RL retain the regret advantage of shared Bellman representations?](questions/FRL-280/v1/) | Representation learning | Open question |
| [FRL-281](questions/FRL-281/v1/) | [Can robust transfer tolerate a value gap that stays fixed as episodes get longer?](questions/FRL-281/v1/) | Learning theory | Conjecture |
| [FRL-282](questions/FRL-282/v1/) | [Can learning a policy robust to small dynamics shifts avoid an extra horizon factor?](questions/FRL-282/v1/) | Learning theory | Conjecture |
| [FRL-283](questions/FRL-283/v1/) | [Can a learner achieve square-root regret with unknown relevant state variables?](questions/FRL-283/v1/) | Exploration | Open question |
| [FRL-284](questions/FRL-284/v1/) | [Can autonomous exploration avoid paying for branching near the discovery threshold?](questions/FRL-284/v1/) | Exploration | Open question |
| [FRL-285](questions/FRL-285/v1/) | [Can one continuing trajectory match simulator sample complexity with unrestricted transitions?](questions/FRL-285/v1/) | Exploration | Open question |
| [FRL-286](questions/FRL-286/v1/) | [How many moves are necessary to estimate every local reward?](questions/FRL-286/v1/) | Exploration | Open question |
| [FRL-287](questions/FRL-287/v1/) | [Can stationary transitions give log-free minimax episodic regret?](questions/FRL-287/v1/) | Learning theory | Open question |
| [FRL-288](questions/FRL-288/v1/) | [Can a linear MDP learner avoid a horizon penalty in polynomial time?](questions/FRL-288/v1/) | Learning theory | Open question |
| [FRL-289](questions/FRL-289/v1/) | [Can a learner match the exact average-reward sample rate without knowing the bias span?](questions/FRL-289/v1/) | Learning theory | Open question |
| [FRL-290](questions/FRL-290/v1/) | [Can average-reward learning avoid an extra state factor in early regret?](questions/FRL-290/v1/) | Learning theory | Conjecture |
| [FRL-291](questions/FRL-291/v1/) | [Can average-reward learning attain the optimal sample rate with linear memory?](questions/FRL-291/v1/) | Learning theory | Open question |
| [FRL-292](questions/FRL-292/v1/) | [Can a learner with only episode totals match the known-dynamics regret guarantee?](questions/FRL-292/v1/) | Learning theory | Open question |
| [FRL-293](questions/FRL-293/v1/) | [Can block policy updates learn from one loss per episode with high probability?](questions/FRL-293/v1/) | Learning theory | Open question |
| [FRL-294](questions/FRL-294/v1/) | [Can adversarial imitation reuse every past policy and still have vanishing regret?](questions/FRL-294/v1/) | Imitation learning | Open question |
| [FRL-295](questions/FRL-295/v2/) | [Can linear coverage inequalities characterize safety under KL-regularized planning?](questions/FRL-295/v2/) | Learning theory | Preprint claim |
| [FRL-296](questions/FRL-296/v1/) | [Is exact volumetric Borda policy selection NP-hard?](questions/FRL-296/v1/) | Planning | Conjecture |
| [FRL-297](questions/FRL-297/v1/) | [Can weaker preference transitivity keep the cost of replicable duels quadratic?](questions/FRL-297/v1/) | Learning theory | Open question |
| [FRL-298](questions/FRL-298/v1/) | [Can a fixed critic budget keep policy mirror descent stable?](questions/FRL-298/v1/) | Optimization | Open question |
| [FRL-299](questions/FRL-299/v1/) | [Can shared controller weights learn at an inverse-linear rate?](questions/FRL-299/v1/) | Optimization | Conjecture |
| [FRL-300](questions/FRL-300/v1/) | [Can momentum achieve a clean inverse-square learning curve?](questions/FRL-300/v1/) | Optimization | Open question |
| [FRL-301](questions/FRL-301/v1/) | [Which bisimilarity distances stay continuous when the transition graph is fixed?](questions/FRL-301/v1/) | Markov chains | Open question |
| [FRL-302](questions/FRL-302/v1/) | [At which beliefs can a finite-block forgetting bound vanish?](questions/FRL-302/v1/) | Partial observability | [Lean submission](solutions/FRL-302/v1/) |
| [FRL-303](questions/FRL-303/v1/) | [Can a fixed ensemble track near-linear beliefs for arbitrarily long horizons?](questions/FRL-303/v1/) | Partial observability | Open question |
| [FRL-304](questions/FRL-304/v1/) | [What is the sharp error in estimating weak hidden temporal dependence?](questions/FRL-304/v1/) | Partial observability | Open question |
| [FRL-305](questions/FRL-305/v1/) | [Can two latent product mixtures be compared deterministically in polynomial time?](questions/FRL-305/v1/) | Learning theory | Open question |
| [FRL-306](questions/FRL-306/v1/) | [How large is the statistical capacity of A* search performance?](questions/FRL-306/v1/) | Planning | Open question |
| [FRL-307](questions/FRL-307/v1/) | [Can each wrong distance hint add only a constant to goal-search travel?](questions/FRL-307/v1/) | Planning | Conjecture |
| [FRL-308](questions/FRL-308/v1/) | [Can a walker find the nth smallest heap key with linear travel?](questions/FRL-308/v1/) | Exploration | Open question |
| [FRL-309](questions/FRL-309/v1/) | [What is the best randomized guarantee for exploring a weighted cycle?](questions/FRL-309/v1/) | Exploration | Open question |
| [FRL-310](questions/FRL-310/v1/) | [Can a fixed sequence cover every edge of a dense port-symmetric graph in quartic time?](questions/FRL-310/v1/) | Exploration | Open question |
| [FRL-311](questions/FRL-311/v1/) | [Can a one-pass learner identify the best arm at the instance-sensitive sample rate?](questions/FRL-311/v1/) | Exploration | Open question |
| [FRL-312](questions/FRL-312/v1/) | [Can a one-pass bandit keep just one past arm and attain optimal expected regret?](questions/FRL-312/v1/) | Exploration | Open question |
| [FRL-313](questions/FRL-313/v1/) | [Can a learner eliminate a few actions with optimal cumulative regret?](questions/FRL-313/v1/) | Exploration | Conjecture |
| [FRL-314](questions/FRL-314/v1/) | [Can adaptive sampling universally beat equal allocation with three or more Bernoulli arms?](questions/FRL-314/v1/) | Exploration | [Lean submission](solutions/FRL-314/v1/) |
| [FRL-315](questions/FRL-315/v1/) | [Can a fixed-budget best-arm learner match its optimal rate uniformly across instances?](questions/FRL-315/v1/) | Exploration | Open question |
| [FRL-316](questions/FRL-316/v2/) | [Does the original LUCB1 stopping time have an exponential tail?](questions/FRL-316/v2/) | Exploration | [Lean submission](solutions/FRL-316/v1/) |
| [FRL-317](questions/FRL-317/v1/) | [Can comparing ordinary sample means match the local optimal error exponent?](questions/FRL-317/v1/) | Exploration | [Lean submission](solutions/FRL-317/v1/) |
| [FRL-318](questions/FRL-318/v1/) | [What is the exact regret-tail exponent for bounded nonparametric bandits?](questions/FRL-318/v1/) | Learning theory | [Lean submission](solutions/FRL-318/v1/) |
| [FRL-319](questions/FRL-319/v1/) | [Does nested UCB keep logarithmic regret with three or more hidden arm types?](questions/FRL-319/v1/) | Exploration | [Lean submission](solutions/FRL-319/v1/) |
| [FRL-320](questions/FRL-320/v1/) | [Does full-count Maillard sampling attain optimal regret for exponential rewards?](questions/FRL-320/v1/) | Exploration | [Lean submission](solutions/FRL-320/v1/) |
| [FRL-321](questions/FRL-321/v2/) | [Can clipped Gaussian Thompson sampling attain both optimal regret rates?](questions/FRL-321/v2/) | Exploration | [Lean submission](solutions/FRL-321/v1/) |
| [FRL-322](questions/FRL-322/v1/) | [Can feedback graphs give small-loss regret bounds with high probability?](questions/FRL-322/v1/) | Exploration | Open question |
| [FRL-323](questions/FRL-323/v1/) | [Can Tsallis-INF exploit a persistent gap in cumulative losses?](questions/FRL-323/v1/) | Exploration | Open question |
| [FRL-324](questions/FRL-324/v1/) | [Can bandits with switching costs retain the optimal stochastic gap dependence?](questions/FRL-324/v1/) | Exploration | Open question |
| [FRL-325](questions/FRL-325/v1/) | [Can immediate signals neutralize reward delay while the best arm changes?](questions/FRL-325/v1/) | Learning theory | Conjecture |
| [FRL-326](questions/FRL-326/v1/) | [Can a classification oracle exploit small losses in contextual bandits?](questions/FRL-326/v1/) | Learning theory | Open question |
| [FRL-327](questions/FRL-327/v1/) | [Can a value oracle keep square-root regret against adaptive contextual losses?](questions/FRL-327/v1/) | Learning theory | Open question |
| [FRL-328](questions/FRL-328/v1/) | [Can a contextual bandit exploit noise variance revealed after choosing?](questions/FRL-328/v1/) | Learning theory | Open question |
| [FRL-329](questions/FRL-329/v1/) | [Which action-set geometries allow Thompson sampling to explore efficiently?](questions/FRL-329/v1/) | Exploration | Open question |
| [FRL-330](questions/FRL-330/v1/) | [How does minimax regret depend on the number of structured arms?](questions/FRL-330/v1/) | Exploration | [Lean submission](solutions/FRL-330/v1/) |
| [FRL-331](questions/FRL-331/v1/) | [Can ordinary posterior sampling attain minimax Bayesian regret from the first episode?](questions/FRL-331/v1/) | Exploration | Open question |
| [FRL-332](questions/FRL-332/v1/) | [Can linear-memory episodic learning attain optimal regret from the first episode?](questions/FRL-332/v1/) | Exploration | Open question |
| [FRL-333](questions/FRL-333/v1/) | [Can linear-memory continuing learning attain optimal discounted regret from the first step?](questions/FRL-333/v1/) | Exploration | Open question |
| [FRL-334](questions/FRL-334/v1/) | [Can exploring the most uncertain trajectory match deliberate coverage?](questions/FRL-334/v1/) | Exploration | Open question |
| [FRL-335](questions/FRL-335/v1/) | [Does the finite-horizon Gittins rule attain the exact logarithmic regret?](questions/FRL-335/v1/) | Exploration | [Lean submission](solutions/FRL-335/v1/) |
| [FRL-336](questions/FRL-336/v1/) | [Can two possible reward means attain the worst Gaussian bandit risk?](questions/FRL-336/v1/) | Exploration | Conjecture |
| [FRL-337](questions/FRL-337/v1/) | [Does ordinary Thompson sampling split identical Bernoulli arms randomly in the limit?](questions/FRL-337/v1/) | Exploration | Open question |
| [FRL-338](questions/FRL-338/v1/) | [Can Thompson-style sampling achieve all three regret criteria for exponential-family bandits?](questions/FRL-338/v1/) | Exploration | Open question |
| [FRL-339](questions/FRL-339/v1/) | [Can a regret-optimal bandit commit at the sharper logarithmic rate?](questions/FRL-339/v1/) | Exploration | Open question |
| [FRL-340](questions/FRL-340/v1/) | [Can bandits attain the arm-dependent regret–allocation frontier without logarithms?](questions/FRL-340/v1/) | Learning theory | Open question |
| [FRL-341](questions/FRL-341/v1/) | [What is the leading coverage error of symmetric inference after UCB?](questions/FRL-341/v1/) | Learning theory | Open question |
| [FRL-342](questions/FRL-342/v1/) | [Can a posterior test learn the most efficient exploration policy?](questions/FRL-342/v1/) | Exploration | Open question |
| [FRL-343](questions/FRL-343/v1/) | [Does exact Thompson sampling attain logarithmic regret with discrete partial feedback?](questions/FRL-343/v1/) | Exploration | Conjecture |
| [FRL-344](questions/FRL-344/v1/) | [Can independent symmetric noise reproduce two-arm Tsallis exploration?](questions/FRL-344/v1/) | Exploration | [Lean submission](solutions/FRL-344/v1/) |
| [FRL-345](questions/FRL-345/v1/) | [Can Tsallis-INF tolerate a fixed fraction of corrupted losses?](questions/FRL-345/v1/) | Exploration | Open question |
| [FRL-346](questions/FRL-346/v1/) | [Does an oblivious adversary force optimal-order regret in bandits with expert advice?](questions/FRL-346/v1/) | Learning theory | Conjecture |
| [FRL-347](questions/FRL-347/v1/) | [Can deterministic Top Two explore every arm quickly enough without forced exploration?](questions/FRL-347/v1/) | Exploration | [Lean submission](solutions/FRL-347/v1/) |
| [FRL-348](questions/FRL-348/v1/) | [Can one fixed-budget learner attain the best error exponent on every thresholding instance?](questions/FRL-348/v1/) | Exploration | [Lean submission](solutions/FRL-348/v2/) |
| [FRL-349](questions/FRL-349/v1/) | [Does uniform top-two sampling attain at least half the optimal best-set rate?](questions/FRL-349/v1/) | Exploration | Conjecture |
| [FRL-350](questions/FRL-350/v1/) | [Can information-directed top-two sampling attain the optimal best-set sample rate?](questions/FRL-350/v1/) | Exploration | Open question |
| [FRL-351](questions/FRL-351/v1/) | [Can private quantile best-arm identification avoid linear privacy cost in the number of arms?](questions/FRL-351/v1/) | Exploration | Open question |
| [FRL-352](questions/FRL-352/v1/) | [Can Bernoulli combinatorial exploration efficiently compute its information bottleneck?](questions/FRL-352/v1/) | Exploration | Open question |
| [FRL-353](questions/FRL-353/v1/) | [Can projection-free linear exploration stop at the optimal fixed-confidence sample rate?](questions/FRL-353/v1/) | Exploration | Open question |
| [FRL-354](questions/FRL-354/v1/) | [Can tempered feasibility testing remove its extra dimension penalty?](questions/FRL-354/v1/) | Exploration | Open question |
| [FRL-355](questions/FRL-355/v1/) | [Can costly bandit exploration adapt to the individual reward gaps?](questions/FRL-355/v1/) | Exploration | Open question |
| [FRL-356](questions/FRL-356/v1/) | [Can a sampling-based semi-bandit exploit correlations in the reward noise?](questions/FRL-356/v1/) | Exploration | Open question |
| [FRL-357](questions/FRL-357/v1/) | [Can single-seed Thompson sampling remove its remaining subset-size penalty?](questions/FRL-357/v1/) | Exploration | Open question |
| [FRL-358](questions/FRL-358/v1/) | [Can a shortest-walk bandit avoid the extra square-root walk-length factor?](questions/FRL-358/v1/) | Exploration | Open question |
| [FRL-359](questions/FRL-359/v1/) | [Can a bandit attain square-root approximation regret on general matroids?](questions/FRL-359/v1/) | Learning theory | Open question |
| [FRL-360](questions/FRL-360/v1/) | [Can a multiple-play bandit control realized swap regret efficiently?](questions/FRL-360/v1/) | Learning theory | Open question |
| [FRL-361](questions/FRL-361/v1/) | [Can an ensemble of random signs sustain structured exploration?](questions/FRL-361/v1/) | Exploration | Conjecture |
| [FRL-362](questions/FRL-362/v1/) | [When can greedy learning succeed with infinitely many possible reward models?](questions/FRL-362/v1/) | Exploration | Open question |
| [FRL-363](questions/FRL-363/v1/) | [Can linear bandits retain both regret rates when several arms tie for best?](questions/FRL-363/v1/) | Exploration | Open question |
| [FRL-364](questions/FRL-364/v1/) | [Can adaptive sampling inflate Matérn confidence intervals at a fixed point?](questions/FRL-364/v1/) | Learning theory | Open question |
| [FRL-365](questions/FRL-365/v1/) | [Can ordinary Gaussian-process UCB match minimax regret under noise?](questions/FRL-365/v1/) | Exploration | Open question |
| [FRL-366](questions/FRL-366/v1/) | [Can smooth kernel bandits adapt to instance difficulty at the minimax rate?](questions/FRL-366/v1/) | Exploration | Open question |
| [FRL-367](questions/FRL-367/v1/) | [Can geometric limits on reward drift make a bandit learn faster?](questions/FRL-367/v1/) | Learning theory | Open question |
| [FRL-368](questions/FRL-368/v1/) | [Can a bandit with noisy drifting rewards attain a logarithm-free minimax rate?](questions/FRL-368/v1/) | Learning theory | Open question |
| [FRL-369](questions/FRL-369/v1/) | [What is the sharp regret exponent when all arm rewards rise with diminishing increments?](questions/FRL-369/v1/) | Learning theory | Open question |
| [FRL-370](questions/FRL-370/v1/) | [Can a continuous-action bandit pay for reward corruption additively?](questions/FRL-370/v1/) | Exploration | Open question |
| [FRL-371](questions/FRL-371/v1/) | [How many noisy queries locate just some of the change points?](questions/FRL-371/v1/) | Exploration | Open question |
| [FRL-372](questions/FRL-372/v1/) | [Can exact Thompson sampling attain near-square-root regret for changing convex losses on an interval?](questions/FRL-372/v1/) | Exploration | Open question |
| [FRL-373](questions/FRL-373/v1/) | [Can Thompson sampling retain its dimension dependence for nonmonotone convex ridge losses?](questions/FRL-373/v1/) | Exploration | Open question |
| [FRL-374](questions/FRL-374/v1/) | [Can a one-phase knapsack bandit attain logarithmic regret?](questions/FRL-374/v1/) | Exploration | Conjecture |
| [FRL-375](questions/FRL-375/v1/) | [Can a sleeping bandit attain logarithm-free minimax regret for each arm?](questions/FRL-375/v1/) | Learning theory | Open question |
| [FRL-376](questions/FRL-376/v1/) | [Can a learner ration reward queries without knowing reward sparsity?](questions/FRL-376/v1/) | Learning theory | Open question |
| [FRL-377](questions/FRL-377/v1/) | [Does a single belief threshold always suffice for a collapsing bandit?](questions/FRL-377/v1/) | Partial observability | Conjecture |
| [FRL-378](questions/FRL-378/v1/) | [Can restless bandit planning use a horizon independent of the number of different arms?](questions/FRL-378/v1/) | Planning | Conjecture |
| [FRL-379](questions/FRL-379/v1/) | [How does the full target distribution determine the cost of unknown logging?](questions/FRL-379/v1/) | Learning theory | Open question |
| [FRL-380](questions/FRL-380/v1/) | [Can bandit policy evaluation adapt to an unknown minimum logging probability?](questions/FRL-380/v1/) | Learning theory | Open question |
| [FRL-381](questions/FRL-381/v1/) | [How large is the gap between information-optimal and relaxed policy evaluation?](questions/FRL-381/v1/) | Exploration | Open question |
| [FRL-382](questions/FRL-382/v1/) | [Can shared policy evaluation save two powers of the horizon?](questions/FRL-382/v1/) | Learning theory | Conjecture |
| [FRL-383](questions/FRL-383/v1/) | [Can offline evaluation of goal-reaching policies attain the sharper variance rate?](questions/FRL-383/v1/) | Learning theory | Open question |
| [FRL-384](questions/FRL-384/v1/) | [Can a continuing learner attain both exact logarithmic and minimax regret?](questions/FRL-384/v1/) | Exploration | Open question |
| [FRL-385](questions/FRL-385/v1/) | [Can conservative continuing learners use only the ordinary diameter?](questions/FRL-385/v1/) | Exploration | Open question |
| [FRL-386](questions/FRL-386/v1/) | [Can a tabular learner track a changing policy at the optimal state-count rate?](questions/FRL-386/v1/) | Learning theory | Open question |
| [FRL-387](questions/FRL-387/v1/) | [Can goal-reaching regret depend only on the optimal policy's return scale?](questions/FRL-387/v1/) | Exploration | [Lean submission](solutions/FRL-387/v1/) |
| [FRL-388](questions/FRL-388/v1/) | [Can online goal-reaching learn with polylogarithmic planning effort?](questions/FRL-388/v1/) | Planning | Open question |
| [FRL-389](questions/FRL-389/v1/) | [Can online reinforcement learning avoid a linear horizon penalty for model misspecification?](questions/FRL-389/v1/) | Learning theory | Conjecture |
| [FRL-390](questions/FRL-390/v1/) | [Can every deployed policy meet a horizon-free learning rate?](questions/FRL-390/v1/) | Exploration | Open question |
| [FRL-391](questions/FRL-391/v1/) | [Can discounted reinforcement learning attain its optimal sample rate with linear memory?](questions/FRL-391/v1/) | Learning theory | Open question |
| [FRL-392](questions/FRL-392/v1/) | [Can a Gaussian approximate convex-set probabilities of the last Q-learning iterate?](questions/FRL-392/v1/) | Optimization | Open question |
| [FRL-393](questions/FRL-393/v1/) | [Can one-entry average-reward Q-learning retain an inverse-linear residual rate?](questions/FRL-393/v1/) | Optimization | Open question |
| [FRL-394](questions/FRL-394/v1/) | [Can every fixed emphasis decay still permit unstable average-reward TD?](questions/FRL-394/v1/) | Learning theory | [Lean submission](solutions/FRL-394/v1/) |
| [FRL-395](questions/FRL-395/v1/) | [Can Monte Carlo control learn when starting states become arbitrarily rare?](questions/FRL-395/v1/) | Optimization | Conjecture |
| [FRL-396](questions/FRL-396/v1/) | [Can Peng’s Q-learning keep its guarantee when the behavior policy updates slowly?](questions/FRL-396/v1/) | Optimization | Conjecture |
| [FRL-397](questions/FRL-397/v1/) | [Can one-step Q-learning converge under a nonlinear average-risk objective?](questions/FRL-397/v1/) | Optimization | Open question |
| [FRL-398](questions/FRL-398/v1/) | [How far ahead must a planner look to guarantee Blackwell optimality?](questions/FRL-398/v1/) | Planning | Open question |
| [FRL-399](questions/FRL-399/v1/) | [Is inverse-linear greedy-policy loss unavoidable in average-reward planning?](questions/FRL-399/v1/) | Planning | [Lean submission](solutions/FRL-399/v1/) |
| [FRL-400](questions/FRL-400/v1/) | [Can Howard policy iteration obey a golden-ratio iteration bound?](questions/FRL-400/v1/) | Planning | Conjecture |
| [FRL-401](questions/FRL-401/v1/) | [Can graph preprocessing guarantee subexponential value iteration in MDPs?](questions/FRL-401/v1/) | Planning | Open question |
| [FRL-402](questions/FRL-402/v1/) | [Is the fourth-power horizon cost of local policy planning necessary?](questions/FRL-402/v1/) | Planning | Open question |
| [FRL-403](questions/FRL-403/v1/) | [Can stabilization attain the sharp sample bound in controllability depth?](questions/FRL-403/v1/) | Learning theory | Open question |
| [FRL-404](questions/FRL-404/v1/) | [Must one-input LQR incur quadratic early regret in the state dimension?](questions/FRL-404/v1/) | Exploration | Open question |
| [FRL-405](questions/FRL-405/v1/) | [Does logarithmic control regret need a quadratic dimension factor when the state matrix is known?](questions/FRL-405/v1/) | Learning theory | Conjecture |
| [FRL-406](questions/FRL-406/v1/) | [Does a diagonally dominant network have a unique equilibrium of local feedback gains?](questions/FRL-406/v1/) | Optimization | Conjecture |
| [FRL-407](questions/FRL-407/v1/) | [Can a continuing learner keep square-root regret when delayed rewards are fully anonymous?](questions/FRL-407/v1/) | Learning theory | Open question |
| [FRL-408](questions/FRL-408/v1/) | [Can a learner handle slow hidden reward dynamics with only square-root stability cost?](questions/FRL-408/v1/) | Partial observability | Open question |
| [FRL-409](questions/FRL-409/v1/) | [How much can seeing inputs one at a time increase failed rounds?](questions/FRL-409/v1/) | Learning theory | Open question |
| [FRL-410](questions/FRL-410/v1/) | [How many mistakes are unavoidable with fallible experts and correctness-only feedback?](questions/FRL-410/v1/) | Learning theory | [Lean submission](solutions/FRL-410/v1/) |
| [FRL-411](questions/FRL-411/v1/) | [Which regret exponents can finite games have under Rustichini’s benchmark?](questions/FRL-411/v1/) | Learning theory | Conjecture |
| [FRL-412](questions/FRL-412/v1/) | [Can cross-learning attain the same graph-dependent rate when contexts return?](questions/FRL-412/v1/) | Exploration | Open question |
| [FRL-413](questions/FRL-413/v1/) | [Can a surrogate-loss oracle match the statistical margin-regret rate?](questions/FRL-413/v1/) | Learning theory | Open question |
| [FRL-414](questions/FRL-414/v1/) | [Can a memoryless policy stay unbeaten across long goal deadlines?](questions/FRL-414/v1/) | Planning | Open question |
| [FRL-415](questions/FRL-415/v1/) | [Can a clock and finitely many memory states solve the Big Shift?](questions/FRL-415/v1/) | Planning | Open question |
| [FRL-416](questions/FRL-416/v1/) | [Can good-for-MDP Büchi automata be minimized in polynomial space?](questions/FRL-416/v1/) | Planning | Open question |
| [FRL-417](questions/FRL-417/v1/) | [How hard is testing local identifiability of a hidden Markov model?](questions/FRL-417/v1/) | Partial observability | Open question |
| [FRL-418](questions/FRL-418/v1/) | [Can a robust POMDP planner decide whether discounted entropic value exceeds a threshold?](questions/FRL-418/v1/) | Planning | Open question |
| [FRL-419](questions/FRL-419/v1/) | [Can robust planning with hidden states and changing transitions use polynomial space?](questions/FRL-419/v1/) | Partial observability | Open question |
| [FRL-420](questions/FRL-420/v1/) | [Can a planner decide almost-sure reachability under two-sided hidden-state control?](questions/FRL-420/v1/) | Partial observability | Open question |
| [FRL-421](questions/FRL-421/v1/) | [Can a walker find an unknown goal in time linear in the nearby edges?](questions/FRL-421/v1/) | Exploration | Open question |
| [FRL-422](questions/FRL-422/v1/) | [Can bounded passage-cut size make uncertain navigation constant-competitive?](questions/FRL-422/v1/) | Planning | Conjecture |
| [FRL-423](questions/FRL-423/v1/) | [Can hidden blocks in weighted outerplanar maps add only a logarithmic travel factor?](questions/FRL-423/v1/) | Planning | Open question |
| [FRL-424](questions/FRL-424/v1/) | [Can a deterministic agent always match the exact lower bound for chasing small sets?](questions/FRL-424/v1/) | Planning | Conjecture |
| [FRL-425](questions/FRL-425/v1/) | [Can one spectral gap certify all transition frequencies without a mixing assumption?](questions/FRL-425/v1/) | Markov chains | Open question |
| [FRL-426](questions/FRL-426/v1/) | [Can ordinary Laplace smoothing predict the next state at the optimal rate?](questions/FRL-426/v1/) | Markov chains | Open question |
| [FRL-427](questions/FRL-427/v1/) | [How large is next-state prediction error when the chain has too many states?](questions/FRL-427/v1/) | Markov chains | Conjecture |
| [FRL-428](questions/FRL-428/v1/) | [Can a Gaussian bandit rank arms independently and attain all three regret guarantees?](questions/FRL-428/v1/) | Exploration | [Lean submission](solutions/FRL-428/v1/) |
| [FRL-429](questions/FRL-429/v1/) | [Can adversarially robust bandits attain the exact stochastic small-gap regret constant?](questions/FRL-429/v1/) | Exploration | [Lean submission](solutions/FRL-429/v1/) |
| [FRL-430](questions/FRL-430/v1/) | [Can a bandit attain the exact logarithmic regret with only a kurtosis bound?](questions/FRL-430/v1/) | Exploration | [Lean submission](solutions/FRL-430/v1/) |
| [FRL-431](questions/FRL-431/v1/) | [Does minimax-optimal Sequential Halving retain its instance-dependent error rate?](questions/FRL-431/v1/) | Exploration | [Lean submission](solutions/FRL-431/v1/) |
| [FRL-432](questions/FRL-432/v1/) | [Can many tied best arms give logarithm-free minimax regret?](questions/FRL-432/v1/) | Exploration | [Lean submission](solutions/FRL-432/v1/) |
| [FRL-433](questions/FRL-433/v1/) | [Can a learner handle changing transition steps without enumerating every block policy?](questions/FRL-433/v1/) | Exploration | Open question |
| [FRL-434](questions/FRL-434/v1/) | [Can rewardless exploration adapt to an unknown decision gap?](questions/FRL-434/v1/) | Exploration | Open question |
| [FRL-435](questions/FRL-435/v1/) | [Can a goal-conditioned hierarchy attain the proposed episode rate?](questions/FRL-435/v1/) | Learning theory | Open question |
| [FRL-436](questions/FRL-436/v1/) | [Can single-goal contrastive RL reach a goal after polynomially many steps?](questions/FRL-436/v1/) | Exploration | Open question |
| [FRL-437](questions/FRL-437/v1/) | [How quickly does cross-entropy TD approach zero successor probabilities?](questions/FRL-437/v1/) | Successor representations | [Lean submission](solutions/FRL-437/v1/) |
| [FRL-438](questions/FRL-438/v1/) | [Does the threshold-aware distributional Bellman operator converge globally?](questions/FRL-438/v1/) | Learning theory | Open question |
| [FRL-439](questions/FRL-439/v1/) | [What is the sharp sample cost of n-step temporal-difference prediction?](questions/FRL-439/v1/) | Learning theory | Open question |
| [FRL-440](questions/FRL-440/v1/) | [Can naive Q-learning converge with long traces and persistent exploration?](questions/FRL-440/v1/) | Optimization | [Lean submission](solutions/FRL-440/v1/) |
| [FRL-441](questions/FRL-441/v1/) | [Which discounts and trace lengths make clipped trajectory products converge?](questions/FRL-441/v1/) | Optimization | Open question |
| [FRL-442](questions/FRL-442/v1/) | [Can sampled Retrace converge without commuting transition operators?](questions/FRL-442/v1/) | Optimization | [Lean submission](solutions/FRL-442/v1/) |
| [FRL-443](questions/FRL-443/v1/) | [Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?](questions/FRL-443/v1/) | Optimization | [Lean submission](solutions/FRL-443/v1/) |
| [FRL-444](questions/FRL-444/v1/) | [Can stochastic PPO with reverse KL retain its high-probability learning rate?](questions/FRL-444/v1/) | Optimization | Open question |
| [FRL-445](questions/FRL-445/v1/) | [Can a single-trajectory actor-critic learn at the inverse-linear policy update rate?](questions/FRL-445/v1/) | Optimization | Open question |
| [FRL-446](questions/FRL-446/v1/) | [Can log-barrier policy gradient retain its regret bound without a known horizon?](questions/FRL-446/v1/) | Exploration | Open question |
| [FRL-447](questions/FRL-447/v1/) | [Does Monte Carlo policy iteration with a fixed learning rate settle into a stationary law?](questions/FRL-447/v1/) | Optimization | Open question |
| [FRL-448](questions/FRL-448/v1/) | [Can slight changes in transition probabilities leave goal-reaching policy iteration superpolynomially slow?](questions/FRL-448/v1/) | Planning | Open question |
| [FRL-449](questions/FRL-449/v1/) | [Is the state cost of planning through binary decisions optimal?](questions/FRL-449/v1/) | Planning | Open question |
| [FRL-450](questions/FRL-450/v1/) | [Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?](questions/FRL-450/v1/) | Exploration | [Lean submission](solutions/FRL-450/v1/) |
| [FRL-451](questions/FRL-451/v1/) | [Which hidden transition probabilities can optimal observation-goal policies reveal?](questions/FRL-451/v1/) | Partial observability | Open question |
| [FRL-452](questions/FRL-452/v1/) | [How many eigenoptions suffice to cover every state with termination sets?](questions/FRL-452/v1/) | Successor representations | [Lean submission](solutions/FRL-452/v1/) |
| [FRL-453](questions/FRL-453/v1/) | [Does finite-candidate TD InfoNCE fitting recover the true successor measure?](questions/FRL-453/v1/) | Successor representations | [Lean submission](solutions/FRL-453/v1/) |
| [FRL-454](questions/FRL-454/v1/) | [Do TD-learned features converge to the leading transition subspace?](questions/FRL-454/v1/) | Representation learning | [Lean submission](solutions/FRL-454/v1/) |
| [FRL-455](questions/FRL-455/v1/) | [Can harmonic stochastic approximation match the iterated-logarithm rate?](questions/FRL-455/v1/) | Learning theory | [Lean submission](solutions/FRL-455/v1/) |
| [FRL-456](questions/FRL-456/v1/) | [Can unrestricted Bellman queries beat the inverse-linear error rate?](questions/FRL-456/v1/) | Planning | [Lean submission](solutions/FRL-456/v1/) |
| [FRL-457](questions/FRL-457/v1/) | [Can multichain value iteration attain inverse-linear policy loss at every budget?](questions/FRL-457/v1/) | Planning | Open question |
| [FRL-458](questions/FRL-458/v1/) | [Can gain-dropping time replace transient time in average-reward sample complexity?](questions/FRL-458/v1/) | Learning theory | Open question |
| [FRL-459](questions/FRL-459/v1/) | [Can a continuing average-reward learner attain minimax regret with linear memory?](questions/FRL-459/v1/) | Learning theory | Open question |
| [FRL-460](questions/FRL-460/v1/) | [Can downstream-dependent policy updates attain minimax regret with full reward feedback?](questions/FRL-460/v1/) | Learning theory | Open question |
| [FRL-461](questions/FRL-461/v1/) | [Can minimax linear evaluation match its risk bound beyond kernel classes?](questions/FRL-461/v1/) | Learning theory | Conjecture |
| [FRL-462](questions/FRL-462/v1/) | [Can optimal policy value be estimated with sublinear data and polynomial accuracy cost?](questions/FRL-462/v1/) | Learning theory | Open question |
| [FRL-463](questions/FRL-463/v1/) | [Can discounted recursive entropic value learning avoid the extra horizon factor?](questions/FRL-463/v1/) | Learning theory | Open question |
| [FRL-464](questions/FRL-464/v1/) | [Can online learning with recursive optimized certainty equivalents achieve square-root state dependence?](questions/FRL-464/v1/) | Learning theory | Open question |
| [FRL-465](questions/FRL-465/v1/) | [Does one belief threshold always suffice for noisy route exploration?](questions/FRL-465/v1/) | Partial observability | Conjecture |
| [FRL-466](questions/FRL-466/v1/) | [When is the approachability error-exponent bound tight?](questions/FRL-466/v1/) | Exploration | Open question |
| [FRL-467](questions/FRL-467/v1/) | [Can dueling posterior sampling achieve square-root regret at finite times?](questions/FRL-467/v1/) | Learning theory | Open question |
| [FRL-468](questions/FRL-468/v1/) | [Can KL-UCB-Switch violate the usual finite-time UCB regret bound?](questions/FRL-468/v1/) | Exploration | [Lean submission](solutions/FRL-468/v1/) |
| [FRL-469](questions/FRL-469/v1/) | [What are the remaining critical Wald limits under variance-aware UCB?](questions/FRL-469/v1/) | Learning theory | Open question |
| [FRL-470](questions/FRL-470/v1/) | [Can random historical bandit data yield a sharp exploration lower bound?](questions/FRL-470/v1/) | Exploration | Open question |
| [FRL-471](questions/FRL-471/v1/) | [Can immediate multitask Thompson sampling updates retain the regret rate?](questions/FRL-471/v1/) | Exploration | Conjecture |
| [FRL-472](questions/FRL-472/v1/) | [Does two-player bandit coordination require a square-root logarithm?](questions/FRL-472/v1/) | Learning theory | Conjecture |
| [FRL-473](questions/FRL-473/v1/) | [Does randomized selfish KL-UCB achieve logarithmic regret with multiple players?](questions/FRL-473/v1/) | Exploration | Conjecture |
| [FRL-474](questions/FRL-474/v1/) | [Can reward-only adversarial multiplayer bandits improve the player-count exponent?](questions/FRL-474/v1/) | Learning theory | Open question |
| [FRL-475](questions/FRL-475/v1/) | [Can reward-only multiplayer bandits adapt to stochastic and adversarial rewards?](questions/FRL-475/v1/) | Learning theory | Open question |
| [FRL-476](questions/FRL-476/v1/) | [Can a delayed-feedback bandit learn with only a few tracking slots?](questions/FRL-476/v1/) | Exploration | [Lean submission](solutions/FRL-476/v1/) |
| [FRL-477](questions/FRL-477/v1/) | [Can an adaptive bandit-feedback adversary multiply realizable mistakes by the label count?](questions/FRL-477/v1/) | Learning theory | Open question |
| [FRL-478](questions/FRL-478/v1/) | [Can randomization halve worst-case expert mistakes to within a square-root error?](questions/FRL-478/v1/) | Learning theory | [Lean submission](solutions/FRL-478/v1/) |
| [FRL-479](questions/FRL-479/v1/) | [Can weak consistency queries make transductive prediction efficient in the VC dimension?](questions/FRL-479/v1/) | Learning theory | Open question |
| [FRL-480](questions/FRL-480/v1/) | [Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?](questions/FRL-480/v1/) | Learning theory | [Lean submission](solutions/FRL-480/v1/) |
| [FRL-481](questions/FRL-481/v1/) | [How does replay change the data and update costs of rescaled Q-learning?](questions/FRL-481/v1/) | Learning theory | Open question |
| [FRL-482](questions/FRL-482/v1/) | [Can state-only logs separate trace and reset learning exponentially?](questions/FRL-482/v1/) | Learning theory | Open question |
| [FRL-483](questions/FRL-483/v1/) | [Can reward-agnostic hybrid RL eliminate its sample burn-in?](questions/FRL-483/v1/) | Exploration | Open question |
| [FRL-484](questions/FRL-484/v1/) | [Does the Bayesian regret game have a value for Dirichlet-product priors?](questions/FRL-484/v1/) | Learning theory | [Lean submission](solutions/FRL-484/v1/) |
| [FRL-485](questions/FRL-485/v1/) | [Is the excess cost bound for robust linear control sharp?](questions/FRL-485/v1/) | Learning theory | Conjecture |
| [FRL-486](questions/FRL-486/v1/) | [Can learning across visible mixtures of environments match the regret lower bound?](questions/FRL-486/v1/) | Learning theory | Open question |
| [FRL-487](questions/FRL-487/v1/) | [Can adaptive example ordering save arbitrarily many binary mistakes?](questions/FRL-487/v1/) | Learning theory | Open question |
| [FRL-488](questions/FRL-488/v1/) | [Can clique size bound mistakes when the learner picks the next vertex?](questions/FRL-488/v1/) | Learning theory | Conjecture |
| [FRL-489](questions/FRL-489/v1/) | [Can self-directed apple tasting remove the logarithmic mistake penalty?](questions/FRL-489/v1/) | Learning theory | Open question |
| [FRL-490](questions/FRL-490/v1/) | [Can optimal multi-source learning use only polylogarithmically many sampling rounds?](questions/FRL-490/v1/) | Learning theory | Open question |
| [FRL-491](questions/FRL-491/v1/) | [Must multi-distribution learning pay a logarithmic VC-dimension penalty?](questions/FRL-491/v1/) | Learning theory | Open question |
| [FRL-492](questions/FRL-492/v1/) | [Can a continuous curriculum make Hamming mixtures easy to learn?](questions/FRL-492/v1/) | Learning theory | Open question |
| [FRL-493](questions/FRL-493/v1/) | [Can intelligent data ordering accelerate SGD without a dimension penalty?](questions/FRL-493/v1/) | Learning theory | [Lean submission](solutions/FRL-493/v1/) |
| [FRL-494](questions/FRL-494/v1/) | [Can hybrid imitation retain the sample guarantee of behavior cloning?](questions/FRL-494/v1/) | Learning theory | [Lean submission](solutions/FRL-494/v1/) |
| [FRL-495](questions/FRL-495/v1/) | [What is the optimal number of single-state expert labels for imitation?](questions/FRL-495/v1/) | Learning theory | [Lean submission](solutions/FRL-495/v1/) |
| [FRL-496](questions/FRL-496/v1/) | [Can double oracle be slow on game trees even with the best tie-breaking?](questions/FRL-496/v1/) | Optimization | Open question |
| [FRL-497](questions/FRL-497/v1/) | [Can a payoff threshold keep double oracle polynomial on game trees?](questions/FRL-497/v1/) | Optimization | Open question |
| [FRL-498](questions/FRL-498/v1/) | [Can perturbed double oracle reach equilibrium in logarithmically many rounds?](questions/FRL-498/v1/) | Optimization | Open question |
| [FRL-499](questions/FRL-499/v1/) | [Can we guarantee improvement after one hindsight-based greedy update?](questions/FRL-499/v1/) | Learning theory | [Lean submission](solutions/FRL-499/v1/) |
| [FRL-500](questions/FRL-500/v1/) | [When does offline forward-KL learning leave the fast-rate regime?](questions/FRL-500/v1/) | Learning theory | [Lean submission](solutions/FRL-500/v1/) |
| [FRL-501](questions/FRL-501/v1/) | [Can repeated task cycles achieve the optimal forgetting rate?](questions/FRL-501/v1/) | Learning theory | [Lean submission](solutions/FRL-501/v1/) |
| [FRL-502](questions/FRL-502/v1/) | [Can pessimistic soft policy iteration reach a square-root rate?](questions/FRL-502/v1/) | Learning theory | Open question |
| [FRL-503](questions/FRL-503/v1/) | [Can regret in tallying bandits grow with just the square root of memory?](questions/FRL-503/v1/) | Learning theory | Open question |
| [FRL-504](questions/FRL-504/v1/) | [How much does near-optimal repetition help in a memory bandit?](questions/FRL-504/v1/) | Learning theory | Open question |
| [FRL-505](questions/FRL-505/v1/) | [Can a shared representation tolerate entire outlier tasks?](questions/FRL-505/v1/) | Representation learning | Open question |
| [FRL-506](questions/FRL-506/v1/) | [Can we decide the exact worst-case value across hidden environments?](questions/FRL-506/v1/) | Planning | [Lean submission](solutions/FRL-506/v1/) |
| [FRL-507](questions/FRL-507/v1/) | [Do independent arm means rule out open-ended learning?](questions/FRL-507/v1/) | Exploration | Conjecture |
| [FRL-508](questions/FRL-508/v1/) | [When can a new world model break ties without reversing a ranking?](questions/FRL-508/v1/) | Planning | [Lean submission](solutions/FRL-508/v1/) |
| [FRL-509](questions/FRL-509/v1/) | [How fast can regret grow when terminal rewards are hidden?](questions/FRL-509/v1/) | Learning theory | Open question |
| [FRL-510](questions/FRL-510/v1/) | [Do non-Gaussian rewards preserve the action-count variance bound?](questions/FRL-510/v1/) | Learning theory | Open question |
| [FRL-511](questions/FRL-511/v1/) | [Can robust policy comparison scale with feature dimension?](questions/FRL-511/v1/) | Imitation learning | [Lean submission](solutions/FRL-511/v1/) |
| [FRL-512](questions/FRL-512/v1/) | [How many samples recover the feasible set of optimal action values?](questions/FRL-512/v1/) | Imitation learning | Open question |
| [FRL-513](questions/FRL-513/v1/) | [Does the Lee–Bareinboim test find every observation that can always be dropped?](questions/FRL-513/v1/) | Partial observability | Open question |
| [FRL-514](questions/FRL-514/v1/) | [Can contextual linear bandits pay only √d per unit of corruption?](questions/FRL-514/v1/) | Learning theory | Open question |
| [FRL-515](questions/FRL-515/v1/) | [Can generalized linear bandits pay a curvature-free corruption penalty?](questions/FRL-515/v1/) | Learning theory | Conjecture |
| [FRL-516](questions/FRL-516/v1/) | [Can low Bellman–Eluder dimension give regret linear in total corruption?](questions/FRL-516/v1/) | Learning theory | Open question |
| [FRL-517](questions/FRL-517/v1/) | [Can delayed reports preserve the optimal horizon dependence?](questions/FRL-517/v1/) | Learning theory | Open question |
| [FRL-518](questions/FRL-518/v1/) | [How many comparisons are needed to rank items with several noisy judges?](questions/FRL-518/v1/) | Learning theory | [Lean submission](solutions/FRL-518/v1/) |
| [FRL-519](questions/FRL-519/v1/) | [Can actions that only tie for best make contextual learning efficient?](questions/FRL-519/v1/) | Exploration | Conjecture |
| [FRL-520](questions/FRL-520/v1/) | [Can paid-feedback bandits learn logarithmically without a rare-context penalty?](questions/FRL-520/v1/) | Exploration | [Lean submission](solutions/FRL-520/v1/) |
| [FRL-521](questions/FRL-521/v1/) | [Can tabular RL keep local gap guarantees under unknown corruption?](questions/FRL-521/v1/) | Learning theory | Open question |
| [FRL-522](questions/FRL-522/v1/) | [What is the sharp corruption penalty for Matérn bandits?](questions/FRL-522/v1/) | Learning theory | Open question |
| [FRL-523](questions/FRL-523/v1/) | [Which tied actions keep positive probability under softmax gradient flow?](questions/FRL-523/v1/) | Optimization | [Lean submission](solutions/FRL-523/v1/) |
| [FRL-524](questions/FRL-524/v1/) | [Can rewards be recovered from dynamic choices without exponential horizon cost?](questions/FRL-524/v1/) | Learning theory | [Lean submission](solutions/FRL-524/v1/) |
| [FRL-525](questions/FRL-525/v1/) | [Can exact truthfulness coexist with low regret under noisy rewards?](questions/FRL-525/v1/) | Learning theory | [Lean submission](solutions/FRL-525/v1/) |
| [FRL-526](questions/FRL-526/v1/) | [Can OptGTM keep the square-root dependence on the number of arms?](questions/FRL-526/v1/) | Learning theory | Conjecture |
| [FRL-527](questions/FRL-527/v1/) | [Do forward–backward representations converge under exact refitting?](questions/FRL-527/v1/) | Successor representations | [Lean submission](solutions/FRL-527/v1/) |
| [FRL-528](questions/FRL-528/v1/) | [Do particle updates for joint returns approach a stationary set?](questions/FRL-528/v1/) | Successor representations | Open question |
| [FRL-529](questions/FRL-529/v1/) | [Can source data scale quadratically with a state-dependent task shift?](questions/FRL-529/v1/) | Representation learning | Open question |
| [FRL-530](questions/FRL-530/v1/) | [Can transfer of both state and action features beat a quartic source cost?](questions/FRL-530/v1/) | Representation learning | Open question |
| [FRL-531](questions/FRL-531/v1/) | [Can active reward learning skip its initial tour of the environments?](questions/FRL-531/v1/) | Imitation learning | Open question |
| [FRL-532](questions/FRL-532/v1/) | [Do choices reveal both present bias and beliefs about future impatience?](questions/FRL-532/v1/) | Learning theory | Open question |
| [FRL-533](questions/FRL-533/v1/) | [Can equal immediate rewards isolate discount factors in continuous states?](questions/FRL-533/v1/) | Learning theory | Conjecture |
| [FRL-534](questions/FRL-534/v1/) | [Can greedy Bradley–Terry learning avoid an exponential regret factor?](questions/FRL-534/v1/) | Learning theory | Open question |
| [FRL-535](questions/FRL-535/v1/) | [Must rescaled softmax action probabilities fail to converge?](questions/FRL-535/v1/) | Optimization | Conjecture |
| [FRL-536](questions/FRL-536/v1/) | [How costly are small errors when bandit feedback can be revised?](questions/FRL-536/v1/) | Learning theory | Open question |
| [FRL-537](questions/FRL-537/v1/) | [Can a few tracking slots preserve the regret bound for delayed gradients?](questions/FRL-537/v1/) | Optimization | Open question |
| [FRL-538](questions/FRL-538/v1/) | [Can local queries recover the full-information rate as prices fall?](questions/FRL-538/v1/) | Exploration | Open question |
| [FRL-539](questions/FRL-539/v1/) | [Can information-directed duels find the winner at optimal expected cost?](questions/FRL-539/v1/) | Learning theory | Open question |
| [FRL-540](questions/FRL-540/v1/) | [Can top-k certification count only items within one confidence radius?](questions/FRL-540/v1/) | Learning theory | Open question |
| [FRL-541](questions/FRL-541/v1/) | [Can a finite prior be least favorable for three or more Gaussian arms?](questions/FRL-541/v1/) | Learning theory | Conjecture |
| [FRL-542](questions/FRL-542/v1/) | [Does a polynomial warm start make Thompson sampling incentive compatible?](questions/FRL-542/v1/) | Learning theory | Open question |
| [FRL-543](questions/FRL-543/v1/) | [Can incentive-compatible exploration sample every arm at polynomial regret?](questions/FRL-543/v1/) | Learning theory | Open question |
| [FRL-544](questions/FRL-544/v1/) | [Can a vanishing amount of control make exploration linear?](questions/FRL-544/v1/) | Markov chains | Open question |
| [FRL-545](questions/FRL-545/v1/) | [Can a walk cover a graph quickly by aiming for the nearest unvisited vertex?](questions/FRL-545/v1/) | Markov chains | Open question |
| [FRL-546](questions/FRL-546/v1/) | [Must a shortcut change the cover time from every starting point?](questions/FRL-546/v1/) | Markov chains | Conjecture |
| [FRL-547](questions/FRL-547/v1/) | [Must a shortcut change the worst-case cover time?](questions/FRL-547/v1/) | Markov chains | Conjecture |
| [FRL-548](questions/FRL-548/v1/) | [Can a walker cover changing trees in O(n√d) steps?](questions/FRL-548/v1/) | Planning | Conjecture |
| [FRL-549](questions/FRL-549/v1/) | [Is the earliest new discovery always a good choice on changing trees?](questions/FRL-549/v1/) | Planning | Conjecture |
| [FRL-550](questions/FRL-550/v1/) | [Does Delayed Q-learning keep its mistake bound with grouped states?](questions/FRL-550/v1/) | Representation learning | Open question |
| [FRL-551](questions/FRL-551/v1/) | [What does one fixed location cost in a tightly packed bandit?](questions/FRL-551/v1/) | Exploration | Open question |
| [FRL-552](questions/FRL-552/v1/) | [How much regret does learning each user’s favorite cost in dueling bandits?](questions/FRL-552/v1/) | Learning theory | Open question |
| [FRL-553](questions/FRL-553/v1/) | [Does self-play policy gradient converge with weak KL regularization?](questions/FRL-553/v1/) | Optimization | Open question |
| [FRL-554](questions/FRL-554/v1/) | [Is the lower bound for horizon-free tabular regret sharp?](questions/FRL-554/v1/) | Learning theory | Open question |
| [FRL-555](questions/FRL-555/v1/) | [Can one dataset serve all reward weights at quadratic horizon cost?](questions/FRL-555/v1/) | Exploration | [Lean submission](solutions/FRL-555/v1/) |
| [FRL-556](questions/FRL-556/v1/) | [Can a dueling bandit adapt to an unknown zooming dimension?](questions/FRL-556/v1/) | Learning theory | Open question |
| [FRL-557](questions/FRL-557/v1/) | [Does strict truthfulness force √(NT) regret with N forecasters?](questions/FRL-557/v1/) | Learning theory | Conjecture |
| [FRL-558](questions/FRL-558/v1/) | [Can a learner ask for fewer comparisons at the same regret?](questions/FRL-558/v1/) | Learning theory | Open question |
| [FRL-559](questions/FRL-559/v1/) | [Can a bandit ration feedback slots without knowing the horizon or delays?](questions/FRL-559/v1/) | Exploration | [Lean submission](solutions/FRL-559/v1/) |
| [FRL-560](questions/FRL-560/v1/) | [What is the sharp confidence cost of estimating scores with several noisy judges?](questions/FRL-560/v1/) | Learning theory | [Lean submission](solutions/FRL-560/v1/) |
| [FRL-561](questions/FRL-561/v1/) | [Is exact cover-time comparison #P-hard on trees?](questions/FRL-561/v1/) | Markov chains | Open question |
| [FRL-562](questions/FRL-562/v1/) | [Can we compute the farthest compatible reward score efficiently?](questions/FRL-562/v1/) | Imitation learning | [Lean submission](solutions/FRL-562/v1/) |
| [FRL-563](questions/FRL-563/v1/) | [Can continuous dueling bandits limit the cost of arbitrary preference errors?](questions/FRL-563/v1/) | Learning theory | Open question |
| [FRL-564](questions/FRL-564/v1/) | [What is the sharp cost ratio for finding one verified answer?](questions/FRL-564/v1/) | Exploration | [Lean submission](solutions/FRL-564/v1/) |
| [FRL-565](questions/FRL-565/v1/) | [Can regret track slow loss changes with only episode totals?](questions/FRL-565/v1/) | Learning theory | [Lean submission](solutions/FRL-565/v1/) |
| [FRL-566](questions/FRL-566/v1/) | [Can five feedback batches force a regret penalty with exponent 7/4?](questions/FRL-566/v1/) | Exploration | [Lean submission](solutions/FRL-566/v1/) |
| [FRL-567](questions/FRL-567/v1/) | [Can censored budget allocation attain logarithmic regret?](questions/FRL-567/v1/) | Learning theory | [Lean submission](solutions/FRL-567/v1/) |
| [FRL-568](questions/FRL-568/v1/) | [Can a learner choose batches as efficiently with many arms as with two?](questions/FRL-568/v1/) | Exploration | [Lean submission](solutions/FRL-568/v1/) |
| [FRL-569](questions/FRL-569/v1/) | [Can we find the nearest change to a Pareto set efficiently?](questions/FRL-569/v1/) | Exploration | [Lean submission](solutions/FRL-569/v1/) |
| [FRL-570](questions/FRL-570/v1/) | [How much can a hidden reward context increase the cost of exploration?](questions/FRL-570/v1/) | Partial observability | Open question |
| [FRL-571](questions/FRL-571/v1/) | [Does coverage of short histories make passive evaluation stable?](questions/FRL-571/v1/) | Partial observability | [Lean submission](solutions/FRL-571/v1/) |
| [FRL-572](questions/FRL-572/v1/) | [How much does an evaluator’s short-term memory cost the learner?](questions/FRL-572/v1/) | Exploration | [Lean submission](solutions/FRL-572/v1/) |
| [FRL-573](questions/FRL-573/v1/) | [Can a Transformer learn to follow a chain from polynomially many final rewards?](questions/FRL-573/v1/) | Optimization | Open question |
| [FRL-574](questions/FRL-574/v1/) | [Can efficient planning match the regret of rarely switched deterministic policies?](questions/FRL-574/v1/) | Learning theory | [Lean submission](solutions/FRL-574/v1/) |
| [FRL-575](questions/FRL-575/v1/) | [How much profit is lost while learning to pay for accurate information?](questions/FRL-575/v1/) | Learning theory | [Lean submission](solutions/FRL-575/v1/) |
| [FRL-576](questions/FRL-576/v1/) | [How do missing features and the number of available actions affect regret?](questions/FRL-576/v1/) | Partial observability | Open question |
| [FRL-577](questions/FRL-577/v1/) | [What reward does REINFORCE approach when the environment inverts its preferences?](questions/FRL-577/v1/) | Optimization | Open question |
| [FRL-578](questions/FRL-578/v1/) | [What is the regret exponent of policy gradient with two draws per update?](questions/FRL-578/v1/) | Optimization | [Lean submission](solutions/FRL-578/v1/) |
| [FRL-579](questions/FRL-579/v1/) | [Does one label per item always pick the better binary classifier more often?](questions/FRL-579/v1/) | Learning theory | [Lean submission](solutions/FRL-579/v1/) |
| [FRL-580](questions/FRL-580/v1/) | [How fast does averaged TD approach its limiting Gaussian law?](questions/FRL-580/v1/) | Optimization | [Lean submission](solutions/FRL-580/v1/) |
| [FRL-581](questions/FRL-581/v1/) | [Are complete return cycles enough for optimal variance estimation?](questions/FRL-581/v1/) | Markov chains | [Lean submission](solutions/FRL-581/v1/) |
| [FRL-582](questions/FRL-582/v1/) | [Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?](questions/FRL-582/v1/) | Optimization | [Lean submission](solutions/FRL-582/v1/) |
| [FRL-583](questions/FRL-583/v1/) | [Can a peer audit and its scoring rule be optimized together?](questions/FRL-583/v1/) | Optimization | [Lean submission](solutions/FRL-583/v1/) |
| [FRL-584](questions/FRL-584/v1/) | [Can a shared Transformer critic attain the per-prompt regret rate?](questions/FRL-584/v1/) | Learning theory | Open question |
| [FRL-585](questions/FRL-585/v1/) | [Is RAW-UCB nearly minimax when related tasks share a depletion clock?](questions/FRL-585/v1/) | Learning theory | [Lean submission](solutions/FRL-585/v1/) |
| [FRL-586](questions/FRL-586/v1/) | [Can peer scores make learning raters settle on a common relabeling of three signals?](questions/FRL-586/v1/) | Learning theory | [Lean submission](solutions/FRL-586/v1/) |
| [FRL-587](questions/FRL-587/v1/) | [How does the number of latent contexts affect minimax episode complexity?](questions/FRL-587/v1/) | Partial observability | Open question |
| [FRL-588](questions/FRL-588/v1/) | [Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?](questions/FRL-588/v1/) | Exploration | [Lean submission](solutions/FRL-588/v1/) |
| [FRL-589](questions/FRL-589/v1/) | [How many extra steps does a walk need to visit every site of a square torus twice?](questions/FRL-589/v1/) | Markov chains | Open question |
| [FRL-590](questions/FRL-590/v1/) | [Can repeated votes reveal the better rater without any ground truth?](questions/FRL-590/v1/) | Learning theory | [Lean submission](solutions/FRL-590/v1/) |
| [FRL-591](questions/FRL-591/v1/) | [Can weak coverage amplify corrupted comparisons by its inverse?](questions/FRL-591/v1/) | Learning theory | [Lean submission](solutions/FRL-591/v1/) |
| [FRL-592](questions/FRL-592/v1/) | [Can adaptive preference queries make the confidence cost depend on shortlist size?](questions/FRL-592/v1/) | Learning theory | [Lean submission](solutions/FRL-592/v1/) |
| [FRL-593](questions/FRL-593/v1/) | [Can the log K screening factor be removed against an adaptive opponent?](questions/FRL-593/v1/) | Exploration | [Lean submission](solutions/FRL-593/v1/) |
| [FRL-594](questions/FRL-594/v1/) | [Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?](questions/FRL-594/v1/) | Learning theory | [Lean submission](solutions/FRL-594/v1/) |
| [FRL-595](questions/FRL-595/v1/) | [Can an online linear off-policy TD method achieve bounded approximation error with finite variance?](questions/FRL-595/v1/) | Optimization | [Lean submission](solutions/FRL-595/v1/) |
| [FRL-596](questions/FRL-596/v1/) | [Does every finite three-player stochastic game with two non-absorbing states admit a uniform equilibrium?](questions/FRL-596/v1/) | Planning | Open question |
| [FRL-597](questions/FRL-597/v1/) | [What is the exact minimax exponent of sequential binary calibration?](questions/FRL-597/v1/) | Learning theory | Open question |
| [FRL-598](questions/FRL-598/v1/) | [Is there a strongly polynomial-time algorithm for discounted MDPs with a variable discount factor?](questions/FRL-598/v1/) | Optimization | Open question |
| [FRL-599](questions/FRL-599/v1/) | [Can two-player zero-sum mean-payoff games and tropical linear feasibility be solved in polynomial time?](questions/FRL-599/v1/) | Planning | Open question |
| [FRL-600](questions/FRL-600/v1/) | [Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?](questions/FRL-600/v1/) | Optimization | Open question |
| [FRL-601](questions/FRL-601/v1/) | [Can simple stochastic games with k random vertices be solved deterministically in single-exponential 2^O(k) poly(n) time?](questions/FRL-601/v1/) | Planning | Open question |
| [FRL-602](questions/FRL-602/v1/) | [What is the sharpest worst-case Puiseux ramification index in finite zero-sum stochastic games?](questions/FRL-602/v1/) | Planning | Open question |
| [FRL-603](questions/FRL-603/v1/) | [Can optimal memoryless stochastic policies in discounted POMDPs be approximated to a constant factor in polynomial time?](questions/FRL-603/v1/) | Partial observability | Open question |
| [FRL-604](questions/FRL-604/v1/) | [What is the exact minimax dimension exponent of bandit convex optimization on the Euclidean ball?](questions/FRL-604/v1/) | Exploration | Open question |
| [FRL-605](questions/FRL-605/v1/) | [Can online portfolio selection achieve O(d log T) regret in poly(d, log T) time per round?](questions/FRL-605/v1/) | Optimization | Open question |
| [FRL-606](questions/FRL-606/v1/) | [Can polynomial-time improper online logistic regression achieve O(d log(BT)) regret without exponential or linear B overhead?](questions/FRL-606/v1/) | Learning theory | Open question |
| [FRL-607](questions/FRL-607/v1/) | [What is the sharp action-count dependence in locally observable finite partial monitoring?](questions/FRL-607/v1/) | Exploration | [Lean submission](solutions/FRL-607/v1/) |
| [FRL-608](questions/FRL-608/v1/) | [What is the exact logarithmic factor in minimax regret for strongly observable undirected feedback graphs?](questions/FRL-608/v1/) | Exploration | [Lean submission](solutions/FRL-608/v1/) |
| [FRL-609](questions/FRL-609/v1/) | [Does minimax regret for weakly observable feedback graphs depend on the fractional or integer weak domination number?](questions/FRL-609/v1/) | Exploration | Open question |
| [FRL-610](questions/FRL-610/v1/) | [Can the log|M| radius gap between upper and lower bounds in the Constrained Decision-Estimation Coefficient be eliminated?](questions/FRL-610/v1/) | Learning theory | Open question |
| [FRL-611](questions/FRL-611/v1/) | [Does two-step feature-primed least squares achieve O(k log d) online regret for k-sparse linear regression?](questions/FRL-611/v1/) | Learning theory | Conjecture |
| [FRL-612](questions/FRL-612/v1/) | [What is the exact minimax regret of linear contextual bandits under joint differential privacy?](questions/FRL-612/v1/) | Exploration | Open question |
| [FRL-613](questions/FRL-613/v1/) | [What is the assumption-free minimax regret for heavy-tailed bandits with unknown moment parameters?](questions/FRL-613/v1/) | Exploration | Open question |
| [FRL-614](questions/FRL-614/v1/) | [Can online RL under linear Bellman completeness run in polynomial time when the action count A grows?](questions/FRL-614/v1/) | Learning theory | Open question |
| [FRL-615](questions/FRL-615/v1/) | [Can a polynomial-time algorithm achieve √K regret in adversarial linear MDPs with unknown transitions and bandit feedback?](questions/FRL-615/v1/) | Exploration | Open question |
| [FRL-616](questions/FRL-616/v1/) | [Can online self-play learn a Markovian Nash equilibrium in zero-sum Markov games with Õ(H³ S (A+B)/ε²) episodes?](questions/FRL-616/v1/) | Exploration | Open question |
| [FRL-617](questions/FRL-617/v1/) | [Can an oracle-efficient offline RL algorithm achieve the O(N^(−1/2)) rate under Bellman-consistent pessimism?](questions/FRL-617/v1/) | Learning theory | Open question |
| [FRL-618](questions/FRL-618/v1/) | [Do unregularized exact, categorical, or quantile distributional Q-learning converge in tabular control?](questions/FRL-618/v1/) | Optimization | [Lean submission](solutions/FRL-618/v1/) |
| [FRL-619](questions/FRL-619/v1/) | [Can streaming asynchronous Markovian Q-learning match the instance-optimal local minimax l_∞ rate?](questions/FRL-619/v1/) | Optimization | Open question |
| [FRL-620](questions/FRL-620/v1/) | [Does direct policy gradient converge globally on the noisy dynamic output-feedback LQG landscape?](questions/FRL-620/v1/) | Optimization | Open question |
| [FRL-621](questions/FRL-621/v1/) | [Can online kernel-based reinforcement learning achieve order-optimal regret across all Matérn smoothness regimes?](questions/FRL-621/v1/) | Exploration | Open question |
| [FRL-622](questions/FRL-622/v1/) | [Can a black-box reduction from offline nonconvex stochastic optimization to online convex optimization inherit adaptive regret?](questions/FRL-622/v1/) | Optimization | Open question |
| [FRL-623](questions/FRL-623/v1/) | [Can Matrix Hedge achieve dimension-free second-order variance and quantum-quantile regret on the spectraplex?](questions/FRL-623/v1/) | Learning theory | Open question |
| [FRL-624](questions/FRL-624/v1/) | [Can offline trajectory RL achieve polynomial runtime under linear all-policy action-value realizability and concentrability?](questions/FRL-624/v1/) | Learning theory | Open question |
| [FRL-625](questions/FRL-625/v1/) | [Can online nonstochastic control of an unknown linear system with purely adversarial disturbances achieve square-root policy regret?](questions/FRL-625/v1/) | Optimization | Open question |
| [FRL-626](questions/FRL-626/v1/) | [Does uncoupled single-timescale policy gradient descent-ascent converge globally to the Nash equilibrium in zero-sum LQ dynamic games?](questions/FRL-626/v1/) | Optimization | Open question |
| [FRL-627](questions/FRL-627/v1/) | [Can a linear bandit algorithm with unknown misspecification simultaneously match linear and finite-arm minimax regret?](questions/FRL-627/v1/) | Exploration | Open question |
| [FRL-628](questions/FRL-628/v1/) | [Can a polynomial-time algorithm beat the 2-approximation barrier for heterogeneous monotone restless multi-armed bandits?](questions/FRL-628/v1/) | Planning | Open question |
| [FRL-629](questions/FRL-629/v1/) | [Can a single dueling bandit algorithm achieve best-of-both-worlds regret for von Neumann or Copeland winners without a Condorcet winner?](questions/FRL-629/v1/) | Exploration | Open question |
| [FRL-630](questions/FRL-630/v1/) | [Can single-loop unregularized Nash learning from human feedback achieve optimal last-iterate sample complexity with degenerate-support equilibria?](questions/FRL-630/v1/) | Optimization | Open question |
| [FRL-631](questions/FRL-631/v1/) | [Can oracle-free online learning solve general well-conditioned low-rank predictive state representations in quasipolynomial time?](questions/FRL-631/v1/) | Partial observability | Open question |
| [FRL-632](questions/FRL-632/v1/) | [Can a model-free online constrained MDP algorithm achieve hard zero constraint violation and square-root regret with unknown Slater margin?](questions/FRL-632/v1/) | Exploration | Open question |
| [FRL-633](questions/FRL-633/v1/) | [Can an ERM-oracle-efficient local-simulator RL algorithm work under plain coverability and optimal action-value realizability?](questions/FRL-633/v1/) | Exploration | Open question |
| [FRL-634](questions/FRL-634/v1/) | [Can radically uncoupled learning converge in polynomial time to approximate CCE or CE in general-sum discounted Markov games?](questions/FRL-634/v1/) | Planning | Open question |
| [FRL-635](questions/FRL-635/v1/) | [Can an offline least-squares regression oracle achieve optimal contextual bandit regret under adversarial contexts?](questions/FRL-635/v1/) | Learning theory | Open question |
| [FRL-636](questions/FRL-636/v1/) | [What is the exact horizon exponent in dynamic regret for model-free non-stationary episodic MDPs with unknown variation budget?](questions/FRL-636/v1/) | Exploration | Open question |
| [FRL-637](questions/FRL-637/v1/) | [What is the exact dimension exponent in dynamic regret for non-stationary linear bandits with general time-varying action sets?](questions/FRL-637/v1/) | Exploration | Open question |
| [FRL-638](questions/FRL-638/v1/) | [Do N-player closed-loop Nash equilibria of non-monotone mean-field games converge at a quantitative rate and select a canonical equilibrium?](questions/FRL-638/v1/) | Markov chains | Open question |
| [FRL-639](questions/FRL-639/v1/) | [What geometric conditions characterize sublinear regret for online optimization of piecewise-Lipschitz functions under bandit feedback?](questions/FRL-639/v1/) | Learning theory | Open question |
| [FRL-640](questions/FRL-640/v1/) | [Is there a polynomial-time asymptotically instance-optimal algorithm for online best-policy identification in communicating or linear MDPs?](questions/FRL-640/v1/) | Exploration | Open question |
| [FRL-641](questions/FRL-641/v1/) | [Can a tractable adaptive LQG controller close the T^(2/3) to square-root regret gap without closed-loop persistence of excitation?](questions/FRL-641/v1/) | Partial observability | Open question |
| [FRL-642](questions/FRL-642/v1/) | [Can model-free continuous-time q-learning achieve non-asymptotic sublinear regret on general nonlinear controlled diffusions?](questions/FRL-642/v1/) | Exploration | Open question |
| [FRL-643](questions/FRL-643/v1/) | [Can a polynomial-time online controller achieve square-root regret on unknown bilinear or adversarially switched linear dynamical systems?](questions/FRL-643/v1/) | Optimization | Open question |
| [FRL-644](questions/FRL-644/v1/) | [Can a model-free oracle-efficient algorithm achieve polynomial sample complexity and sharp horizon scaling in imitation learning from observation alone?](questions/FRL-644/v1/) | Imitation learning | Open question |
| [FRL-645](questions/FRL-645/v1/) | [What is the trajectory-based sample complexity and unregularized identifiability of feasible reward sets in multi-agent inverse RL?](questions/FRL-645/v1/) | Imitation learning | Open question |
| [FRL-646](questions/FRL-646/v1/) | [What is the exact network-topology and instance-dependent scaling of the transient cost of learning in multi-queue queueing bandits?](questions/FRL-646/v1/) | Markov chains | Open question |
| [FRL-647](questions/FRL-647/v1/) | [Can optimization-free Follow-the-Perturbed-Leader achieve best-of-both-worlds regret for non-size-invariant combinatorial semi-bandits?](questions/FRL-647/v1/) | Exploration | Open question |
| [FRL-648](questions/FRL-648/v1/) | [Does plain frequentist information-directed sampling achieve a non-asymptotic finite-time instance-dependent regret bound in linear bandits?](questions/FRL-648/v1/) | Exploration | Open question |
| [FRL-649](questions/FRL-649/v1/) | [Can two-player parity games be solved in polynomial time, breaking the universal-tree quasipolynomial barrier?](questions/FRL-649/v1/) | Planning | Open question |
| [FRL-650](questions/FRL-650/v1/) | [Does adaptivity strictly improve the competitive ratio of single-item prophet secretary beyond 0.7223, and can general matching prophet secretary beat 1 − 1/e?](questions/FRL-650/v1/) | Planning | Open question |
| [FRL-651](questions/FRL-651/v1/) | [Does an input-queued switch admit O(n/(1−ρ)) total queue-size scaling uniformly across all large-system heavy-traffic regimes?](questions/FRL-651/v1/) | Markov chains | Conjecture |
| [FRL-652](questions/FRL-652/v1/) | [What is the exact randomized competitive ratio of general-bid AdWords and edge-weighted online bipartite matching with free disposal?](questions/FRL-652/v1/) | Planning | Open question |
| [FRL-653](questions/FRL-653/v1/) | [Can a polynomial-time algorithm compute an ε-approximate Nash equilibrium of a two-player bimatrix game for some ε strictly below 1/3?](questions/FRL-653/v1/) | Planning | Open question |
| [FRL-654](questions/FRL-654/v1/) | [Does the Maxmin value of a zero-sum Markov chain game with incomplete information on both sides equal cav_I vex_II of the non-revealing value?](questions/FRL-654/v1/) | Partial observability | Open question |
| [FRL-655](questions/FRL-655/v1/) | [What is the exact adversarial selectability constant of online contention resolution schemes for the matching polytope?](questions/FRL-655/v1/) | Planning | Open question |
| [FRL-656](questions/FRL-656/v1/) | [Is emptiness decidable for k-ambiguous probabilistic automata when k ≥ 3, and in polynomial time when k = 2?](questions/FRL-656/v1/) | Partial observability | Open question |
| [FRL-657](questions/FRL-657/v1/) | [What is the optimal anytime single-call last-iterate convergence rate for constrained stochastic monotone variational inequalities?](questions/FRL-657/v1/) | Optimization | Open question |
| [FRL-658](questions/FRL-658/v1/) | [What is the exact minimax regret exponent for semiparametric contextual dynamic pricing with m-smooth unknown valuation noise?](questions/FRL-658/v1/) | Learning theory | Open question |
| [FRL-659](questions/FRL-659/v1/) | [What is the exact worst-case exploitability rate of standard alternating CFR+ in two-player zero-sum extensive-form games?](questions/FRL-659/v1/) | Optimization | Open question |
| [FRL-660](questions/FRL-660/v1/) | [What are the tight polynomial-time approximation ratio and adaptivity gap for Pandora's Box with general DAG precedence constraints?](questions/FRL-660/v1/) | Planning | Open question |
| [FRL-661](questions/FRL-661/v1/) | [What are the necessary and sufficient weak-continuity conditions for the average-cost optimality equation in unbounded-cost Borel-space MDPs?](questions/FRL-661/v1/) | Markov chains | Open question |
| [FRL-662](questions/FRL-662/v1/) | [What is the exact scale-adaptive regret frontier for multi-scale adversarial bandits and countably infinite multi-scale experts?](questions/FRL-662/v1/) | Exploration | Open question |
| [FRL-663](questions/FRL-663/v1/) | [What is the exact minimax regret-inference Pareto frontier for multi-arm (K ≥ 3) and contextual adaptive experimental design?](questions/FRL-663/v1/) | Learning theory | Open question |
| [FRL-664](questions/FRL-664/v1/) | [Do asymptotically good constant-alphabet tree codes admit an unconditional explicit polynomial-time construction?](questions/FRL-664/v1/) | Partial observability | Open question |
| [FRL-665](questions/FRL-665/v1/) | [What is the exact asymptotic optimal expected rank in Robbins' full-information stopping problem?](questions/FRL-665/v1/) | Planning | Open question |
| [FRL-666](questions/FRL-666/v1/) | [Are the Skolem Problem at order 5 and the Positivity Problem at order 6 unconditionally decidable for linear dynamical systems?](questions/FRL-666/v1/) | Markov chains | Open question |
| [FRL-667](questions/FRL-667/v1/) | [What is the exact worst-case revenue approximation constant of selling separately or grand bundling for an independent additive buyer?](questions/FRL-667/v1/) | Optimization | Open question |
| [FRL-668](questions/FRL-668/v1/) | [When does the sequence of static numeraire e-variables form a valid e-process, and what is the sequential log-growth penalty when it fails?](questions/FRL-668/v1/) | Learning theory | Open question |
| [FRL-669](questions/FRL-669/v1/) | [What is the exact capacity and high-deletion scaling constant of the binary i.i.d. deletion channel?](questions/FRL-669/v1/) | Partial observability | Open question |
| [FRL-670](questions/FRL-670/v1/) | [Can quantum shadow tomography eliminate the remaining log m factor to match the classical copy complexity?](questions/FRL-670/v1/) | Learning theory | Open question |
| [FRL-671](questions/FRL-671/v1/) | [Is the All Substitutes and Complements demand-type family maximal for polynomial critical values in combinatorial contracts?](questions/FRL-671/v1/) | Optimization | Open question |
| [FRL-672](questions/FRL-672/v1/) | [What is the exact optimal competitive ratio of online bipartite matching with arbitrary stochastic rewards?](questions/FRL-672/v1/) | Planning | Open question |
| [FRL-673](questions/FRL-673/v1/) | [Are multi-dimensional stochastic energy-parity games decidable, and can exact single-dimensional quantitative values be decided?](questions/FRL-673/v1/) | Planning | Open question |
| [FRL-674](questions/FRL-674/v1/) | [What is the exact minimax detection delay of constrained-sampling multi-stream quickest change detection with an unknown sparse post-change subset?](questions/FRL-674/v1/) | Exploration | Open question |
| [FRL-675](questions/FRL-675/v1/) | [What is the exact cost-aware and finite-sample minimax complexity of active sequential hypothesis testing?](questions/FRL-675/v1/) | Exploration | Open question |
| [FRL-676](questions/FRL-676/v1/) | [What is the minimax regret of Markov persuasion processes when transitions, priors, and receiver utilities are jointly unknown?](questions/FRL-676/v1/) | Partial observability | Open question |
| [FRL-677](questions/FRL-677/v1/) | [Does single-sourcing lost-sales inventory control with positive lead time admit a PTAS, and what is its optimal non-stationary censored-demand regret?](questions/FRL-677/v1/) | Planning | Open question |
| [FRL-678](questions/FRL-678/v1/) | [What are the tight minimax regret and inventory-constrained competitive ratios for dynamic assortment optimization beyond MNL?](questions/FRL-678/v1/) | Exploration | Open question |
| [FRL-679](questions/FRL-679/v1/) | [Does simple random walk exhibit total-variation cutoff on every sequence of finite vertex-transitive bounded-degree spectral expanders?](questions/FRL-679/v1/) | Markov chains | Conjecture |
| [FRL-680](questions/FRL-680/v1/) | [Does single-site Glauber dynamics for uniform proper q-colorings mix rapidly on every bounded-degree graph whenever q ≥ Δ + 2?](questions/FRL-680/v1/) | Markov chains | Conjecture |
| [FRL-681](questions/FRL-681/v1/) | [Does every fair-division instance with n ≥ 4 additive agents and indivisible goods admit a complete EFX allocation?](questions/FRL-681/v1/) | Planning | Open question |
| [FRL-682](questions/FRL-682/v1/) | [Do Glauber and Swendsen–Wang dynamics for the critical q = 4 two-dimensional Potts and random-cluster models mix in polynomial time?](questions/FRL-682/v1/) | Markov chains | Conjecture |
| [FRL-683](questions/FRL-683/v1/) | [What is the exact universal additive maximin share (MMS) approximation constant in [3/4 + 3/3836, 39/40] and its tight online competitive ratio?](questions/FRL-683/v1/) | Planning | Open question |
| [FRL-684](questions/FRL-684/v1/) | [Does spiked order-p Tensor PCA below λ ≍ n^{−p/4} reduce from standard Planted Clique, or admit a polynomial-time algorithm?](questions/FRL-684/v1/) | Learning theory | Open question |
| [FRL-685](questions/FRL-685/v1/) | [What graph invariant tightly characterizes design-based minimax risk under arbitrary network interference, and can optimal designs be computed efficiently?](questions/FRL-685/v1/) | Exploration | Open question |
| [FRL-686](questions/FRL-686/v1/) | [What are the exact minimax and ill-posedness-adaptive convergence rates for proximal causal functional estimation in the low-smoothness regime?](questions/FRL-686/v1/) | Learning theory | Open question |
| [FRL-687](questions/FRL-687/v1/) | [What is the exact sample–communication trade-off for heterogeneity-adaptive linear speedup in asynchronous Markovian federated TD and Q-learning?](questions/FRL-687/v1/) | Optimization | Open question |
| [FRL-688](questions/FRL-688/v1/) | [What are the exact breakdown point and tight finite-sample minimax error for Byzantine-robust distributed RL under heterogeneous MDPs?](questions/FRL-688/v1/) | Optimization | Open question |
| [FRL-689](questions/FRL-689/v1/) | [What is the exact minimax regret scaling in low-rank matrix bandits and higher-order low-rank tensor bandits?](questions/FRL-689/v1/) | Exploration | Open question |
| [FRL-690](questions/FRL-690/v1/) | [What is the exact necessary-and-sufficient characterization and computational complexity of replicator attractors beyond local sources?](questions/FRL-690/v1/) | Optimization | Open question |
| [FRL-691](questions/FRL-691/v1/) | [What is the exact r-round adaptivity versus interventional budget frontier in active causal DAG discovery?](questions/FRL-691/v1/) | Exploration | Open question |
| [FRL-692](questions/FRL-692/v1/) | [What are the necessary and sufficient effective-rank conditions for benign overfitting in bootstrapped Markovian linear TD(0) and overparameterized LSTD?](questions/FRL-692/v1/) | Learning theory | Open question |
| [FRL-693](questions/FRL-693/v1/) | [What is the exact communication–sample Pareto frontier for decentralized multi-agent Markov games with linear speedup and polynomial agent scaling?](questions/FRL-693/v1/) | Exploration | Open question |
| [FRL-694](questions/FRL-694/v1/) | [What is the exact sample complexity of differentially private PAC learning, and can any finite concept class force a superpolynomial gap over VC(C) + log* |C|?](questions/FRL-694/v1/) | Learning theory | Open question |
| [FRL-695](questions/FRL-695/v1/) | [Does there exist a polynomial-time, poly(d) log(1/ε)-query deterministic first-order method for geodesically convex optimization on general Hadamard manifolds?](questions/FRL-695/v1/) | Optimization | Open question |
| [FRL-696](questions/FRL-696/v1/) | [What is the exact first-order query complexity of non-log-concave sampling in relative Fisher information, and can any sampler break the d^(1/2) dimension barrier?](questions/FRL-696/v1/) | Markov chains | Open question |
| [FRL-697](questions/FRL-697/v1/) | [For fixed q ≥ 5 communities in the sparse symmetric Stochastic Block Model below the Kesten–Stigum threshold, is weak recovery hard under standard assumptions or solvable in polynomial time?](questions/FRL-697/v1/) | Learning theory | Conjecture |
| [FRL-698](questions/FRL-698/v1/) | [Under what kernel and energy conditions do pure Wasserstein-2 MMD/KSD flows and low-temperature mean-field Langevin dynamics converge globally without uniform log-Sobolev inequalities?](questions/FRL-698/v1/) | Optimization | Open question |
| [FRL-699](questions/FRL-699/v1/) | [Can an oracle-efficient online algorithm achieve the minimax Õ(T^(2/3)) cumulative ℓ1-multicalibration error, closing the gap from Õ(T^(3/4))?](questions/FRL-699/v1/) | Learning theory | Open question |
| [FRL-700](questions/FRL-700/v1/) | [Can a differentially private algorithm attain optimal nonsmooth stochastic convex optimization risk in near-linear Õ(n) subgradient queries across all (n, d, ε) in ℓ2 and ℓ1 geometries?](questions/FRL-700/v1/) | Optimization | Open question |
| [FRL-701](questions/FRL-701/v1/) | [Can joint differentially private linear MDPs achieve an additive poly(d, H)/ε privacy cost in regret, and what is the sharp minimax regret of ε-LDP episodic RL?](questions/FRL-701/v1/) | Exploration | Open question |
| [FRL-702](questions/FRL-702/v1/) | [What is the minimax L2 estimation rate for discontinuous Brenier optimal transport maps, and is continuous Sinkhorn contraction 1 − Θ(λ/c_∞) or 1 − Θ(λ^2/c_∞^2) for general bounded log-densities?](questions/FRL-702/v1/) | Optimization | Open question |
| [FRL-703](questions/FRL-703/v1/) | [What are the minimax sample and deployment complexities of finding performative optima under unknown non-parametric smooth distribution maps?](questions/FRL-703/v1/) | Optimization | Open question |
| [FRL-704](questions/FRL-704/v1/) | [What is the exact distribution-free minimax Pareto frontier between conditional-coverage error and prediction-set efficiency over infinite-dimensional covariate-shift classes?](questions/FRL-704/v1/) | Learning theory | Open question |
| [FRL-705](questions/FRL-705/v1/) | [Can online RL achieve dynamic performative optimality and sharp √(t_mix T) mixing-time regret in stateful performative MDPs without regularizer dominance?](questions/FRL-705/v1/) | Exploration | Open question |
| [FRL-706](questions/FRL-706/v1/) | [What is the exact minimax (1 − 1/e)-regret exponent for online continuous monotone DR-submodular maximization under one-point bandit and delayed feedback?](questions/FRL-706/v1/) | Exploration | Open question |
| [FRL-707](questions/FRL-707/v1/) | [What is the exact minimax trade-off between finite-window coverage error and strongly-adaptive dynamic pinball regret in online conformal prediction under delay and policy shift?](questions/FRL-707/v1/) | Learning theory | Open question |
| [FRL-708](questions/FRL-708/v1/) | [Under what conditions beyond strong monotonicity can uncoupled learning compute Performative Nash Equilibria, and what is the sharp multi-agent stability-versus-chaos boundary?](questions/FRL-708/v1/) | Planning | Open question |
| [FRL-709](questions/FRL-709/v1/) | [Does the weighted k-server problem admit an f(k)-competitive algorithm on general metric spaces for k ≥ 3, and what is the exact randomized exponential rate on uniform metrics?](questions/FRL-709/v1/) | Planning | Open question |
| [FRL-710](questions/FRL-710/v1/) | [What is the exact randomized competitive ratio of online minimum-cost metric matching on general metrics between Ω(log n) and O(log^2 n), and on the line between Ω(√log n) and O(log n)?](questions/FRL-710/v1/) | Planning | Open question |
| [FRL-711](questions/FRL-711/v1/) | [Do discounted (s, a)-rectangular L1/TV robust MDPs (at fixed γ) or variable-γ L∞/L1 robust MDPs admit a strongly polynomial-time algorithm?](questions/FRL-711/v1/) | Optimization | Open question |
| [FRL-712](questions/FRL-712/v1/) | [Under adaptive adversarial injections with unknown clean distribution, is every finite-VC class sublinearly learnable with abstention, what dimension characterizes it, and can learners be ERM-oracle-efficient?](questions/FRL-712/v1/) | Learning theory | Open question |
| [FRL-713](questions/FRL-713/v1/) | [Does general-norm convex body chasing admit a poly(d, T)-time O(d)-competitive algorithm, can nested Euclidean chasing drop √log d, and what is the sharp rate for non-quadratic-growth SOCO?](questions/FRL-713/v1/) | Optimization | Open question |
| [FRL-714](questions/FRL-714/v1/) | [What is the exact minimax log-loss regret of sequential probability assignment in the non-Donsker regime, and what is the non-asymptotic minimax redundancy for large-alphabet Markov sources?](questions/FRL-714/v1/) | Learning theory | Open question |
| [FRL-715](questions/FRL-715/v1/) | [What is the exact computational complexity of static CVaR and EVaR MDPs beyond augmented dynamic programming, and can polynomial-time online linear-MDP RL achieve √(K/τ) static-CVaR regret?](questions/FRL-715/v1/) | Planning | Open question |
| [FRL-716](questions/FRL-716/v1/) | [What geometric conditions separate T^(−1/2) from T^(−1/3) rates in bandit-feedback Blackwell approachability, and what tight enlargement is achievable with non-monotone approximation oracles?](questions/FRL-716/v1/) | Exploration | Open question |
| [FRL-717](questions/FRL-717/v1/) | [Does there exist a UTM-invariant, non-dogmatic optimality criterion and universal RL agent over computable environments, and what are sharp interactive error bounds for computable Solomonoff approximations?](questions/FRL-717/v1/) | Learning theory | Open question |
| [FRL-718](questions/FRL-718/v1/) | [What is the sharp minimax sample complexity of online interactive KL, χ2, and Wasserstein distributionally robust MDPs without vanishing-minimal-value, generative-model, or small-radius assumptions?](questions/FRL-718/v1/) | Exploration | Open question |
| [FRL-719](questions/FRL-719/v1/) | [Can single-agent reset-free online convex MDPs achieve Õ(√T) regret, what is the minimax rate for bandit-feedback episodic CURL, and when are single-trial GUMDPs tractable?](questions/FRL-719/v1/) | Exploration | Open question |
| [FRL-720](questions/FRL-720/v1/) | [What are the unconditional depth–width–chain-of-thought lower bounds for multi-layer Transformers, and what separates expressivity from gradient-descent learnability?](questions/FRL-720/v1/) | Representation learning | Open question |
| [FRL-721](questions/FRL-721/v1/) | [Can a single best-of-both-worlds Bandits with Knapsacks algorithm attain O(log(T/B)) adversarial competitiveness when B = o(T), and does oracle-efficient best-of-both-worlds contextual BwK exist?](questions/FRL-721/v1/) | Exploration | Open question |
| [FRL-722](questions/FRL-722/v1/) | [What is the sharp objective-dimension scaling in preference-free online multi-objective MDPs, and what is the complexity of globally recovering deterministic non-convex or linear-MDP Pareto fronts?](questions/FRL-722/v1/) | Exploration | Open question |
| [FRL-723](questions/FRL-723/v1/) | [What is the sharp pretraining task complexity for Bayes-optimal in-context RL from suboptimal trajectories, and what are the exact trajectory-only multi-task low-rank RL minimax rates?](questions/FRL-723/v1/) | Representation learning | Open question |
| [FRL-724](questions/FRL-724/v1/) | [Can a proper offline estimation oracle yield polynomial-time online estimation and DEC-optimal interactive decision making?](questions/FRL-724/v1/) | Learning theory | Open question |
| [FRL-725](questions/FRL-725/v1/) | [Can model-free online estimation minimize the flipped Bellman divergence, and does the Optimistic DEC admit a matching minimax lower bound?](questions/FRL-725/v1/) | Learning theory | Open question |
| [FRL-726](questions/FRL-726/v1/) | [What complexity measure closes the quadratic convex-class gap and non-convex hull barrier between the DEC and the fractional covering number?](questions/FRL-726/v1/) | Learning theory | Open question |
| [FRL-727](questions/FRL-727/v1/) | [Can one interactive decision-making algorithm achieve both Graves–Lai instance-optimality and DEC minimax-optimality, and is the AEC burn-in necessary for expected regret?](questions/FRL-727/v1/) | Exploration | Open question |
| [FRL-728](questions/FRL-728/v1/) | [Does feature-covariance coverability suffice for sample-efficient online exploration with linear value function approximation?](questions/FRL-728/v1/) | Exploration | Open question |
| [FRL-729](questions/FRL-729/v1/) | [Can a regression-oracle-efficient online RL algorithm learn under coverability and Bellman completeness without weight-function realizability?](questions/FRL-729/v1/) | Exploration | Open question |
| [FRL-730](questions/FRL-730/v1/) | [Does algorithmic modularity under latent dynamics strictly require stronger assumptions than statistical modularity, and can self-prediction succeed without optimism?](questions/FRL-730/v1/) | Exploration | Open question |
| [FRL-731](questions/FRL-731/v1/) | [Can agnostic policy learning in rank-d Low-Rank MDPs under hybrid resets achieve poly(d) sample complexity via policy emulators?](questions/FRL-731/v1/) | Exploration | Open question |
| [FRL-732](questions/FRL-732/v1/) | [Does vanilla single-sample Posterior Sampling for Reinforcement Learning (PSRL) without posterior inflation achieve minimax-optimal or polynomial frequentist regret?](questions/FRL-732/v1/) | Exploration | Open question |
| [FRL-733](questions/FRL-733/v1/) | [Can surrogate-IDS or any Information-Directed Sampling algorithm achieve the minimax-optimal Õ(√(S A H^3 L)) Bayesian regret bound in episodic tabular MDPs?](questions/FRL-733/v1/) | Exploration | Conjecture |
| [FRL-734](questions/FRL-734/v1/) | [Do Gittins index policies satisfy provable regret bounds in Bayesian optimization and Pandora's box, and can the Gittins index be efficiently computed for continuous-state Markov chains?](questions/FRL-734/v1/) | Exploration | Open question |
| [FRL-735](questions/FRL-735/v1/) | [What is the sharp minimax zero-shot suboptimality and exact finite-rank reachable stochastic policy polytope for rank-d Forward–Backward and Soft Forward–Backward representations?](questions/FRL-735/v1/) | Successor representations | Open question |
| [FRL-736](questions/FRL-736/v1/) | [Can a sub-quadratic, sample-based factorized stochastic approximation algorithm achieve Bellman–Newton's environment-independent convergence rate while actively learning the top-d successor subspace?](questions/FRL-736/v1/) | Successor representations | Open question |
| [FRL-737](questions/FRL-737/v1/) | [How tightly can Generalized Policy Improvement compress the minimal ε-optimal policy basis relative to the ε-Convex Coverage Set, and what is the computational approximability of optimal k-policy GPI library selection?](questions/FRL-737/v1/) | Successor representations | Open question |
| [FRL-738](questions/FRL-738/v1/) | [What is the exact stability–approximation–sample-complexity Pareto frontier for learning reward-agnostic off-policy TD(0)-stable representations without paying the non-normal eigenbasis condition number?](questions/FRL-738/v1/) | Representation learning | Open question |
| [FRL-739](questions/FRL-739/v1/) | [What is the minimax model-free trajectory sample complexity of learning the top-k Laplacian eigenbasis via Graph Drawing Objectives in non-reversible MDPs?](questions/FRL-739/v1/) | Representation learning | Open question |
| [FRL-740](questions/FRL-740/v1/) | [What is the tight polynomial-time approximability and sample complexity of the minimax Value-Polytope Representation Learning Problem (Adversarial Value Functions)?](questions/FRL-740/v1/) | Representation learning | Open question |
| [FRL-741](questions/FRL-741/v1/) | [What is the sharp minimax sample complexity of Λ_B-stable low-rank PSRs, and is polynomial-sample online PSR learning possible without prior knowledge of core test sets?](questions/FRL-741/v1/) | Partial observability | Open question |
| [FRL-742](questions/FRL-742/v1/) | [Given a valid finite-rank Observable Operator Model or linear PSR, what is the sharp finite-state HMM/POMDP approximation error and complexity of finding an ε-close stochastic realization?](questions/FRL-742/v1/) | Partial observability | Open question |
| [FRL-743](questions/FRL-743/v1/) | [What is the sharp worst-case distortion exponent for embedding general n-state directed MDP value quasimetrics into convex combinations of quasipartitions and Poisson Quasimetric Embeddings?](questions/FRL-743/v1/) | Representation learning | Open question |
| [FRL-744](questions/FRL-744/v1/) | [Can an asymmetric Hilbert or Finsler-quasimetric representation simultaneously achieve low-distortion embedding of directed temporal distances and linear zero-shot policy prompting?](questions/FRL-744/v1/) | Representation learning | Open question |
| [FRL-745](questions/FRL-745/v1/) | [What is the exact Q*-recovery objective and offline sample complexity for planning-invariant horizon generalization in stochastic MDPs via quasimetric and successor-distance representations?](questions/FRL-745/v1/) | Successor representations | Open question |
| [FRL-746](questions/FRL-746/v1/) | [Does the sample-based Best-of-n KL estimator upper-bound true KL divergence in expectation, and does W_0(D) universally bound the discrete win-rate–KL Pareto frontier?](questions/FRL-746/v1/) | Learning theory | Conjecture |
| [FRL-747](questions/FRL-747/v1/) | [Can computationally efficient inference-time exploration extend beyond linear softmax policies, and can non-softmax training regularizers bypass the ETH barrier for proper alignment?](questions/FRL-747/v1/) | Exploration | Open question |
| [FRL-748](questions/FRL-748/v1/) | [Can polynomial-time autoregressive learners break the next-token misspecification barrier C_apx = Ω(H) via sublinear H^c factors, non-iterative interaction, or expert-density access?](questions/FRL-748/v1/) | Imitation learning | Open question |
| [FRL-749](questions/FRL-749/v1/) | [Does Test-Time Training admit an unconditional separation from global learning, an optimal adaptive compute–capacity scaling law, and multi-step multilayer softmax Transformer guarantees?](questions/FRL-749/v1/) | Learning theory | Open question |
| [FRL-750](questions/FRL-750/v1/) | [Can any stationary policy extracted from Fitted Q-Iteration iterates break the Ω(H^4) horizon barrier, and what is the sharp moderate-state-space offline horizon rate?](questions/FRL-750/v1/) | Learning theory | Open question |
| [FRL-751](questions/FRL-751/v1/) | [Can representation-aware or train–test co-designed inference-time alignment beat the black-box coverage skyline, and what is the sharp dense-vs-sparse verifier scaling separation?](questions/FRL-751/v1/) | Learning theory | Open question |
| [FRL-752](questions/FRL-752/v1/) | [Is horizon-free regret achievable in adversarial unknown-transition MDPs under total-return normalization Σ_h r_k(s_h, a_h) ≤ 1 and under bandit feedback?](questions/FRL-752/v1/) | Exploration | Open question |
| [FRL-753](questions/FRL-753/v1/) | [What is the minimax adaptive curriculum complexity and finite-sample REINFORCE/GRPO complexity for compositional RLVR under general verifiers and shared representations?](questions/FRL-753/v1/) | Optimization | Open question |
| [FRL-754](questions/FRL-754/v1/) | [What is the minimax test-time meta-RL regret under λ-separation, and what minimal identifiability conditions yield sublinear-in-tasks logarithmic regret?](questions/FRL-754/v1/) | Exploration | Open question |
| [FRL-755](questions/FRL-755/v1/) | [Are Pareto optimality, pairwise majority consistency, and ranking separability simultaneously achievable by a linear social choice rule for RLHF?](questions/FRL-755/v1/) | Learning theory | Open question |
| [FRL-756](questions/FRL-756/v1/) | [Can finding the von Neumann winner under general non-transitive trajectory preferences in multi-step MDPs be reduced to single-player stochastic RL?](questions/FRL-756/v1/) | Learning theory | Open question |
| [FRL-757](questions/FRL-757/v1/) | [What is the exact minimal coverage condition and minimax sample complexity for offline alignment under general non-transitive preferences?](questions/FRL-757/v1/) | Learning theory | Open question |
| [FRL-758](questions/FRL-758/v1/) | [When are latent utility distributions identifiable from pairwise comparisons under hidden context, and what is the minimax sample complexity of unobserved-group pluralistic RLHF?](questions/FRL-758/v1/) | Learning theory | Open question |
| [FRL-759](questions/FRL-759/v1/) | [What is the sharp statistical separation between explicit global reward modeling plus RL and Direct Preference Optimization under the generation–verification gap?](questions/FRL-759/v1/) | Learning theory | Open question |
| [FRL-760](questions/FRL-760/v1/) | [What geometric criterion characterizes unhackable proxy rewards on infinite zero-measure policy manifolds, and what is the tight non-pessimistic Goodhart regret frontier?](questions/FRL-760/v1/) | Optimization | Open question |
| [FRL-761](questions/FRL-761/v1/) | [What is the complexity of minimal multidimensional Markov reward dimension and the tight scalar-Markov approximation regret for MORL and risk-sensitive tasks?](questions/FRL-761/v1/) | Planning | Open question |
| [FRL-762](questions/FRL-762/v1/) | [Does local-access planning under linear v*-realizability with a constant number of actions A = O(1) admit a polynomial-time algorithm?](questions/FRL-762/v1/) | Planning | Open question |
| [FRL-763](questions/FRL-763/v1/) | [Is offline trajectory-based RL statistically tractable under Q*-realizability alone and all-policy concentrability?](questions/FRL-763/v1/) | Learning theory | Open question |
| [FRL-764](questions/FRL-764/v1/) | [What structural proximity condition between Weak and Strong Proximity is necessary and sufficient for polynomial-query zero-shot RL generalization?](questions/FRL-764/v1/) | Learning theory | Open question |
| [FRL-765](questions/FRL-765/v1/) | [Can reachability-free stochastic Contextual MDPs be reduced to offline least-squares regression with √T regret, and can oracle-efficient CMDP learning extend to low-rank CMDPs?](questions/FRL-765/v1/) | Learning theory | Open question |
| [FRL-766](questions/FRL-766/v1/) | [Can a single deployable policy achieve policy-class-independent √(log|A|/n) zero-shot generalization error in multi-environment offline RL, and what rates hold under non-i.i.d. curricula?](questions/FRL-766/v1/) | Learning theory | Open question |
| [FRL-767](questions/FRL-767/v1/) | [Can an oracle-efficient algorithm achieve minimax-optimal regret in known-structure Factored MDPs, and what are the exact arbitrary-graph and unknown-structure lower bounds?](questions/FRL-767/v1/) | Exploration | Open question |
| [FRL-768](questions/FRL-768/v1/) | [Can an Exogenous MDP learner identify k endogenous factors among d variables in O(d^c) time independent of k, and is polynomial dependence on minimum reachability η^(−1) unavoidable?](questions/FRL-768/v1/) | Exploration | Open question |
| [FRL-769](questions/FRL-769/v1/) | [Can an oracle-efficient planner implement factored-span-constrained learning in continuing Factored MDPs, and can the √(W Q) minimax regret gap be closed?](questions/FRL-769/v1/) | Exploration | Open question |
| [FRL-770](questions/FRL-770/v1/) | [How does approximate (G, ε_R, ε_P)-symmetry breaking bound optimal-policy equivariance error and the minimax sample-complexity trade-off in structured MDPs?](questions/FRL-770/v1/) | Representation learning | Open question |
| [FRL-771](questions/FRL-771/v1/) | [What decoder-free latent world-model loss and learned-model regularity condition achieve polynomial sample complexity under state-action coverage in stochastic MDPs?](questions/FRL-771/v1/) | Learning theory | [Lean submission](solutions/FRL-771/v1/) |
| [FRL-772](questions/FRL-772/v1/) | [Does Value-Equivalent Sampling admit a prior-independent uniform information-ratio bound, and what minimal policy set suffices for capacity-limited Proper Value Equivalence?](questions/FRL-772/v1/) | Learning theory | Open question |
| [FRL-773](questions/FRL-773/v1/) | [Can observation-predictive transition world models ever achieve strictly lower worst-case regret than Value-Targeted Regression over general realizable transition classes?](questions/FRL-773/v1/) | Learning theory | [Lean submission](solutions/FRL-773/v1/) |
| [FRL-774](questions/FRL-774/v1/) | [When do jointly trained nonlinear self-predictive latent world models converge without collapse, and what separates EMA from detached stop-gradient target encoders?](questions/FRL-774/v1/) | Representation learning | Open question |
| [FRL-775](questions/FRL-775/v1/) | [When do multi-step deterministic latent world models exist and remain learnable for value-equivalent planning in stochastic MDPs, and can a single calibrated loss jointly learn models and values?](questions/FRL-775/v1/) | Learning theory | Open question |
| [FRL-776](questions/FRL-776/v1/) | [What is the optimal dimension-dependent regret–query frontier for safe learning under irreversible multichain dynamics, and does sublinear counterfactual regret survive without an exact OOD oracle?](questions/FRL-776/v1/) | Exploration | Open question |
| [FRL-777](questions/FRL-777/v1/) | [What is the sharp minimax regret and safety-margin scaling under instantaneous hard state-and-action constraints with zero fatal violations?](questions/FRL-777/v1/) | Exploration | Conjecture |
| [FRL-778](questions/FRL-778/v1/) | [Can a computationally efficient algorithm achieve horizon-free minimax regret Õ(d B_* √K) in linear and linear-mixture Stochastic Shortest Path under general costs (c_min = 0) and unknown B_*?](questions/FRL-778/v1/) | Exploration | Open question |
| [FRL-779](questions/FRL-779/v1/) | [What is the minimax regret for adversarial Stochastic Shortest Path with unknown transitions and bandit feedback, and can parameter-free high-probability bounds be achieved?](questions/FRL-779/v1/) | Exploration | Open question |
| [FRL-780](questions/FRL-780/v1/) | [How do finite-width feature learning and non-stationary online RL data streams break the distributional equivalence among Random Network Distillation, deep ensembles, and Bayesian posteriors?](questions/FRL-780/v1/) | Exploration | Open question |
| [FRL-781](questions/FRL-781/v1/) | [Is there a formal algorithmic separation between incremental policy-cover exploration (PC-PG) and Bellman-backup methods under local transfer-error misspecification?](questions/FRL-781/v1/) | Exploration | Conjecture |
| [FRL-782](questions/FRL-782/v1/) | [Can computationally efficient oracle-free nonlinear reward-free exploration match the Ω(H^3 d^2 / ε^2) rate, and what is the optimal sample complexity of active per-direction feature coverage?](questions/FRL-782/v1/) | Exploration | Open question |
| [FRL-783](questions/FRL-783/v1/) | [What is the minimax regret of learning with options in Semi-Markov Decision Processes, and do unbounded sub-exponential option durations intrinsically degrade asymptotic option regret?](questions/FRL-783/v1/) | Exploration | Open question |
| [FRL-784](questions/FRL-784/v1/) | [What is the complexity of the State-Marginal Vertex Discovery Problem, and what unsupervised skill-pretraining objective is minimax-optimal for policy-parameter-space adaptation?](questions/FRL-784/v1/) | Representation learning | Open question |
| [FRL-785](questions/FRL-785/v1/) | [Under what spectral and initiation-set conditions do global-initiation eigenoptions reduce the ε-greedy random-walk covering length to polynomial while point-initiation covering options fail?](questions/FRL-785/v1/) | Successor representations | [Lean submission](solutions/FRL-785/v1/) |
| [FRL-786](questions/FRL-786/v1/) | [Can repeating-subMDP hierarchies achieve sub-exponential stochastic exit-profile complexity and online equivalence-class discovery while preserving M√K regret?](questions/FRL-786/v1/) | Planning | Open question |
| [FRL-787](questions/FRL-787/v1/) | [What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?](questions/FRL-787/v1/) | Partial observability | [Lean submission](solutions/FRL-787/v1/) |
| [FRL-788](questions/FRL-788/v1/) | [Which parallel-trainable sequence architectures simultaneously achieve exact state tracking and polynomial online exploration in NC^1-complete non-mixing POMDPs?](questions/FRL-788/v1/) | Partial observability | Open question |
| [FRL-789](questions/FRL-789/v1/) | [What structural invariant is necessary and sufficient for polynomial-sample and tractable POMDP off-policy evaluation under history-dependent logging?](questions/FRL-789/v1/) | Partial observability | Open question |
| [FRL-790](questions/FRL-790/v1/) | [What model-free Bellman-error structural complexity measure and computationally efficient algorithm solve Hindsight-Observable POMDPs without revealing assumptions?](questions/FRL-790/v1/) | Partial observability | Open question |
| [FRL-791](questions/FRL-791/v1/) | [Do nonlinear loss-of-plasticity manifolds trap finite-step SGD, what normal-curvature law governs escape time, and does recovery restore fresh-initialization generalization?](questions/FRL-791/v1/) | Optimization | Open question |
| [FRL-792](questions/FRL-792/v1/) | [What stochastic gradient dynamics drive Hessian spectral collapse across continual tasks, and how do they generalize to non-symmetric bootstrapped RL semi-gradients?](questions/FRL-792/v1/) | Optimization | Open question |
| [FRL-793](questions/FRL-793/v1/) | [What are the exact finite-width nonlinear effective-rank collapse dynamics in bootstrapped Q-learning, and what minimal regularizer guarantees both non-collapse and convergence to Q*?](questions/FRL-793/v1/) | Representation learning | Open question |
| [FRL-794](questions/FRL-794/v1/) | [Can value-based deep RL compute–data–UTD power laws and optimal weight-reset and decay schedules be derived from first principles?](questions/FRL-794/v1/) | Optimization | Open question |
| [FRL-795](questions/FRL-795/v1/) | [Why does unmodified gradient descent on self-attention over an experience-replay context prevent continual loss of plasticity while RNNs and MLPs collapse?](questions/FRL-795/v1/) | Optimization | Conjecture |
| [FRL-796](questions/FRL-796/v1/) | [Can a single hybrid RL algorithm simultaneously beat offline-only and online-only minimax rates without single-policy concentrability, and are optimism and pessimism strictly beneficial?](questions/FRL-796/v1/) | Learning theory | Conjecture |
| [FRL-797](questions/FRL-797/v1/) | [What structural conditions are necessary for pretrained value adaptation, and can online adaptation avoid linear misspecification regret and close the dH scaling gap?](questions/FRL-797/v1/) | Learning theory | Open question |
| [FRL-798](questions/FRL-798/v1/) | [What is the tight consistency–robustness Pareto frontier for learning-augmented RL with untrusted value or structural advice under function approximation?](questions/FRL-798/v1/) | Exploration | Open question |
| [FRL-799](questions/FRL-799/v1/) | [What is the exact query complexity and structural capacity dimension of Test-Time Training for approximate sampling from tilted sequence distributions?](questions/FRL-799/v1/) | Learning theory | [Lean submission](solutions/FRL-799/v1/) |
| [FRL-800](questions/FRL-800/v1/) | [What is the sharp horizon–particle frontier, N-rate, and weaker-than-χ^2 accuracy law for parallel particle filtering with imperfect process verifiers?](questions/FRL-800/v1/) | Exploration | Open question |
| [FRL-801](questions/FRL-801/v1/) | [What distribution-level threshold separates multi-class finite-sample convergence from class collapse in unsupervised Test-Time Adaptation, and does momentum accelerate recovery?](questions/FRL-801/v1/) | Optimization | Open question |
| [FRL-802](questions/FRL-802/v1/) | [What governs the stability–expressivity–capacity frontier and silent rank collapse of deep Test-Time-Training memory layers with momentum and nonconvex inner losses?](questions/FRL-802/v1/) | Representation learning | Open question |
| [FRL-803](questions/FRL-803/v1/) | [What is the exact parallel-versus-sequential test-time compute frontier for bounded-depth Transformers and sequential reward-filtered inference?](questions/FRL-803/v1/) | Learning theory | Open question |
| [FRL-804](questions/FRL-804/v1/) | [What coupled phase-transition threshold separates stable learning from collapse in label-free majority-voting Test-Time RL, and how can adaptive TTRL be certified anytime?](questions/FRL-804/v1/) | Optimization | Open question |
| [FRL-805](questions/FRL-805/v1/) | [When do non-convex neural optimization dynamics achieve coherence-based Bregman self-improvement, and how does generator-invariant rigidity extend to general convex sets?](questions/FRL-805/v1/) | Learning theory | [Lean submission](solutions/FRL-805/v1/) |
| [FRL-806](questions/FRL-806/v1/) | [What are the arbitrary-query lower bounds, neural representation dynamics, and generator–verifier compute laws for amortized self-improvement?](questions/FRL-806/v1/) | Learning theory | Open question |
| [FRL-807](questions/FRL-807/v1/) | [Does gradient flow on multi-layer non-looped, small-context looped, or softmax Transformers globally converge to multi-step in-context gradient descent with test-time loop extrapolation?](questions/FRL-807/v1/) | Optimization | Open question |
| [FRL-808](questions/FRL-808/v1/) | [What governs the end-to-end nonlinear ICL-versus-TTT separation and trajectory-level Bayes-optimal test-time adaptation beyond frozen kernels?](questions/FRL-808/v1/) | Learning theory | Open question |
| [FRL-809](questions/FRL-809/v1/) | [Can random-order continual linear classification, convex POCS, and smooth interpolating last-iterate SGD achieve a logarithm-free O(1/k) rate?](questions/FRL-809/v1/) | Optimization | [Lean submission](solutions/FRL-809/v1/) |
| [FRL-810](questions/FRL-810/v1/) | [How do deep network architectures determine the regularity moduli and non-exponential-in-depth convergence basins of continual learning in homogeneous DNNs?](questions/FRL-810/v1/) | Optimization | Open question |
| [FRL-811](questions/FRL-811/v1/) | [Does any O(D^2)-memory quadratic weighting scheme prevent forgetting in continual linear classification, and what is the exact implicit bias of early-stopped continual gradient flow?](questions/FRL-811/v1/) | Learning theory | [Lean submission](solutions/FRL-811/v1/) |
| [FRL-812](questions/FRL-812/v1/) | [What are the necessary and sufficient task-subspace geometric conditions for sample replay to reduce rather than increase forgetting in continual linear regression?](questions/FRL-812/v1/) | Learning theory | [Lean submission](solutions/FRL-812/v1/) |
| [FRL-813](questions/FRL-813/v1/) | [Does weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) force memory growth with the task count T under a finite-precision bit model?](questions/FRL-813/v1/) | Learning theory | [Lean submission](solutions/FRL-813/v1/) |
| [FRL-814](questions/FRL-814/v1/) | [What is the minimax memory–accuracy frontier for improper continual feature extraction with shared nonlinear representations?](questions/FRL-814/v1/) | Representation learning | Open question |
| [FRL-815](questions/FRL-815/v1/) | [Is the matrix-PSD condition necessary for zero incrementality loss in capacity-constrained LQG continual learning, and what is the optimal low-capacity rate-distortion and continual-RL frontier?](questions/FRL-815/v1/) | Learning theory | [Lean submission](solutions/FRL-815/v1/) |
| [FRL-816](questions/FRL-816/v1/) | [Can a parameter-free algorithm attain minimax-optimal dynamic regret in infinite-horizon average-reward non-stationary MDPs when L, Δ, and D_max are all simultaneously unknown?](questions/FRL-816/v1/) | Exploration | Open question |
| [FRL-817](questions/FRL-817/v1/) | [Can model-free Natural Actor-Critic attain the minimax Õ(Δ_T^(1/3) T^(2/3)) dynamic regret in non-stationary average-reward MDPs?](questions/FRL-817/v1/) | Optimization | Conjecture |
| [FRL-818](questions/FRL-818/v1/) | [Can a state-space-free poly(d, H, A, K)-time algorithm attain minimax-optimal dynamic regret in adversarial linear mixture MDPs with unknown transitions?](questions/FRL-818/v1/) | Exploration | Open question |
| [FRL-819](questions/FRL-819/v1/) | [Under SETH, does dynamic ε-value maintenance under local updates in linear or function-approximation MDPs require near-linear-in-d amortized update time?](questions/FRL-819/v1/) | Planning | Conjecture |
| [FRL-820](questions/FRL-820/v1/) | [Can non-stationary MDPs with general function approximation achieve the sharp L^(1/3) variation-budget exponent without knowing local transition variations?](questions/FRL-820/v1/) | Exploration | Open question |
| [FRL-821](questions/FRL-821/v1/) | [Are Xiao's strong gradient-mapping domination and the proximal Polyak–Łojasiewicz condition mutually equivalent, and what quantitative gradient dominance holds in finite-horizon MDPs?](questions/FRL-821/v1/) | Optimization | [Lean submission](solutions/FRL-821/v1/) |
| [FRL-822](questions/FRL-822/v1/) | [Can computationally tractable parametric Policy Mirror Descent overcome contextual coupling for deterministic and implicit generative (diffusion) policies?](questions/FRL-822/v1/) | Optimization | Open question |
| [FRL-823](questions/FRL-823/v1/) | [Does single-timescale Actor-Critic admit an explicit O(μ^(−1)/√t) discrete-time Lyapunov function, and can first-order single-loop PG achieve Õ(ε^(−2)) global sample complexity without uniform Fisher non-degeneracy?](questions/FRL-823/v1/) | Optimization | Conjecture |
| [FRL-824](questions/FRL-824/v1/) | [Does online actor–critic coupling induce a persistent finite-width bias across NTK-to-mean-field scalings β in (1/2, 1], and what are the optimal layerwise scalings for deep neural Actor-Critic?](questions/FRL-824/v1/) | Optimization | Conjecture |
| [FRL-825](questions/FRL-825/v1/) | [Does standard unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no explicit KL trust region converge globally, and what is its sharp closed-loop stability boundary?](questions/FRL-825/v1/) | Optimization | [Lean submission](solutions/FRL-825/v1/) |
| [FRL-826](questions/FRL-826/v1/) | [What is the minimax horizon–group-size–staleness frontier for synchronous and asynchronous GRPO under trajectory versus token importance correction and finite-G normalization bias?](questions/FRL-826/v1/) | Optimization | [Lean submission](solutions/FRL-826/v1/) |
| [FRL-827](questions/FRL-827/v1/) | [What first-principles theory governs the entropy–performance law, optimal entropy trajectory, and pass-at-1 versus pass-at-k inversion and support-expansion frontier in RLVR?](questions/FRL-827/v1/) | Exploration | [Lean submission](solutions/FRL-827/v1/) |
| [FRL-828](questions/FRL-828/v1/) | [When do target networks alone (η = 0) overcome the deadly triad, is the truncated projected Bellman fixed point unique, and can finite-sample DQN converge without Bellman completeness?](questions/FRL-828/v1/) | Optimization | [Lean submission](solutions/FRL-828/v1/) |
| [FRL-829](questions/FRL-829/v1/) | [Under Asadi et al.'s changing-objective optimization paradigm for TD, does semi-gradient TD enjoy free monotonic residual descent, and how does it extend to stochastic K-step and non-convex neural TD?](questions/FRL-829/v1/) | Optimization | [Lean submission](solutions/FRL-829/v1/) |
| [FRL-830](questions/FRL-830/v1/) | [Can standard Q-learning with overestimation bias admit multiple non-optimal approximate fixed points, and what is the finite-time sample complexity of correlated Clipped Double Q-learning?](questions/FRL-830/v1/) | Optimization | Open question |
| [FRL-831](questions/FRL-831/v1/) | [Can finite-width, discrete-time stochastic neural TD and soft Q-learning converge with vanishing noise bias in the mean-field regime and provably beat NTK on general MDPs?](questions/FRL-831/v1/) | Representation learning | Open question |
| [FRL-832](questions/FRL-832/v1/) | [What is the optimal instance-dependent sample complexity for finding an ε-approximate Nash equilibrium in general noisy two-player zero-sum matrix games?](questions/FRL-832/v1/) | Learning theory | Open question |
| [FRL-833](questions/FRL-833/v1/) | [Does Online Sabotaged Shortest Path admit a polynomial-time collapsed algorithm with low specialist regret?](questions/FRL-833/v1/) | Optimization | [Lean submission](solutions/FRL-833/v1/) |
| [FRL-834](questions/FRL-834/v1/) | [Must every non-adaptive stochastic approximation algorithm query suboptimal iterates infinitely often?](questions/FRL-834/v1/) | Optimization | [Lean submission](solutions/FRL-834/v1/) |
| [FRL-835](questions/FRL-835/v1/) | [What is the optimal gap-dependent pseudo-regret for stochastic decision-theoretic online learning under pure ε-differential privacy?](questions/FRL-835/v1/) | Learning theory | [Lean submission](solutions/FRL-835/v1/) |
| [FRL-836](questions/FRL-836/v1/) | [Can fixed-confidence pure exploration match Theorem 33.5 in finite time without ad-hoc forced exploration, and what characterizes instance-dependent simple regret?](questions/FRL-836/v1/) | Exploration | [Lean submission](solutions/FRL-836/v1/) |
| [FRL-837](questions/FRL-837/v1/) | [Can local policy optimization under unknown transitions achieve first-order best-of-both-worlds regret and eliminate the comparator corruption penalty C(π)?](questions/FRL-837/v1/) | Exploration | Open question |
| [FRL-838](questions/FRL-838/v1/) | [What is the optimal non-asymptotic sample complexity of partially observed linear system identification under process noise, and how do weighted subspace realizations compare?](questions/FRL-838/v1/) | Partial observability | Open question |
| [FRL-839](questions/FRL-839/v1/) | [What is the exact system-theoretic parameter dependence in finite-sample adaptive LQR regret?](questions/FRL-839/v1/) | Optimization | [Lean submission](solutions/FRL-839/v1/) |
| [FRL-840](questions/FRL-840/v1/) | [What are the sharp horizon, localized-cost, and minimax lower bounds for the Kernelized Nonlinear Regulator, and can PE-free adaptive nonlinear control produce admissible disturbances?](questions/FRL-840/v1/) | Optimization | Conjecture |
| [FRL-841](questions/FRL-841/v1/) | [Can constrained nonlinear Model Predictive Control with learned dynamics simultaneously guarantee recursive feasibility, reference-free terminal design, and tight dynamic regret?](questions/FRL-841/v1/) | Planning | Open question |

Open questions and conjectures reflect a dated literature search. A conjecture includes a proposed answer by the original authors. A preprint claim means that a public manuscript reports an answer under the recorded assumptions and proof review is pending. Further evidence may change any label.

The [reward learning guide](https://frontierrltheory.com/paths.html#reward-learning) groups questions on incomplete supervision, reward noise and reward hacking. [FRL-295](questions/FRL-295/v2/) records an external AI-generated claim about KL-regularized planning. The report addresses the narrower linear-inequality question, while the authors’ broader regularization problem extends beyond that case. Its source digest covers the raw Markdown file in the cited commit. Schema 1 treats that unpaginated report as one document, with a section in the evidence locator.

[Full edition ZIP](https://frontierrltheory.com/downloads/frontierrl-2026.36.zip) · [Latest complete JSON](https://frontierrltheory.com/downloads/catalogue.json) · [Question index](data/catalogue.json) · [Complete BibTeX](https://frontierrltheory.com/downloads/sources.bib) · [Part 1](data/sources.bib) · [Part 2](data/sources-02.bib) · [Part 3](data/sources-03.bib) · [Verification](VERIFICATION.md) · [Contributing](CONTRIBUTING.md)

Joining the BibTeX parts in order with one blank line between them reproduces the complete download. The ZIP includes the complete schema 1 catalogue. From edition 2026.7, the GitHub index uses schema 2. It lists each question’s path and SHA-256 digest alongside the digest of the complete catalogue. Every revision and its sources remain available in this repository.

To reconstruct the complete JSON offline, read the indexed files in order, collect each `question` into `questions` and merge their `sources` by key into `papers`. Use `schema` 1 with the index’s `edition` and `as_of`. Serialize as compact UTF-8 JSON with sorted object keys, unescaped Unicode and one final newline.
