# FrontierRL solutions

[Questions](../README.md#questions) · [Submission records](../data/submissions.json) · [Verification](../VERIFICATION.md)

These submissions include partial results and answers under explicit assumptions. Lean checked the named propositions. Each article identifies the questions that remain open. **Human technical review is pending.** Each entry separates the result from prior work and identifies the scope of the formal proof. We make no claim of priority.

[**FRL-014 · Sharp memory bounds for partially observed control**](FRL-014/v1/) · Proof

Yes. A controller can need on the order of (log K)² bits even if each observation reveals the state with probability at least 99%. At perfect sensing, the current observation and clock suffice.

[One-pager](FRL-014/v1/summary.md) · [Paper](FRL-014/v1/manuscript.md) · [Lean](FRL-014/v1/lean/Solution.lean) · [Prior work](FRL-014/v1/review/literature.md)

[**FRL-022 · An exploration threshold for QV-learning**](FRL-022/v1/) · Disproof

No. In a three-state game, both tables converge but the greedy policy can be wrong. With the same visit-count step on both updates, changing only how fast exploration decays reverses the learned preference.

[One-pager](FRL-022/v1/summary.md) · [Paper](FRL-022/v1/manuscript.md) · [Lean](FRL-022/v1/lean/Solution.lean) · [Prior work](FRL-022/v1/review/literature.md)

[**FRL-023 · A Q-learning lower bound for every predetermined scalar schedule**](FRL-023/v1/) · Proof

No. On one three-state model per discount, every predetermined shared schedule incurs worst-case mean squared value error at least cD⁴/T for T ≥ D², where D = 1/(1 − γ).

[One-pager](FRL-023/v1/summary.md) · [Paper](FRL-023/v1/manuscript.md) · [Lean](FRL-023/v1/lean/Solution.lean) · [Prior work](FRL-023/v1/review/literature.md)

[**FRL-024 · Modified cross-entropy converges in value with arbitrary greedy ties**](FRL-024/v1/) · Proof

No. With exact evaluation and a divergent sum of nonnegative weights at each state, action values converge to the optimum even when the selected greedy action keeps changing.

[One-pager](FRL-024/v1/summary.md) · [Paper](FRL-024/v1/manuscript.md) · [Lean](FRL-024/v1/lean/Solution.lean) · [Prior work](FRL-024/v1/review/literature.md)

[**FRL-025 · Six states separate row mixing from singular concentration**](FRL-025/v1/) · Disproof

No. Six-state chains can mix exactly in three steps with a one-step squared row norm of 2 and arbitrarily large two-step singular concentration.

[One-pager](FRL-025/v1/summary.md) · [Paper](FRL-025/v1/manuscript.md) · [Lean](FRL-025/v1/lean/Solution.lean) · [Prior work](FRL-025/v1/review/literature.md)

[**FRL-026 · Recovering both encoders from present observations**](FRL-026/v1/) · Characterization

A sphere fits exactly when a common matrix turns selected rows of the log density ratio and their correlations into valid encoders. The law fixes the dimension. A finite successor alphabet rules out an exact fit.

[One-pager](FRL-026/v1/summary.md) · [Paper](FRL-026/v1/manuscript.md) · [Lean](FRL-026/v1/lean/Solution.lean) · [Prior work](FRL-026/v1/review/literature.md)

[**FRL-027 · Linear regret from a rolling successor-feature window**](FRL-027/v1/) · Disproof

No. In a three-step example with one reward feature, replanning loses 1/32 per episode. A rolling forecast counts a payoff beyond the reset.

[One-pager](FRL-027/v1/summary.md) · [Paper](FRL-027/v1/manuscript.md) · [Lean](FRL-027/v1/lean/Solution.lean) · [Prior work](FRL-027/v1/review/literature.md)

[**FRL-030 · Greedy improvement can fail after repeated excursions**](FRL-030/v1/) · Disproof

Yes. A four-state example makes the unique greedy policy worse than the baseline for any interior choice of discount and switching probabilities. Even the target can be uniquely greedy at the baseline.

[One-pager](FRL-030/v1/summary.md) · [Paper](FRL-030/v1/manuscript.md) · [Lean](FRL-030/v1/lean/Solution.lean) · [Prior work](FRL-030/v1/review/literature.md)

[**FRL-031 · One policy cannot match the whole arrival curve at the single-deadline rate**](FRL-031/v1/) · Disproof

No. Even with known dynamics, one policy learned from N full demonstrations can miss a point on the expert’s arrival curve by order (log N)/N in expectation.

[One-pager](FRL-031/v1/summary.md) · [Paper](FRL-031/v1/manuscript.md) · [Lean](FRL-031/v1/lean/Solution.lean) · [Prior work](FRL-031/v1/review/literature.md)

[**FRL-032 · A two-state lower bound for maximum likelihood imitation**](FRL-032/v1/) · Disproof

No. Even with just two policies, maximum likelihood can pick the worse one with constant probability after H² expert demonstrations. The gap in expected return stays bounded away from zero.

[One-pager](FRL-032/v1/summary.md) · [Paper](FRL-032/v1/manuscript.md) · [Lean](FRL-032/v1/lean/Solution.lean) · [Prior work](FRL-032/v1/review/literature.md)

[**FRL-033 · When predicting actions preserves control**](FRL-033/v1/) · Characterization

When actions are sampled independently of state, try merging each pair that responds differently to an action. Every optimum preserves control exactly when each such merger changes an action posterior. A second test covers arbitrary behavior policies.

[One-pager](FRL-033/v1/summary.md) · [Paper](FRL-033/v1/manuscript.md) · [Lean](FRL-033/v1/lean/Solution.lean) · [Prior work](FRL-033/v1/review/literature.md)

[**FRL-034 · An exact test for control after passive prediction**](FRL-034/v1/) · Characterization

With enough codes, every maximizer preserves all optimal action values exactly when states with matching forward and reverse predictions also match under each action.

[One-pager](FRL-034/v1/summary.md) · [Paper](FRL-034/v1/manuscript.md) · [Lean](FRL-034/v1/lean/Solution.lean) · [Prior work](FRL-034/v1/review/literature.md)

[**FRL-051 · Learning an expert’s rewards after accounting for luck**](FRL-051/v1/) · Proof

Yes. A preliminary fit helps separate random outcomes from the expert’s choices. With known dynamics and enough demonstrations, a corrected convex fit reaches the requested error rate.

[One-pager](FRL-051/v1/summary.md) · [Paper](FRL-051/v1/manuscript.md) · [Lean](FRL-051/v1/lean/Solution.lean) · [Prior work](FRL-051/v1/review/literature.md)

[**FRL-052 · A cubic horizon bound for offline learning**](FRL-052/v1/) · Proof

Yes. With strong feature coverage, least squares can reuse every recorded game. The leading episode cost grows at most cubically with the horizon, up to logarithms.

[One-pager](FRL-052/v1/summary.md) · [Paper](FRL-052/v1/manuscript.md) · [Lean](FRL-052/v1/lean/Solution.lean) · [Prior work](FRL-052/v1/review/literature.md)

[**FRL-054 · Choosing terminal scores is NP-hard with three decisions**](FRL-054/v1/) · Proof

Yes. Choosing the best scores is NP-hard even with three decisions, two actions and a two-step preview. One score table must resolve competing comparisons across the game.

[One-pager](FRL-054/v1/summary.md) · [Paper](FRL-054/v1/manuscript.md) · [Lean](FRL-054/v1/lean/Solution.lean) · [Prior work](FRL-054/v1/review/literature.md)

[**FRL-068 · How much data reveals the long-run variance of rewards?**](FRL-068/v1/) · Lower bounds

The cost jumps at three states. With Poisson norm at most one and a gap floor a satisfying aS ≤ 1/8, accuracy ε ≤ 2⁻¹⁸ costs order 1/ε² transitions on two states and 1/(aε²) from three states on.

[One-pager](FRL-068/v1/summary.md) · [Paper](FRL-068/v1/manuscript.md) · [Lean](FRL-068/v1/lean/Solution.lean) · [Prior work](FRL-068/v1/review/literature.md)

[**FRL-070 · Must greedy preference learning pay an exponential cost?**](FRL-070/v1/) · Lower bound

Yes. With a fixed reference sampler, just three actions and two possible preference models can force an exponential cost. Even breaking every likelihood tie in favor of the truth cannot prevent it.

[One-pager](FRL-070/v1/summary.md) · [Paper](FRL-070/v1/manuscript.md) · [Lean](FRL-070/v1/lean/Solution.lean) · [Prior work](FRL-070/v1/review/literature.md)

[**FRL-084 · Efficient control from one score per episode**](FRL-084/v1/) · Proof

Yes. A learner can match the optimal leading regret rate in polynomial time after a large polynomial startup. Lean checks the regret bound. The bit-time proof is written.

[One-pager](FRL-084/v1/summary.md) · [Paper](FRL-084/v1/manuscript.md) · [Lean](FRL-084/v1/lean/Solution.lean) · [Prior work](FRL-084/v1/review/literature.md)

[**FRL-086 · A test for stable but suboptimal predictive features**](FRL-086/v1/) · Characterization

A worse feature space is stable exactly when every action preserves it and each retained eigenvalue profile has a larger dot product with itself than with any distinct omitted profile.

[One-pager](FRL-086/v1/summary.md) · [Paper](FRL-086/v1/manuscript.md) · [Lean](FRL-086/v1/lean/Solution.lean) · [Prior work](FRL-086/v1/review/literature.md)

[**FRL-158 · Can the same local shortcut help on one map and hurt on another?**](FRL-158/v1/) · Construction

Yes. At every observation radius, two trees of equal size can look identical around the start and shortcut endpoints, yet the edge speeds up coverage on one and slows it down on the other. Even their degree counts can agree.

[One-pager](FRL-158/v1/summary.md) · [Paper](FRL-158/v1/manuscript.md) · [Lean](FRL-158/v1/lean/Solution.lean) · [Prior work](FRL-158/v1/review/literature.md)

[**FRL-194 · A three-step cycle in ordinary cross-entropy policy updates**](FRL-194/v1/) · Disproof

No. In a six-state example, the best action changes at every step. After three updates the logits and exact action values return to where they started. Every state receives positive weight and has a unique optimal action.

[One-pager](FRL-194/v1/summary.md) · [Paper](FRL-194/v1/manuscript.md) · [Lean](FRL-194/v1/lean/Solution.lean) · [Prior work](FRL-194/v1/review/literature.md)

[**FRL-202 · The value of a second well-sampled arm**](FRL-202/v1/) · Proof

Two tests on expected arm counts give the minimax loss up to logarithmic factors. With two winners among three arms, shifting samples between the two most common arms can turn a vanishing loss into a permanent error.

[One-pager](FRL-202/v1/summary.md) · [Paper](FRL-202/v1/manuscript.md) · [Lean](FRL-202/v1/lean/Solution.lean) · [Prior work](FRL-202/v1/review/literature.md)

[**FRL-275 · When hindsight training forgets a goal**](FRL-275/v1/) · Disproof

No. With arbitrarily small transition noise, every accumulation point of the policy chooses the wrong switch at one command. At zero noise the agent learns the right switch in one update. The average score from the original starts still approaches the optimum.

[One-pager](FRL-275/v1/summary.md) · [Paper](FRL-275/v1/manuscript.md) · [Lean](FRL-275/v1/lean/Solution.lean) · [Prior work](FRL-275/v1/review/literature.md)

[**FRL-276 · Local sampling bounds for truncated successor representations**](FRL-276/v1/) · Proof

Yes. With known positive invariant weights, a singular value gap and enough independent samples per state, the sampling penalty need only compare neighbors. In a corridor, this can replace an exponential factor by a constant.

[One-pager](FRL-276/v1/summary.md) · [Paper](FRL-276/v1/manuscript.md) · [Lean](FRL-276/v1/lean/Solution.lean) · [Prior work](FRL-276/v1/review/literature.md)

[**FRL-302 · At which beliefs can a finite-block forgetting bound vanish?**](FRL-302/v1/) · Proof

The rate can approach zero in two ways. The occupied components can have linearly dependent word probabilities. Or a missing state can avoid every occupied joint outcome and share each of its words with a state whose joint outcomes are disjoint from its own.

[One-pager](FRL-302/v1/summary.md) · [Paper](FRL-302/v1/manuscript.md) · [Lean](FRL-302/v1/lean/Solution.lean) · [Prior work](FRL-302/v1/review/literature.md)

[**FRL-316 · When LUCB1 has a polynomial stopping tail**](FRL-316/v1/) · Disproof

No. With one 75% coin and two fair coins, the stopping time has a polynomial tail. Lower one fair coin’s chance of heads to 49% and the tail eventually falls exponentially.

[One-pager](FRL-316/v1/summary.md) · [Paper](FRL-316/v1/manuscript.md) · [Lean](FRL-316/v1/lean/Solution.lean) · [Prior work](FRL-316/v1/review/literature.md)

[**FRL-317 · Ordinary averages after adaptive Neyman allocation**](FRL-317/v1/) · Proof

Yes. With two Gaussian arms and fixed variance bounds, clipped Neyman allocation and ordinary sample means attain the local error exponent of an allocation that knows both variances.

[One-pager](FRL-317/v1/summary.md) · [Paper](FRL-317/v1/manuscript.md) · [Lean](FRL-317/v1/lean/Solution.lean) · [Prior work](FRL-317/v1/review/literature.md)

[**FRL-318 · How often does a bounded bandit keep pulling the wrong arm?**](FRL-318/v1/) · Proof

Yes. A moment of the better arm gives the exact exponent. It also predicts when rare runs make the second moment of pseudo-regret grow polynomially.

[One-pager](FRL-318/v1/summary.md) · [Paper](FRL-318/v1/manuscript.md) · [Lean](FRL-318/v1/lean/Solution.lean) · [Prior work](FRL-318/v1/review/literature.md)

[**FRL-319 · The cost of a slow duplicate test in nested UCB**](FRL-319/v1/) · Disproof

No. With three types, a duplicate can look different for so long that the learner keeps missing the best type. A second check on when to explore restores logarithmic regret.

[One-pager](FRL-319/v1/summary.md) · [Paper](FRL-319/v1/manuscript.md) · [Lean](FRL-319/v1/lean/Solution.lean) · [Prior work](FRL-319/v1/review/literature.md)

[**FRL-320 · Does full-count Maillard sampling attain optimal regret for exponential rewards?**](FRL-320/v1/) · Disproof

No. For any two distinct positive means, rare runs after a small reward from the better arm add a second logarithmic cost. Even the lower limit of regret divided by log T exceeds the optimal coefficient.

[One-pager](FRL-320/v1/summary.md) · [Paper](FRL-320/v1/manuscript.md) · [Lean](FRL-320/v1/lean/Solution.lean) · [Prior work](FRL-320/v1/review/literature.md)

[**FRL-321 · Can clipped Gaussian Thompson sampling attain both optimal regret rates?**](FRL-321/v1/) · Proof

Yes. With α = 4 and ρ = 1, clipped Gaussian scores attain the optimal worst-case rate up to initialization and the exact long-run regret coefficient. The same settings work for every number of arms and every horizon in the question.

[One-pager](FRL-321/v1/summary.md) · [Paper](FRL-321/v1/manuscript.md) · [Lean](FRL-321/v1/lean/Solution.lean) · [Prior work](FRL-321/v1/review/literature.md)

[**FRL-394 · Can every fixed emphasis decay still permit unstable average-reward TD?**](FRL-394/v1/) · Proof

Yes. For every fixed decay 0 < β < 1, one four-state example has an unstable mean update for every positive reward-rate gain. In a second example, the online estimates can diverge even with bounded traces and nearly identical policies.

[One-pager](FRL-394/v1/summary.md) · [Paper](FRL-394/v1/manuscript.md) · [Lean](FRL-394/v1/lean/Solution.lean) · [Prior work](FRL-394/v1/review/literature.md)

[**FRL-431 · Does minimax-optimal Sequential Halving retain its instance-dependent error rate?**](FRL-431/v1/) · Disproof

No. Two arms can reach the final round with certainty, yet the fresh comparison gets too few samples. The error probability stays at least 3/32 as the proposed bound tends to zero. A different allocation achieves both rates up to logarithmic factors.

[One-pager](FRL-431/v1/summary.md) · [Paper](FRL-431/v1/manuscript.md) · [Lean](FRL-431/v1/lean/Solution.lean) · [Prior work](FRL-431/v1/review/literature.md)

[**FRL-432 · Can many tied best arms give logarithm-free minimax regret?**](FRL-432/v1/) · Proof

Yes. Sampling arm labels with replacement and keeping a separate estimate for each position gives the sharp regret rate, even when almost all arms are optimal. The policy uses the known number of optimal arms.

[One-pager](FRL-432/v1/summary.md) · [Paper](FRL-432/v1/manuscript.md) · [Lean](FRL-432/v1/lean/Solution.lean) · [Prior work](FRL-432/v1/review/literature.md)

[**FRL-452 · How many eigenoptions suffice to cover every state with termination sets?**](FRL-452/v1/) · Proof

No finite library always suffices. With ternary weights and a fixed basis, every library can fail at a single state. When coverage is possible, the largest minimum grows linearly with the number of states.

[One-pager](FRL-452/v1/summary.md) · [Paper](FRL-452/v1/manuscript.md) · [Lean](FRL-452/v1/lean/Solution.lean) · [Prior work](FRL-452/v1/review/literature.md)

[**FRL-453 · Does finite-candidate TD InfoNCE fitting recover the true successor measure?**](FRL-453/v1/) · Counterexample

No. In a two-state chain with two candidates, every exact fit sequence converges to the wrong future distribution. The limiting maximum row error in ℓ₁ is 2/99.

[One-pager](FRL-453/v1/summary.md) · [Paper](FRL-453/v1/manuscript.md) · [Lean](FRL-453/v1/lean/Solution.lean) · [Prior work](FRL-453/v1/review/literature.md)

[**FRL-476 · Can a delayed-feedback bandit learn with only a few tracking slots?**](FRL-476/v1/) · Upper bound

Yes. If the current delay is announced before each play, the learner reaches the target regret bound with any positive number of tracking slots. It can run without knowing the horizon or total delay.

[One-pager](FRL-476/v1/summary.md) · [Paper](FRL-476/v1/manuscript.md) · [Lean](FRL-476/v1/lean/Solution.lean) · [Prior work](FRL-476/v1/review/literature.md)

[**FRL-484 · Does the Bayesian regret game have a value for Dirichlet-product priors?**](FRL-484/v1/) · Counterexample

No. With two states and two actions, committing to the prior first gives worst-case regret ¼. Committing to the policy first gives ½. Mixing the independent priors can erase the gap.

[One-pager](FRL-484/v1/summary.md) · [Paper](FRL-484/v1/manuscript.md) · [Lean](FRL-484/v1/lean/Solution.lean) · [Prior work](FRL-484/v1/review/literature.md)

[**FRL-494 · Can hybrid imitation retain the sample guarantee of behavior cloning?**](FRL-494/v1/) · Counterexample

No. With n demonstrations and n interactive rounds, drawing a fresh policy at each step can cost at least a quarter of the reward. Drawing once per episode from the same weights loses at most 1/(4n) on the same family.

[One-pager](FRL-494/v1/summary.md) · [Paper](FRL-494/v1/manuscript.md) · [Lean](FRL-494/v1/lean/Solution.lean) · [Prior work](FRL-494/v1/review/literature.md)

[**FRL-499 · Can we guarantee improvement after one hindsight-based greedy update?**](FRL-499/v1/) · Counterexample

No. In two rooms, the chance of being at the requested goal falls from 41/64 to 1/2 after one exact greedy update. The return drops for every positive Gaussian bandwidth.

[One-pager](FRL-499/v1/summary.md) · [Paper](FRL-499/v1/manuscript.md) · [Lean](FRL-499/v1/lean/Solution.lean) · [Prior work](FRL-499/v1/review/literature.md)

[**FRL-508 · When can a new world model break ties without reversing a ranking?**](FRL-508/v1/) · Characterization

Look for a model where every state is reachable, two policies tie and a third earns a different return. At positive discount the tie can break precisely when the policies differ and their one-step reward vectors are not the same constant vector. At zero discount no ranking changes.

[One-pager](FRL-508/v1/summary.md) · [Paper](FRL-508/v1/manuscript.md) · [Lean](FRL-508/v1/lean/Solution.lean) · [Prior work](FRL-508/v1/review/literature.md)

[**FRL-511 · Can robust policy comparison scale with feature dimension?**](FRL-511/v1/) · Upper and lower bounds

Yes. In a linear model, the learner can estimate both the center and radius of the policy comparison interval without a cost that grows with the number of states. One exploration dataset per expert environment can serve both endpoints.

[One-pager](FRL-511/v1/summary.md) · [Paper](FRL-511/v1/manuscript.md) · [Lean](FRL-511/v1/lean/Solution.lean) · [Prior work](FRL-511/v1/review/literature.md)

[**FRL-518 · How many comparisons are needed to rank items with several noisy judges?**](FRL-518/v1/) · Matching bounds

The cost at a fixed instance is governed, up to logarithms, by the best way to distinguish each pair of neighbors. Even a near tie can be cheap if the two items perform very differently against a third.

[One-pager](FRL-518/v1/summary.md) · [Paper](FRL-518/v1/manuscript.md) · [Lean](FRL-518/v1/lean/Solution.lean) · [Prior work](FRL-518/v1/review/literature.md)

[**FRL-520 · Can paid-feedback bandits learn logarithmically without a rare-context penalty?**](FRL-520/v1/) · Upper and lower bounds

Yes. With a fixed positive query price, one rule achieves logarithmic expected regret for fixed losses with a gap and a worst-case rate of T²ᐟ³ against an oblivious adversary. The constants stay uniform as the rarest context becomes less likely.

[One-pager](FRL-520/v1/summary.md) · [Paper](FRL-520/v1/manuscript.md) · [Lean](FRL-520/v1/lean/Solution.lean) · [Prior work](FRL-520/v1/review/literature.md)

[**FRL-523 · Which tied actions keep positive probability under softmax gradient flow?**](FRL-523/v1/) · Characterization

When at least one action pays less, only the reward maximizers with the highest initial logit survive. They split the limiting probability equally. Even a tiny lead can decide the outcome.

[One-pager](FRL-523/v1/summary.md) · [Paper](FRL-523/v1/manuscript.md) · [Lean](FRL-523/v1/lean/Solution.lean) · [Prior work](FRL-523/v1/review/literature.md)

[**FRL-524 · Can rewards be recovered from dynamic choices without exponential horizon cost?**](FRL-524/v1/) · Lower and upper bounds

No. Two rewards can differ by one even when exponentially many demonstrations look the same. The sharp exponential factor in the stated reward error bound is exp(H/2).

[One-pager](FRL-524/v1/summary.md) · [Paper](FRL-524/v1/manuscript.md) · [Lean](FRL-524/v1/lean/Solution.lean) · [Prior work](FRL-524/v1/review/literature.md)

[**FRL-566 · Can five feedback batches force a regret penalty with exponent 7/4?**](FRL-566/v1/) · Lower bound

Yes. Five imposed batches can force a penalty of order α^(7/4) relative to the sum of inverse gaps. Allowing more arms and batches gives a quadratic lower bound.

[One-pager](FRL-566/v1/summary.md) · [Paper](FRL-566/v1/manuscript.md) · [Lean](FRL-566/v1/lean/Solution.lean) · [Prior work](FRL-566/v1/review/literature.md)

[**FRL-567 · Can censored budget allocation attain logarithmic regret?**](FRL-567/v1/) · Matching bounds

Yes. With known power curves and positive reward means, expected regret grows at most logarithmically. A two-task family gives a matching worst-case rate even with full reward feedback.

[One-pager](FRL-567/v1/summary.md) · [Paper](FRL-567/v1/manuscript.md) · [Lean](FRL-567/v1/lean/Solution.lean) · [Prior work](FRL-567/v1/review/literature.md)

[**FRL-568 · Can a learner choose batches as efficiently with many arms as with two?**](FRL-568/v1/) · Upper bound

Yes. A learner that chooses when to see rewards can keep the same horizon factor as in the two-arm result. One constant works for any number of arms and every batch limit from 1 to T.

[One-pager](FRL-568/v1/summary.md) · [Paper](FRL-568/v1/manuscript.md) · [Lean](FRL-568/v1/lean/Solution.lean) · [Prior work](FRL-568/v1/review/literature.md)

[**FRL-571 · Does coverage of short histories make passive evaluation stable?**](FRL-571/v1/) · Counterexample

No. Two reward models can be exponentially hard to distinguish in a log even when the logger covers every triple. The target policy earns at least 1/12 more in one model than the other.

[One-pager](FRL-571/v1/summary.md) · [Paper](FRL-571/v1/manuscript.md) · [Lean](FRL-571/v1/lean/Solution.lean) · [Prior work](FRL-571/v1/review/literature.md)

[**FRL-572 · How much does an evaluator’s short-term memory cost the learner?**](FRL-572/v1/) · Matching bounds

When the memory window spans the horizon, regret grows as the cube root of T² log T for fixed gaps and arm count. The proof gives matching bounds for every window size.

[One-pager](FRL-572/v1/summary.md) · [Paper](FRL-572/v1/manuscript.md) · [Lean](FRL-572/v1/lean/Solution.lean) · [Prior work](FRL-572/v1/review/literature.md)

[**FRL-579 · Does one label per item always pick the better binary classifier more often?**](FRL-579/v1/) · Proof

Yes. One label per fresh item beats a fixed odd group size above one at every matched budget in the binary model. This extends the earlier GameSetMatch case. In the broader vote model, the guarantee holds through 80% disagreement and this cap is sharp.

[One-pager](FRL-579/v1/summary.md) · [Paper](FRL-579/v1/manuscript.md) · [Lean](FRL-579/v1/lean/Solution.lean) · [Prior work](FRL-579/v1/review/literature.md)

[**FRL-580 · How fast does averaged TD approach its limiting Gaussian law?**](FRL-580/v1/) · Sharp rate

The Gaussian approximation error is of order T⁻¹⁄⁴ at step exponent 3/4. A shift from successive updates and a change in the approximating Gaussian’s covariance determine the leading constant. Balancing the two contributions comes within 8.9% of the optimum over fixed positive coefficients when both effects are present.

[One-pager](FRL-580/v1/summary.md) · [Paper](FRL-580/v1/manuscript.md) · [Lean](FRL-580/v1/lean/Solution.lean) · [Prior work](FRL-580/v1/review/literature.md)

[**FRL-581 · Are complete return cycles enough for optimal variance estimation?**](FRL-581/v1/) · Matching bounds

Yes. Complete return cycles attain the best worst-case order of mean squared error. With n transitions and a bound h on the expected time to hit or return to the chosen state, that order is the smaller of h² and h³/n.

[One-pager](FRL-581/v1/summary.md) · [Paper](FRL-581/v1/manuscript.md) · [Lean](FRL-581/v1/lean/Solution.lean) · [Prior work](FRL-581/v1/review/literature.md)

[**FRL-590 · Can repeated votes reveal the better rater without any ground truth?**](FRL-590/v1/) · Matching bounds

Yes. Repeated binary reports allow sublinear expected ranking loss at every fixed positive Poisson intensity. When that intensity falls with the number of items, the minimax expected loss per item vanishes exactly when the intensity times the square root of the item count diverges.

[One-pager](FRL-590/v1/summary.md) · [Paper](FRL-590/v1/manuscript.md) · [Lean](FRL-590/v1/lean/Solution.lean) · [Prior work](FRL-590/v1/review/literature.md)

[**FRL-591 · Can weak coverage amplify corrupted comparisons by its inverse?**](FRL-591/v1/) · Matching bounds

Yes. A fraction α of altered labels can cause policy loss of order α divided by coverage ξ. With two features and diameter one, the limiting loss has slope two in α/ξ at zero and saturates at one half.

[One-pager](FRL-591/v1/summary.md) · [Paper](FRL-591/v1/manuscript.md) · [Lean](FRL-591/v1/lean/Solution.lean) · [Prior work](FRL-591/v1/review/literature.md)

**Model design** · OpenAI (Codex, GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

The research record for each submission gives the available model attribution.

[**FRL-220 · Can adaptive level sampling make the final policy nearly stationary?**](FRL-220/v1/) · Disproof

No. An explicit smooth rational one-dimensional witness q(x) = x^2 / (4(1+x^2)) escapes into (5/16, 1/2] with |Phi'(x_K)| > 1/5 for every choice of step sizes, batch sizes, and horizon.

[One-pager](FRL-220/v1/summary.md) · [Paper](FRL-220/v1/manuscript.md) · [Lean](FRL-220/v1/lean/Solution.lean) · [Prior work](FRL-220/v1/review/literature.md)

[**FRL-440 · Can naive Q-learning converge with long traces and persistent exploration?**](FRL-440/v1/) · Proof

Yes. Exact naive Q(lambda) control converges geometrically to Q* on every finite discounted MDP for all lambda in [0, 1] whenever the persistent off-policy L1 mismatch satisfies lambda gamma epsilon < 2(1 - gamma)^2 (1 - lambda gamma).

[One-pager](FRL-440/v1/summary.md) · [Paper](FRL-440/v1/manuscript.md) · [Lean](FRL-440/v1/lean/Solution.lean) · [Prior work](FRL-440/v1/review/literature.md)

[**FRL-443 · Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?**](FRL-443/v1/) · Disproof

No. A single universal 4-state, 2-action deterministic MDP with zero-mean period-2 evaluation errors refutes signed error cancellation for every finite evaluation depth m >= 2 (whereas m = 1 converges).

[One-pager](FRL-443/v1/summary.md) · [Paper](FRL-443/v1/manuscript.md) · [Lean](FRL-443/v1/lean/Solution.lean) · [Prior work](FRL-443/v1/review/literature.md)

[**FRL-450 · Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?**](FRL-450/v1/) · Proof

Yes. Exact finite-horizon Bayes-optimal three-arm Gaussian best-arm identification achieves exponential simple-regret decay liminf -(1/T) log R_mu(T) >= Delta_min^4 / (393216 Delta_max^2) > 0 at every pairwise-distinct mean vector, hence for Lebesgue-almost every mu in R^3.

[One-pager](FRL-450/v1/summary.md) · [Paper](FRL-450/v1/manuscript.md) · [Lean](FRL-450/v1/lean/Solution.lean) · [Prior work](FRL-450/v1/review/literature.md)

[**FRL-454 · Do TD-learned features converge to the leading transition subspace?**](FRL-454/v1/) · Disproof

No. On an explicit minimal 3-state, 2-dimensional rational upper-triangular transition matrix satisfying Assumption 1, a non-leading subspace attracts a positive-measure open set of initializations.

[One-pager](FRL-454/v1/summary.md) · [Paper](FRL-454/v1/manuscript.md) · [Lean](FRL-454/v1/lean/Solution.lean) · [Prior work](FRL-454/v1/review/literature.md)

[**FRL-455 · Can harmonic stochastic approximation match the iterated-logarithm rate?**](FRL-455/v1/) · Proof

Yes. Harmonic stochastic approximation for nonlinear nonsmooth kappa-contractions under an arbitrary norm and abstract measurable Markov noise achieves the almost-sure iterated-logarithm rate limsup n ||theta_n - theta_*||^2 / log log n <= C_* < infinity.

[One-pager](FRL-455/v1/summary.md) · [Paper](FRL-455/v1/manuscript.md) · [Lean](FRL-455/v1/lean/Solution.lean) · [Prior work](FRL-455/v1/review/literature.md)

[**FRL-456 · Can unrestricted Bellman queries beat the inverse-linear error rate?**](FRL-456/v1/) · Disproof

No. For every deterministic adaptive k-query Bellman-oracle algorithm without span restrictions, an online resisting oracle forces worst-case residual k E_k >= (1/2)(1 - 1/(k+1))^(k+1) >= 1/8 and liminf k E_k >= 1/(2e) > 0.

[One-pager](FRL-456/v1/summary.md) · [Paper](FRL-456/v1/manuscript.md) · [Lean](FRL-456/v1/lean/Solution.lean) · [Prior work](FRL-456/v1/review/literature.md)

[**FRL-468 · Can KL-UCB-Switch violate the usual finite-time UCB regret bound?**](FRL-468/v1/) · Proof

Yes. On a two-mean family with T = K^3 and n_0 = K^2, KL-UCB-Switch traps the optimal arm with probability above 1/8 when MOSS collapses, forcing a regret ratio of order K / log K -> infinity.

[One-pager](FRL-468/v1/summary.md) · [Paper](FRL-468/v1/manuscript.md) · [Lean](FRL-468/v1/lean/Solution.lean) · [Prior work](FRL-468/v1/review/literature.md)

[**FRL-478 · Can randomization halve worst-case expert mistakes to within a square-root error?**](FRL-478/v1/) · Disproof

No. An Advice-Alternation Learner gives M_D(n, k) <= 2k + 2^(n-1) - 1 while a finite-uniform involution lower bound gives M(n, k) >= k + Omega(sqrt(k ln n)), refuting M(n, k) <= (1/2) M_D(n, k) + C sqrt(M_D(n, k)) for every finite constant C.

[One-pager](FRL-478/v1/summary.md) · [Paper](FRL-478/v1/manuscript.md) · [Lean](FRL-478/v1/lean/Solution.lean) · [Prior work](FRL-478/v1/review/literature.md)

[**FRL-480 · Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?**](FRL-480/v1/) · Proof

Yes. Constant-step unprojected linear TD with a FIFO replay buffer achieves the sharper B^(-1/2) + L^(-1/2) RMS error rate, which implies the conjectured B^(-1/4) + L^(-1/4) bound.

[One-pager](FRL-480/v1/summary.md) · [Paper](FRL-480/v1/manuscript.md) · [Lean](FRL-480/v1/lean/Solution.lean) · [Prior work](FRL-480/v1/review/literature.md)

[**FRL-501 · Can repeated task cycles achieve the optimal forgetting rate?**](FRL-501/v1/) · Disproof

No. A Bloch-sphere holonomy construction on C^(2M) with a spatial cliff forces cyclic forgetting of order (T/m) ln T, refuting any universal C T / m bound.

[One-pager](FRL-501/v1/summary.md) · [Paper](FRL-501/v1/manuscript.md) · [Lean](FRL-501/v1/lean/Solution.lean) · [Prior work](FRL-501/v1/review/literature.md)

[**FRL-559 · Can a bandit ration feedback slots without knowing the horizon or delays?**](FRL-559/v1/) · Disproof

No. Multi-scale silent-execution slot clogging forces linear regret at least (1 - C/M)(1 - 1/K) T for every K >= 2 and capacity C >= 1, refuting sublinear horizon- and delay-oblivious rationing.

[One-pager](FRL-559/v1/summary.md) · [Paper](FRL-559/v1/manuscript.md) · [Lean](FRL-559/v1/lean/Solution.lean) · [Prior work](FRL-559/v1/review/literature.md)

[**FRL-582 · Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?**](FRL-582/v1/) · Disproof

No (assuming P != NP). An explicit deterministic polynomial-time Karp reduction from Exact Cover by 3-Sets establishes strong NP-hardness with an inverse-quadratic promise gap 1/(6 m^2) over all real contracts.

[One-pager](FRL-582/v1/summary.md) · [Paper](FRL-582/v1/manuscript.md) · [Lean](FRL-582/v1/lean/Solution.lean) · [Prior work](FRL-582/v1/review/literature.md)

[**FRL-437 · How quickly does cross-entropy TD approach zero successor probabilities?**](FRL-437/v1/) · Sharp rate

Cross-entropy TD successor learning exhibits four sharp rate regimes: 0, Theta(k^(-b)), Theta(k^(-2(1-b))), and Theta(k^(-min(b, 2(1-b)))) with crossover at b = 2/3, and zero successor entries always decay at Theta(k^(-2(1-b))).

[One-pager](FRL-437/v1/summary.md) · [Paper](FRL-437/v1/manuscript.md) · [Lean](FRL-437/v1/lean/Solution.lean) · [Prior work](FRL-437/v1/review/literature.md)

[**FRL-442 · Can sampled Retrace converge without commuting transition operators?**](FRL-442/v1/) · Disproof

No. On an explicit 2-state, 2-action episodic MDP with non-commuting transitions and predictable per-pair Robbins-Monro gains, sampled Retrace is trapped near a spurious Filippov sliding equilibrium at distance > 31 from Q* with probability >= 1 - epsilon.

[One-pager](FRL-442/v1/summary.md) · [Paper](FRL-442/v1/manuscript.md) · [Lean](FRL-442/v1/lean/Solution.lean) · [Prior work](FRL-442/v1/review/literature.md)

[**FRL-495 · What is the optimal number of single-state expert labels for imitation?**](FRL-495/v1/) · Matching bounds

The sharp minimax sample complexity of single-state expert imitation satisfies (1/427) Psi <= R(N, H, B, mu) <= 4 Psi with Psi = min(H, HB/N, mu H ln B / (N ln(mu + 1))) and zero polylogarithmic gap.

[One-pager](FRL-495/v1/summary.md) · [Paper](FRL-495/v1/manuscript.md) · [Lean](FRL-495/v1/lean/Solution.lean) · [Prior work](FRL-495/v1/review/literature.md)

[**FRL-500 · When does offline forward-KL learning leave the fast-rate regime?**](FRL-500/v1/) · Matching bounds

Offline forward-KL learning achieves the sharp three-regime minimax rate M = min(1, sqrt(CSA/n), eta SAC^2/n) up to logarithmic factors, leaving the fast-rate regime at the exact crossover n ~ eta^2 C^3 SA.

[One-pager](FRL-500/v1/summary.md) · [Paper](FRL-500/v1/manuscript.md) · [Lean](FRL-500/v1/lean/Solution.lean) · [Prior work](FRL-500/v1/review/literature.md)

[**FRL-506 · Can we decide the exact worst-case value across hidden environments?**](FRL-506/v1/) · Disproof

No. Deciding the exact universal worst-case threshold V_uni >= lambda across finite rational multiple-environment MDPs is undecidable (Pi_1^0-complete) already at |E| = 16 environments and |A| = 2 actions for both reachability and parity objectives.

[One-pager](FRL-506/v1/summary.md) · [Paper](FRL-506/v1/manuscript.md) · [Lean](FRL-506/v1/lean/Solution.lean) · [Prior work](FRL-506/v1/review/literature.md)

[**FRL-525 · Can exact truthfulness coexist with low regret under noisy rewards?**](FRL-525/v1/) · Disproof

No. At K = 2 under pure Gaussian noise, every truthful Nash-equilibrium mechanism (behavioral or arbitrarily correlated randomized) incurs linear regret at least Delta(1 - Delta) / (2(3 + Delta)) T (and sharp supremum Delta(1 - Delta) / (2(1 + Delta)) T).

[One-pager](FRL-525/v1/summary.md) · [Paper](FRL-525/v1/manuscript.md) · [Lean](FRL-525/v1/lean/Solution.lean) · [Prior work](FRL-525/v1/review/literature.md)

[**FRL-555 · Can one dataset serve all reward weights at quadratic horizon cost?**](FRL-555/v1/) · Proof

Yes. A single deterministic preference-free exploration-and-planning algorithm (PF-UCB-B) serves all convex reward weights simultaneously using O_tilde((min(d, S) H^2 S A / epsilon^2) + (H^2 S^2 A / epsilon)) episodes with quadratic horizon dependence.

[One-pager](FRL-555/v1/summary.md) · [Paper](FRL-555/v1/manuscript.md) · [Lean](FRL-555/v1/lean/Solution.lean) · [Prior work](FRL-555/v1/review/literature.md)

[**FRL-560 · What is the sharp confidence cost of estimating scores with several noisy judges?**](FRL-560/v1/) · Matching bounds

The sharp minimax l_p confidence cost satisfies (1/1500) Psi_{p,delta} <= Q_{p,delta} <= 5600 Psi_{p,delta} uniformly over all K, J >= 1, p in [1, infinity], and delta in (0, 1/4] in the explicit large-budget regime.

[One-pager](FRL-560/v1/summary.md) · [Paper](FRL-560/v1/manuscript.md) · [Lean](FRL-560/v1/lean/Solution.lean) · [Prior work](FRL-560/v1/review/literature.md)

[**FRL-564 · What is the sharp cost ratio for finding one verified answer?**](FRL-564/v1/) · Sharp constant

The sharp universal cost ratio for finding one verified answer is exactly C* = 2, with exact price-dependent ratio C*(g, v) = 1 + v / (g + v) for every g, v > 0.

[One-pager](FRL-564/v1/summary.md) · [Paper](FRL-564/v1/manuscript.md) · [Lean](FRL-564/v1/lean/Solution.lean) · [Prior work](FRL-564/v1/review/literature.md)

[**FRL-578 · What is the regret exponent of policy gradient with two draws per update?**](FRL-578/v1/) · Sharp rate

Both two-draw leave-one-out REINFORCE and two-draw group-mean centering obey the exact regret power law E[R_T] = Theta(T^(1 - Lambda / (K eta))) on every K-armed bandit (K >= 3) with strictly decreasing means and finite starvation constant Lambda.

[One-pager](FRL-578/v1/summary.md) · [Paper](FRL-578/v1/manuscript.md) · [Lean](FRL-578/v1/lean/Solution.lean) · [Prior work](FRL-578/v1/review/literature.md)

[**FRL-585 · Is RAW-UCB nearly minimax when related tasks share a depletion clock?**](FRL-585/v1/) · Proof

Yes. RAW-UCB is nearly minimax across all shared-depletion-clock partitions with universal constants C = 1350 and logarithmic exponent b = 2/3 (and b = 1), matching the optimal rate uniformly.

[One-pager](FRL-585/v1/summary.md) · [Paper](FRL-585/v1/manuscript.md) · [Lean](FRL-585/v1/lean/Solution.lean) · [Prior work](FRL-585/v1/review/literature.md)

[**FRL-592 · Can adaptive preference queries make the confidence cost depend on shortlist size?**](FRL-592/v1/) · Proof

Yes. A single sequential randomized preference-comparison algorithm achieves expected sample complexity O(sum_i g_i^(-2) [log(k/delta) + log log(e^e / g_i)]) with confidence cost depending on shortlist size k rather than total pool size n.

[One-pager](FRL-592/v1/summary.md) · [Paper](FRL-592/v1/manuscript.md) · [Lean](FRL-592/v1/lean/Solution.lean) · [Prior work](FRL-592/v1/review/literature.md)

[**FRL-594 · Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?**](FRL-594/v1/) · Proof

Yes. A single deterministic, path-only controller driving exact full-score Euclidean softmax REINFORCE with an exploration bonus from episode totals learns an epsilon-optimal policy with probability at least 5/6 in polynomially many episodes on every finite tabular MDP.

[One-pager](FRL-594/v1/summary.md) · [Paper](FRL-594/v1/manuscript.md) · [Lean](FRL-594/v1/lean/Solution.lean) · [Prior work](FRL-594/v1/review/literature.md)

[**FRL-140 · Can a learner predict a long computation from polylogarithmically many state labels?**](FRL-140/v1/) · Proof

Yes. Proper non-adaptive end-to-end ERM using only terminal-state queries achieves n_s = n_q <= O((1/epsilon) (d log(d T |S| / epsilon) + log(1/delta))), uniformly bounded by one degree-3 polynomial in d, log(2|S|), 1/epsilon, log(1/delta), and log(2T).

[One-pager](FRL-140/v1/summary.md) · [Paper](FRL-140/v1/manuscript.md) · [Lean](FRL-140/v1/lean/Solution.lean) · [Prior work](FRL-140/v1/review/literature.md)

[**FRL-145 · Does good coverage make clipped fine-tuning efficient?**](FRL-145/v1/) · Proof

Yes. Staged Proximal-Mirror Subspace-Tracking Clipped Ascent (SPMSCA) obeys the raw-reward clipped update rule with adaptive scalar steps and returns an epsilon-optimal policy with probability >= 1 - delta in poly(C_0, d, B_phi, B_*, 1/epsilon, log(1/delta)) samples and steps.

[One-pager](FRL-145/v1/summary.md) · [Paper](FRL-145/v1/manuscript.md) · [Lean](FRL-145/v1/lean/Solution.lean) · [Prior work](FRL-145/v1/review/literature.md)

[**FRL-177 · Which finite return statistics have exact Bellman recursions?**](FRL-177/v1/) · Sharp characterization

Unrestricted Bellman closure is equivalent to a semigroup quotient with unique affine-compatible representation; under weak or Wasserstein-p continuity every finite Bellman-closed statistic is a continuous function of finite exponential-polynomial moments, yielding a five-family scalar dichotomy.

[One-pager](FRL-177/v1/summary.md) · [Paper](FRL-177/v1/manuscript.md) · [Lean](FRL-177/v1/lean/Solution.lean) · [Prior work](FRL-177/v1/review/literature.md)

[**FRL-344 · Can independent symmetric noise reproduce two-arm Tsallis exploration?**](FRL-344/v1/) · Proof

Yes. There exists a unique symmetric Borel probability distribution D on R whose independent perturbations reproduce two-arm half-Tsallis FTRL exactly; D is infinitely divisible with a smooth even positive density and finite first moment.

[One-pager](FRL-344/v1/summary.md) · [Paper](FRL-344/v1/manuscript.md) · [Lean](FRL-344/v1/lean/Solution.lean) · [Prior work](FRL-344/v1/review/literature.md)

[**FRL-387 · Can goal-reaching regret depend only on the optimal policy's return scale?**](FRL-387/v1/) · Sharp characterization

No burn-in-free all-K bound holds (single-episode regret is Omega(R_* (S + A)) for signed rewards), whereas SM-OVO achieves minimax leading-term regret 130 R_* sqrt(S A K) Lambda_max + 102000 R_* S^2 A Lambda_max^2 depending on non-optimal horizon T_max only logarithmically.

[One-pager](FRL-387/v1/summary.md) · [Paper](FRL-387/v1/manuscript.md) · [Lean](FRL-387/v1/lean/Solution.lean) · [Prior work](FRL-387/v1/review/literature.md)

[**FRL-139 · What does a learner lose when it sees only the exact episode total?**](FRL-139/v1/) · Sharp characterization

No. Exact episode-total feedback cannot match the step-labeled O_tilde(H sqrt(C log(|M|/delta) / n)) rate uniformly: the exact minimax rate is Theta_tilde(min(H, H sqrt(C log(|M|/delta)/n) + H^(3/2) C log(|M|/delta)/n)) with sharp uniform exponent alpha* = 5/4.

[One-pager](FRL-139/v1/summary.md) · [Paper](FRL-139/v1/manuscript.md) · [Lean](FRL-139/v1/lean/Solution.lean) · [Prior work](FRL-139/v1/review/literature.md)

[**FRL-160 · Can exploration before seeing any rewards avoid a burn-in cost?**](FRL-160/v1/) · Proof

Yes. Unified Monotone Bernstein Q-Learning with dyadic bucketing and two-fold subsampling VI-LCB achieves reward-agnostic exploration in at most 1.5e12 (S A H^3 / epsilon^2) ln^2(eH) ln^2(SAHM / (epsilon delta)) total episodes with zero burn-in cost.

[One-pager](FRL-160/v1/summary.md) · [Paper](FRL-160/v1/manuscript.md) · [Lean](FRL-160/v1/lean/Solution.lean) · [Prior work](FRL-160/v1/review/literature.md)

[**FRL-330 · How does minimax regret depend on the number of structured arms?**](FRL-330/v1/) · Proof

Yes. For every d >= 2 and d <= K <= 2^d, there exists a fixed full-rank K-arm set X in R^d such that liminf_{T -> infinity} R(d, K, T) / sqrt(T) >= (1/400) sqrt(d max(1, log(K/d))), matching Ito's upper bound.

[One-pager](FRL-330/v1/summary.md) · [Paper](FRL-330/v1/manuscript.md) · [Lean](FRL-330/v1/lean/Solution.lean) · [Prior work](FRL-330/v1/review/literature.md)

[**FRL-588 · Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?**](FRL-588/v1/) · Proof

Yes. Damped time-homogeneous maximum-coverage exploration paired with dual-bound empirical-Bernstein VI achieves epsilon-optimal planning for a post-revealed reward with known gap rho in at most ceil(10^6 (H^2 S A / (rho epsilon)) log^3(e S A H / (rho epsilon delta))) episodes.

[One-pager](FRL-588/v1/summary.md) · [Paper](FRL-588/v1/manuscript.md) · [Lean](FRL-588/v1/lean/Solution.lean) · [Prior work](FRL-588/v1/review/literature.md)

[**FRL-593 · Can the log K screening factor be removed against an adaptive opponent?**](FRL-593/v1/) · Disproof

No. A reverse-KL deterioration-floor obstruction forces Delta / lambda >= (45/16) B ln(K/epsilon) - 3 B ln 2 - 4 for every valid adaptive rule and every partition (even singleton groups K_max = 1), so the log K screening factor cannot be removed.

[One-pager](FRL-593/v1/summary.md) · [Paper](FRL-593/v1/manuscript.md) · [Lean](FRL-593/v1/lean/Solution.lean) · [Prior work](FRL-593/v1/review/literature.md)

[**FRL-562 · Can we compute the farthest compatible reward score efficiently?**](FRL-562/v1/) · Disproof

No (assuming P != NP). Computing the farthest compatible reward score is strongly NP-complete and admits no FPTAS, via a direct polynomial-time reduction from 3SAT producing an explicit rational constant-gap MDP family.

[One-pager](FRL-562/v1/summary.md) · [Paper](FRL-562/v1/manuscript.md) · [Lean](FRL-562/v1/lean/Solution.lean) · [Prior work](FRL-562/v1/review/literature.md)

[**FRL-569 · Can we find the nearest change to a Pareto set efficiently?**](FRL-569/v1/) · Sharp characterization

No polynomial-time algorithm in (K, d) exists under W[1] != FPT or ETH_R (and unconditionally P_R^0 != DNP_R^0), while for fixed d a tie-proof exact O_d(K^(d+1)) algorithm computes the minimum perturbation to the Pareto set.

[One-pager](FRL-569/v1/summary.md) · [Paper](FRL-569/v1/manuscript.md) · [Lean](FRL-569/v1/lean/Solution.lean) · [Prior work](FRL-569/v1/review/literature.md)

[**FRL-583 · Can a peer audit and its scoring rule be optimized together?**](FRL-583/v1/) · Disproof

No (assuming P != NP). Joint optimization of a peer audit and its scoring rule is NP-hard with an inverse-polynomial gap Delta > 1/(9600 n^3), via an explicit exchangeable latent-mixture reduction from CLIQUE.

[One-pager](FRL-583/v1/summary.md) · [Paper](FRL-583/v1/manuscript.md) · [Lean](FRL-583/v1/lean/Solution.lean) · [Prior work](FRL-583/v1/review/literature.md)

[**FRL-586 · Can peer scores make learning raters settle on a common relabeling of three signals?**](FRL-586/v1/) · Proof

Yes. An explicit bounded peer-prediction mechanism with k = 5 alternating super-exponential epochs drives Hedge raters on three signals to settle almost surely on a common relabeling.

[One-pager](FRL-586/v1/summary.md) · [Paper](FRL-586/v1/manuscript.md) · [Lean](FRL-586/v1/lean/Solution.lean) · [Prior work](FRL-586/v1/review/literature.md)

[**FRL-132 · Does convergence of game values let players earn their payoff steadily?**](FRL-132/v1/) · Proof

Yes. Whenever finite-stage game values converge uniformly to v on S, players can choose epsilon-optimal strategies whose expected cumulative payoff tracks t v(s) uniformly within (33/32) epsilon < 3 epsilon across all t in [0, 1].

[One-pager](FRL-132/v1/summary.md) · [Paper](FRL-132/v1/manuscript.md) · [Lean](FRL-132/v1/lean/Solution.lean) · [Prior work](FRL-132/v1/review/literature.md)

[**FRL-493 · Can intelligent data ordering accelerate SGD without a dimension penalty?**](FRL-493/v1/) · Disproof

No. An explicit C-infinity mu-strongly convex L-smooth simplex-coupled family forces final suboptimality at least c_abs min(d - 3, n) L nu^2 / (mu^2 n^2 K^2) for every constant step size and every ordering sequence, ruling out dimension-free acceleration.

[One-pager](FRL-493/v1/summary.md) · [Paper](FRL-493/v1/manuscript.md) · [Lean](FRL-493/v1/lean/Solution.lean) · [Prior work](FRL-493/v1/review/literature.md)

[**FRL-575 · How much profit is lost while learning to pay for accurate information?**](FRL-575/v1/) · Sharp characterization

The sharp minimax cumulative regret order in T is Theta_tilde(sqrt(T)), proving that the T^(2/3) upper rate is not tight: DOUBLING-GAUGE-UCB achieves O(sqrt(T log(2T))) uniformly while every adaptive policy incurs at least (1/60) sqrt(T).

[One-pager](FRL-575/v1/summary.md) · [Paper](FRL-575/v1/manuscript.md) · [Lean](FRL-575/v1/lean/Solution.lean) · [Prior work](FRL-575/v1/review/literature.md)

[**FRL-120 · Which rewards rank every feasible trajectory the same way?**](FRL-120/v1/) · Sharp characterization

Two rewards rank every feasible discounted trajectory identically iff their GDIFS return compacts admit a Bellman-conjugate strictly increasing homeomorphism; interval SCCs force affine-plus-potential rigidity (with sharp thresholds gamma >= 1/3 for single-state or successor-independent complete graphs and gamma >= 1/2 in full R), while for every gamma in (0, 1) the equivalence and rigid locus are non-semialgebraic via the Target Discounted-Sum problem.

[One-pager](FRL-120/v1/summary.md) · [Paper](FRL-120/v1/manuscript.md) · [Lean](FRL-120/v1/lean/Solution.lean) · [Prior work](FRL-120/v1/review/literature.md)

[**FRL-527 · Do forward–backward representations converge under exact refitting?**](FRL-527/v1/) · Disproof

No. On a 3-state cyclic MDP with rank r = 2 (and a 4-state, 2-action spanning-task extension), exact forward-backward refitting has no fixed points at all for any gamma in (0, 1) and follows an exact singleton period-6 limit cycle whose product G_k has period 3.

[One-pager](FRL-527/v1/summary.md) · [Paper](FRL-527/v1/manuscript.md) · [Lean](FRL-527/v1/lean/Solution.lean) · [Prior work](FRL-527/v1/review/literature.md)

[**FRL-565 · Can regret track slow loss changes with only episode totals?**](FRL-565/v1/) · Proof

Yes. Algorithm KO-OMD achieves the target dynamic-regret guarantee with explicit constant 320000 (ln T)^3 using only trajectory and exact episode-total feedback, without knowing V_1, Q, or the transition kernel.

[One-pager](FRL-565/v1/summary.md) · [Paper](FRL-565/v1/manuscript.md) · [Lean](FRL-565/v1/lean/Solution.lean) · [Prior work](FRL-565/v1/review/literature.md)

[**FRL-574 · Can efficient planning match the regret of rarely switched deterministic policies?**](FRL-574/v1/) · Proof

Yes. Algorithm B-LAE-GOpt deploys one deterministic Markov policy per pre-scheduled block with at most 66 H S A (1 + ln ln(K H)) switches, achieves high-probability regret O_tilde(sqrt(H^5 S^2 A K) + S^3 A^2 H^5 K^(1/4)), and runs in polynomial unit-cost arithmetic time.

[One-pager](FRL-574/v1/summary.md) · [Paper](FRL-574/v1/manuscript.md) · [Lean](FRL-574/v1/lean/Solution.lean) · [Prior work](FRL-574/v1/review/literature.md)

[**FRL-123 · Does first-visit Monte Carlo control converge at high discounts?**](FRL-123/v1/) · Disproof

No. On an explicit 3-state finite MDP with 21 actions at s, uniformly bounded transition-dependent rewards, gamma = 99/100 >= 1/2, fixed full-support reset law mu_0, and exploration exponent theta = 3/5, Delattre-Fournier Algorithm 2 initialized at Q_0 = 0 fails to converge to V* with positive probability (sustaining a persistent suboptimality gap >= 9005/199).

[One-pager](FRL-123/v1/summary.md) · [Paper](FRL-123/v1/manuscript.md) · [Lean](FRL-123/v1/lean/Solution.lean) · [Prior work](FRL-123/v1/review/literature.md)

[**FRL-399 · Is inverse-linear greedy-policy loss unavoidable in average-reward planning?**](FRL-399/v1/) · Proof

Yes. For every k >= 0, there exists an explicit communicating and even strictly ergodic (k+2)-state, 2-action average-reward MDP with rewards in [0, 1] and bias span D in (0, 1] on which every span-constrained iterate sequence (V^0, ..., V^k) and every greedy policy pi_k suffers policy loss Omega(1/(k+1)), with worst-case supremum at least 2/(k+1) for k >= 1 and 1 for k = 0.

[One-pager](FRL-399/v1/summary.md) · [Paper](FRL-399/v1/manuscript.md) · [Lean](FRL-399/v1/lean/Solution.lean) · [Prior work](FRL-399/v1/review/literature.md)

[**FRL-080 · When does a fixed learning rate leave a square-root bias?**](FRL-080/v1/) · Sharp characterization

Square-root bias requires three strictly separated structural conditions (nonlinearity of H on the noise-reachable H-invariant subspace V_inv, a nontrivial quotient-equivariant mean cone M_adm, and failure of exact Gaussian-circulation cancellation); for one-sided dominated operators (including asynchronous tabular Q-learning with possibly singular noise) nonlinearity on V_inv is both necessary and sufficient, whereas in every dimension d >= 2 no purely local or symmetry-based criterion is both necessary and sufficient for general non-convex H.

[One-pager](FRL-080/v1/summary.md) · [Paper](FRL-080/v1/manuscript.md) · [Lean](FRL-080/v1/lean/Solution.lean) · [Prior work](FRL-080/v1/review/literature.md)

[**FRL-335 · Does the finite-horizon Gittins rule attain the exact logarithmic regret?**](FRL-335/v1/) · Proof

Yes. For every fixed number of arms d >= 2, real mean vector mu, and independent proper Gaussian priors N(mu_{i,0}, v_{i,0}) with v_{i,0} > 0, the exact undiscounted finite-horizon Gittins index strategy attains the exact Lai-Robbins logarithmic regret lim_{n -> infinity} R_mu(n) / log n = sum_{i : Delta_i > 0} 2 / Delta_i.

[One-pager](FRL-335/v1/summary.md) · [Paper](FRL-335/v1/manuscript.md) · [Lean](FRL-335/v1/lean/Solution.lean) · [Prior work](FRL-335/v1/review/literature.md)

[**FRL-410 · How many mistakes are unavoidable with fallible experts and correctness-only feedback?**](FRL-410/v1/) · Matching bounds

The tight joint asymptotic mistake bound with fallible experts and correctness-only feedback is M(n, k, r) = Theta(k log_k n + r) across all integers n >= k >= 2 and r >= 0, with explicit bounds (1/8) k log_k n + (1/2) r <= M(n, k, r) <= 19 k log_k n + 32 r and a budget-agnostic stage-doubling learner achieving the same optimal order.

[One-pager](FRL-410/v1/summary.md) · [Paper](FRL-410/v1/manuscript.md) · [Lean](FRL-410/v1/lean/Solution.lean) · [Prior work](FRL-410/v1/review/literature.md)

[**FRL-428 · Can a Gaussian bandit rank arms independently and attain all three regret guarantees?**](FRL-428/v1/) · Proof

Yes. An explicit deterministic measurable hybrid clock-and-count true-index policy for Gaussian bandits simultaneously attains minimax regret <= 3120 sqrt(K T), sub-UCB instance-dependent regret <= 1.1e9 sum_{Delta_i > 0} (Delta_i + log(T) / Delta_i), and exact Lai-Robbins asymptotic optimality lim_{T -> infinity} R_T(mu) / log T = sum_{Delta_i > 0} 2 / Delta_i.

[One-pager](FRL-428/v1/summary.md) · [Paper](FRL-428/v1/manuscript.md) · [Lean](FRL-428/v1/lean/Solution.lean) · [Prior work](FRL-428/v1/review/literature.md)

[**FRL-429 · Can adversarially robust bandits attain the exact stochastic small-gap regret constant?**](FRL-429/v1/) · Proof

Yes. For every K >= 2, an explicit anytime Best-of-Both-Worlds policy (Hybrid Ada-Tsallis + Monotone Epoch-Adaptive Log-Barrier FTRL) achieves adversarial regret <= 50 sqrt(K T) against all adaptive adversaries, O_{K,Delta}(log T) stochastic regret on every [0, 1]^K law, and exact small-gap Bernoulli leading constant <= 1/2.

[One-pager](FRL-429/v1/summary.md) · [Paper](FRL-429/v1/manuscript.md) · [Lean](FRL-429/v1/lean/Solution.lean) · [Prior work](FRL-429/v1/review/literature.md)

[**FRL-430 · Can a bandit attain the exact logarithmic regret with only a kurtosis bound?**](FRL-430/v1/) · Proof

Yes. For every known kurtosis bound kappa_0 > 1 and K >= 2 arms, the explicit Borel-measurable anytime policy Kurtosis-KL_inf-UCB is consistent on H_{kappa_0}^K and attains the exact Burnetas-Katehakis logarithmic regret limsup_{n -> infinity} R_n / log n <= sum_{i : Delta_i > 0} Delta_i / D_{kappa_0}(nu_i, mu*).

[One-pager](FRL-430/v1/summary.md) · [Paper](FRL-430/v1/manuscript.md) · [Lean](FRL-430/v1/lean/Solution.lean) · [Prior work](FRL-430/v1/review/literature.md)

[**FRL-771 · What decoder-free latent world-model loss and learned-model regularity condition achieve polynomial sample complexity under state-action coverage in stochastic MDPs?**](FRL-771/v1/) · Construction

Two minimax-debiased one-step latent objectives (MLE-DF and DVL-Bellman) break both self-predictive collapse and open-loop compounding simultaneously to achieve polynomial offline sample complexity under state-action coverage C_sa(pi) with zero observation decoder, paired with verifiable model-side coverage C_M(pi) and Lipschitz value smoothness L_M (while a sharp counterexample refutes rescuing open-loop reward prediction via C_M and 1-Lipschitz V_M alone).

[One-pager](FRL-771/v1/summary.md) · [Paper](FRL-771/v1/manuscript.md) · [Lean](FRL-771/v1/lean/Solution.lean) · [Prior work](FRL-771/v1/review/literature.md)

[**FRL-812 · What are the necessary and sufficient task-subspace geometric conditions for sample replay to reduce rather than increase forgetting in continual linear regression?**](FRL-812/v1/) · Sharp characterization

At T = 2 under isotropic task weights, sample replay of any rank is benign if and only if rank-1 replay is benign, equivalently k <= 1 or active principal-angle spread theta_max - theta_min <= pi/4, with globally optimal top-m spectral coreset maximizing lambda_i(1 - lambda_i); for T >= 3, universal rank-1 reduction holds, no pairwise principal-angle threshold prevents harmful replay whenever d >= T + 1 (sharp), and a causal online spectral coreset guarantees Loewner dominance Sigma_tilde_t <= Sigma_t at every step.

[One-pager](FRL-812/v1/summary.md) · [Paper](FRL-812/v1/manuscript.md) · [Lean](FRL-812/v1/lean/Solution.lean) · [Prior work](FRL-812/v1/review/literature.md)

[**FRL-813 · Does weakly optimal continual learning of linear regression slabs in ℝ^d (d ≥ 2) force memory growth with the task count T under a finite-precision bit model?**](FRL-813/v1/) · Sharp characterization

Yes. Whenever RL/epsilon >= 3/2 in any dimension d >= 2, weakly optimal continual learning of linear regression slabs on a b-bit fixed-point grid forces linear-in-T memory growth Omega_d(T b) up to T <= c_d 2^((d-1)/(d+1) b) and saturates at the exact exponential lattice-polytope ceiling Theta_d(2^(d(d-1)/(d+1) b)), strictly refuting O(poly(d, b))-bit summaries (with an explicit integer paraboloid lower bound at least c_d 2^((d-1)/2 b) bits, a sharp 0-bit boundary at RL/epsilon <= 1, and finite-state impossibility on continuous [-R, R]^d even at T = 1).

[One-pager](FRL-813/v1/summary.md) · [Paper](FRL-813/v1/manuscript.md) · [Lean](FRL-813/v1/lean/Solution.lean) · [Prior work](FRL-813/v1/review/literature.md)

[**FRL-821 · Are Xiao's strong gradient-mapping domination and the proximal Polyak–Łojasiewicz condition mutually equivalent, and what quantitative gradient dominance holds in finite-horizon MDPs?**](FRL-821/v1/) · Proof

Yes. For every L-smooth f and proper closed convex Psi on any real inner product space, proximal-PL, Xiao's strong gradient-mapping domination, and global KL_{1/2} are globally equivalent with exact unimprovable constants mu_GM = mu_PL / 4 and mu_PL = L mu_GM / (L + 3 mu_GM) and a sharp exponent trichotomy over theta in (0, 1]; in finite-horizon MDPs for all gamma in (0, 1], closed policy classes satisfy O(H)-mismatch gradient dominance while non-closed classes satisfy global degree-1 and factor-e local PL bounds under kernel-gradient sensitivity with matching Omega((gamma Lambda)^(H-1)) lower bounds.

[One-pager](FRL-821/v1/summary.md) · [Paper](FRL-821/v1/manuscript.md) · [Lean](FRL-821/v1/lean/Solution.lean) · [Prior work](FRL-821/v1/review/literature.md)

[**FRL-829 · Under Asadi et al.'s changing-objective optimization paradigm for TD, does semi-gradient TD enjoy free monotonic residual descent, and how does it extend to stochastic K-step and non-convex neural TD?**](FRL-829/v1/) · Sharp characterization

Under force dominance eta = F_theta / F_w < 1, deterministic semi-gradient TD unconditionally contracts both the Euclidean gradient residual and parameter distance monotonically at exact sharp rate tau_K(alpha) < sigma_K < 1 for all K >= 1 and K = infinity (Open Question I), multi-dimensional (Phi, D) stability splits into convex spectrahedral LMIs versus non-convex D_spec and a d = 1 numerical-radius versus d >= 2 operator-norm dichotomy (Open Question II), and non-convex mu-PL preserves contraction for K = infinity and K > K_0 while failing at K = 1 (Open Question IV); stochastic and Markovian minibatches (Open Question III) remain open.

[One-pager](FRL-829/v1/summary.md) · [Paper](FRL-829/v1/manuscript.md) · [Lean](FRL-829/v1/lean/Solution.lean) · [Prior work](FRL-829/v1/review/literature.md)

[**FRL-833 · Does Online Sabotaged Shortest Path admit a polynomial-time collapsed algorithm with low specialist regret?**](FRL-833/v1/) · Disproof

No. On simple planar treewidth-2 series-parallel DAGs, any learner (even computationally unbounded) suffers unconditional minimax specialist regret >= 0.0660 K sqrt(T ln D), proving adversarial sabotage destroys the sqrt(K) range-factor improvement of unsabotaged Component Hedge (resolving Part B, open for 11 years); computationally, Part A's DNF-hardness reduction for sleeping shortest paths was previously established by Kale, Lee, and Pal (NIPS 2016, arXiv:1509.03600), and we formally certify DNF, noisy Theta(log n)-parity, and noisy decision-tree reductions on treewidth-2 DAGs alongside exact rank-1 and decoupled barriers and the Neu-Valko positive dichotomy.

[One-pager](FRL-833/v1/summary.md) · [Paper](FRL-833/v1/manuscript.md) · [Lean](FRL-833/v1/lean/Solution.lean) · [Prior work](FRL-833/v1/review/literature.md)

[**FRL-773 · Can observation-predictive transition world models ever achieve strictly lower worst-case regret than Value-Targeted Regression over general realizable transition classes?**](FRL-773/v1/) · Protocol-specific counterexample

Full next-state likelihood can beat scalar value-targeted regression when the learner retains only the regression statistics and current state. A forced move to a common decision state hides the informative observation. The comparison leaves policies with full history outside its scope.

[One-pager](FRL-773/v1/summary.md) · [Paper](FRL-773/v1/manuscript.md) · [Lean](FRL-773/v1/lean/Solution.lean) · [Prior work](FRL-773/v1/review/literature.md)

[**FRL-785 · Under what spectral and initiation-set conditions do global-initiation eigenoptions reduce the ε-greedy random-walk covering length to polynomial while point-initiation covering options fail?**](FRL-785/v1/) · Separation and counterexamples

On a center-biased path, two signed eigenoptions give linear-time coverage while the primitive walk and a pair of point options take exponential time. A reset mechanism shows why global initiation alone can fail.

[One-pager](FRL-785/v1/summary.md) · [Paper](FRL-785/v1/manuscript.md) · [Lean](FRL-785/v1/lean/Solution.lean) · [Prior work](FRL-785/v1/review/literature.md)

[**FRL-787 · What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?**](FRL-787/v1/) · Partial characterization

Support-preserving quantization gives a control bound beyond the stated total-variation condition. Exact curves hold for an exogenous reveal model and for a high-cost active probe. The general finite-memory curve remains open.

[One-pager](FRL-787/v1/summary.md) · [Paper](FRL-787/v1/manuscript.md) · [Lean](FRL-787/v1/lean/Solution.lean) · [Prior work](FRL-787/v1/review/literature.md)

[**FRL-828 · When do target networks alone (η = 0) overcome the deadly triad, is the truncated projected Bellman fixed point unique, and can finite-sample DQN converge without Bellman completeness?**](FRL-828/v1/) · Partial characterization

A clipped projected Bellman iteration can cycle even with a unique fixed point. Fixed-behavior linear evaluation admits exact stability tests for two target-network models. General control with changing behavior remains open.

[One-pager](FRL-828/v1/summary.md) · [Paper](FRL-828/v1/manuscript.md) · [Lean](FRL-828/v1/lean/Solution.lean) · [Prior work](FRL-828/v1/review/literature.md)

[**FRL-799 · What is the exact query complexity and structural capacity dimension of Test-Time Training for approximate sampling from tilted sequence distributions?**](FRL-799/v1/) · Partial bounds

Conditional prediction gives approximate sampling with fifth-power dependence on prefix distortion for finite classes. Exact leaf queries attain the optimal linear order in the small-class regime. A cutting-plane argument covers log-concave conditional models with a parameter margin.

[One-pager](FRL-799/v1/summary.md) · [Paper](FRL-799/v1/manuscript.md) · [Lean](FRL-799/v1/lean/Solution.lean) · [Prior work](FRL-799/v1/review/literature.md)

[**FRL-805 · When do non-convex neural optimization dynamics achieve coherence-based Bregman self-improvement, and how does generator-invariant rigidity extend to general convex sets?**](FRL-805/v1/) · Scoped guarantees

A uniform trajectory bound yields convergence of sampled SGD for shared logits with a full-row-rank feature path. Finite interpolation tests detect rigidity on arbitrary closed convex constraints. A convex program learns a mixture of candidate transformations under a bound on task distortion.

[One-pager](FRL-805/v1/summary.md) · [Paper](FRL-805/v1/manuscript.md) · [Lean](FRL-805/v1/lean/Solution.lean) · [Prior work](FRL-805/v1/review/literature.md)

[**FRL-815 · Is the matrix-PSD condition necessary for zero incrementality loss in capacity-constrained LQG continual learning, and what is the optimal low-capacity rate-distortion and continual-RL frontier?**](FRL-815/v1/) · Variational solution and control bounds

A precision inequality on the filtered signal is necessary and sufficient for zero incremental loss. A posterior optimization gives the exact value and an optimal learner at finite horizons. In the 300-coordinate example the gap is positive exactly up to a threshold between 99.048 and 99.049 bits. A scalar action cost can force a strict gap from directed-information control.

[One-pager](FRL-815/v1/summary.md) · [Paper](FRL-815/v1/manuscript.md) · [Lean](FRL-815/v1/lean/Solution.lean) · [Prior work](FRL-815/v1/review/literature.md)

[**FRL-834 · Must every non-adaptive stochastic approximation algorithm query suboptimal iterates infinitely often?**](FRL-834/v1/) · Sharp quadratic query bounds

The best asymptotic loss at precommitted streaming least-squares queries costs a square-root condition factor over a separate estimate. With no curvature floor the sharp uniform anytime rates are t^(−2/3) for excess loss and t^(−4/5) for squared gradient on quadratics under their respective noise bounds. A variational formula gives the leading scalar-coefficient constant.

[One-pager](FRL-834/v1/summary.md) · [Paper](FRL-834/v1/manuscript.md) · [Lean](FRL-834/v1/lean/Solution.lean) · [Prior work](FRL-834/v1/review/literature.md)

[**FRL-595 · Can an online linear off-policy TD method achieve bounded approximation error with finite variance?**](FRL-595/v1/) · Resolution by reward class

Waiting for returns to observed states yields an online off-policy TD learner with linear work and storage, a feature-independent approximation factor and mean-square error of order 1/t in the original stream. The guarantee uses finite conditional reward second moments. With arbitrary finite-mean rewards a single-law obstruction defeats the rate.

[One-pager](FRL-595/v1/summary.md) · [Paper](FRL-595/v1/manuscript.md) · [Lean](FRL-595/v1/lean/Solution.lean) · [Prior work](FRL-595/v1/review/literature.md)

[**FRL-618 · Do unregularized exact, categorical, or quantile distributional Q-learning converge in tabular control?**](FRL-618/v1/) · Convergence criteria and counterexamples

With a unique optimal policy, exact laws and unclipped categorical updates converge under the stated sampling conditions. Clipped C51 and sampled quantile regression can cycle almost surely in three states despite strict true action gaps. The limiting action gaps trace a six-sided polygon. A separate theorem gives point convergence for sampled policy evaluation.

[One-pager](FRL-618/v1/summary.md) · [Paper](FRL-618/v1/manuscript.md) · [Lean](FRL-618/v1/lean/Solution.lean) · [Prior work](FRL-618/v1/review/literature.md)

[**FRL-825 · Does standard unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no explicit KL trust region converge globally, and what is its sharp closed-loop stability boundary?**](FRL-825/v1/) · Convergence criteria and counterexamples

With a learned TD critic, a second PPO-Clip epoch can drive a two-action softmax policy to the strictly worse action almost surely. The binary family has an exact worst-case threshold for a zero liminf value gap. In layered tabular problems, an iterated logarithm test controls global convergence. Small effective steps give an inverse-square-root stationarity and critic tracking rate at fixed batch size.

[One-pager](FRL-825/v1/summary.md) · [Paper](FRL-825/v1/manuscript.md) · [Lean](FRL-825/v1/lean/Solution.lean) · [Prior work](FRL-825/v1/review/literature.md)

[**FRL-826 · What is the minimax horizon–group-size–staleness frontier for synchronous and asynchronous GRPO under trajectory versus token importance correction and finite-G normalization bias?**](FRL-826/v1/) · Minimax bounds and convergence criteria

When a verifier is accessible only through samples, the effective batch size can count prompts, responses, or the smaller of the two group dimensions. The stationarity bounds match up to logarithms for sufficiently long horizons. With independent logits, refreshed finite-group updates converge almost surely under the stated step schedule. With a shared logit, two clipped passes can select the worse policy.

[One-pager](FRL-826/v1/summary.md) · [Paper](FRL-826/v1/manuscript.md) · [Lean](FRL-826/v1/lean/Solution.lean) · [Prior work](FRL-826/v1/review/literature.md)

[**FRL-827 · What first-principles theory governs the entropy–performance law, optimal entropy trajectory, and pass-at-1 versus pass-at-k inversion and support-expansion frontier in RLVR?**](FRL-827/v1/) · Interference threshold and coverage tradeoffs

A shared policy can represent near-perfect answers to all prompts and still stop learning one of them permanently. For binary logits with a positive definite feature Gram matrix and nonpositive cross terms, an exact test classifies the possible outcomes. The two-prompt model gives a sharp rescue exponent. A three-prompt example separates per-prompt floors from the optimal aggregate pass-at-k tradeoff.

[One-pager](FRL-827/v1/summary.md) · [Paper](FRL-827/v1/manuscript.md) · [Lean](FRL-827/v1/lean/Solution.lean) · [Prior work](FRL-827/v1/review/literature.md)

[**FRL-811 · Does any O(D^2)-memory quadratic weighting scheme prevent forgetting in continual linear classification, and what is the exact implicit bias of early-stopped continual gradient flow?**](FRL-811/v1/) · Memory bounds and early-stopping limits

In three dimensions a single new example can force a learner to recover any chosen bit of the history. With unit-bounded inputs, a positive margin and sufficiently fine dyadic precision, a compressed geometric table gives matching retained-bit bounds at fixed dimension. For exponential and logistic gradient flow, a finite polygonal procedure determines the early-stopping limit. Either method can preserve an old label that the other loses.

[One-pager](FRL-811/v1/summary.md) · [Paper](FRL-811/v1/manuscript.md) · [Lean](FRL-811/v1/lean/Solution.lean) · [Prior work](FRL-811/v1/review/literature.md)

[**FRL-835 · What is the optimal gap-dependent pseudo-regret for stochastic decision-theoretic online learning under pure ε-differential privacy?**](FRL-835/v1/) · Sharp rates across private expert gap profiles

For every horizon and list of gaps, including ties, a binomial calculation determines the minimax pseudo-regret up to universal factors when action losses are independent. Three noisy selection rules attain this rate after Bernoulli conversion. With a unique best action, a simpler horizon-free formula also covers dependence within each round. Two actions and two records expose a privacy calibration error.

[One-pager](FRL-835/v1/summary.md) · [Paper](FRL-835/v1/manuscript.md) · [Lean](FRL-835/v1/lean/Solution.lean) · [Prior work](FRL-835/v1/review/literature.md)

[**FRL-839 · What is the exact system-theoretic parameter dependence in finite-sample adaptive LQR regret?**](FRL-839/v1/) · Sharp local regret for state-feedback LQR

For a fully observed linear system with both dynamics matrices unknown, full-rank Gaussian noise and a Riccati terminal cost, the manuscript derives exact leading regret constants on shrinking neighborhoods. It also gives bounds within universal factors at every shrinking radius, a policy that needs no known stabilizer, and a sharp cost for isotropic residual excitation.

[One-pager](FRL-839/v1/summary.md) · [Paper](FRL-839/v1/manuscript.md) · [Lean](FRL-839/v1/lean/Solution.lean) · [Prior work](FRL-839/v1/review/literature.md)

[**FRL-836 · Can fixed-confidence pure exploration match Theorem 33.5 in finite time without ad-hoc forced exploration, and what characterizes instance-dependent simple regret?**](FRL-836/v1/) · Finite confidence bounds and exact Gaussian exploration prices

For unit-variance Gaussian arms the manuscript gives a fixed-confidence bound with the exact leading coefficient, lower bounds on its additive cost and a sharp two-arm range law. At fixed budget it describes attainable recommendation tails over permutation and translation families and gives exact worst-case pointwise error prices for two benchmarks at every fixed arm count.

[One-pager](FRL-836/v1/summary.md) · [Paper](FRL-836/v1/manuscript.md) · [Lean](FRL-836/v1/lean/Solution.lean) · [Prior work](FRL-836/v1/review/literature.md)

[**FRL-347 · Can deterministic Top Two explore every arm quickly enough without forced exploration?**](FRL-347/v1/) · Exponential exploration without forced pulls for distinct Gaussian means

The original deterministic rule has a finite expected time to permanent correct leadership and sufficient exploration. The tail decays exponentially, and all counts eventually grow at least linearly. The manuscript also determines when an added logarithmic challenger penalty restores a finite mean in the presence of inferior ties and gives a pairwise stopping test with a sharp second term.

[One-pager](FRL-347/v1/summary.md) · [Paper](FRL-347/v1/manuscript.md) · [Lean](FRL-347/v1/lean/Solution.lean) · [Prior work](FRL-347/v1/review/literature.md)

[**FRL-348 · Can one fixed-budget learner attain the best error exponent on every thresholding instance?**](FRL-348/v2/) · No universal optimum for Gaussian signs. The sharp simultaneous fraction is 4K/(K+1)²

Version 1 proved nonexistence and a sharp upper bound on simultaneous performance. Version 2 attains that bound and gives a single rule beating the static oracle at every fixed instance. It also brackets the finite-budget minimax error within K−1 observations and quantifies the cost of allowing the worst instance to vary with the budget.

[One-pager](FRL-348/v2/summary.md) · [Paper](FRL-348/v2/manuscript.md) · [Lean](FRL-348/v2/lean/Solution.lean) · [Prior work](FRL-348/v2/review/literature.md)

[**FRL-314 · Can adaptive sampling universally beat equal allocation with three or more Bernoulli arms?**](FRL-314/v1/) · Two batches beat equal allocation on every Bernoulli instance with at least three arms

Use an equal pilot, shorten one arm according to the second-largest pilot count, then compare all empirical means. The error exponent strictly improves at every unique-best instance. On [δ, 1−δ] the relative improvement is at least δ/[8(K−1)]. No positive percentage holds over the full open interval. The worst-case price against an oracle that chooses static weights is exactly K.

[One-pager](FRL-314/v1/summary.md) · [Paper](FRL-314/v1/manuscript.md) · [Lean](FRL-314/v1/lean/Solution.lean) · [Prior work](FRL-314/v1/review/literature.md)

[**FRL-050 · Can a learner find a best arm without losing a logarithm?**](FRL-050/v1/) · Adapting to an unknown gap costs a logarithm even when a quarter of the arms are optimal

Three Bernoulli means suffice. The learner must spread its error exponent over possible gap scales. Some scale loses a full logarithm in the budget, even if the fraction of optimal arms is known. A tournament and a noisy vote attain the matching rate using only the budget.

[One-pager](FRL-050/v1/summary.md) · [Paper](FRL-050/v1/manuscript.md) · [Lean](FRL-050/v1/lean/Solution.lean) · [Prior work](FRL-050/v1/review/literature.md)

[**FRL-608 · What is the exact logarithmic factor in minimax regret for strongly observable undirected feedback graphs?**](FRL-608/v1/) · The upper logarithm is sharp for the worst graph. A revealing hub changes the rate.

A horizon-dependent optimization gives matching bounds on every forest, on stars of cliques and on bipartite graphs once the observation scale reaches log K. For a single star it identifies the exact logarithmic correction to the cost of using the hub. Different graphs with identical action counts and independence numbers can have different rates.

[One-pager](FRL-608/v1/summary.md) · [Paper](FRL-608/v1/manuscript.md) · [Lean](FRL-608/v1/lean/Solution.lean) · [Prior work](FRL-608/v1/review/literature.md)

[**FRL-607 · What is the sharp action-count dependence in locally observable finite partial monitoring?**](FRL-607/v1/) · With a linear outcome factor the sharp action exponent is one half, up to logarithms.

Every nondegenerate locally observable game admits regret at most 64 m √(kn log k). A family with shared outcomes forces the product of m and √(kn), up to the horizon cap. With a fixed number of outcomes a different learner removes all dependence on the number of actions.

[One-pager](FRL-607/v1/summary.md) · [Paper](FRL-607/v1/manuscript.md) · [Lean](FRL-607/v1/lean/Solution.lean) · [Prior work](FRL-607/v1/review/literature.md)

[**FRL-315 · Can a fixed-budget best-arm learner match its optimal rate uniformly across instances?**](FRL-315/v1/) · The two rates equal 7/64 at three arms and have the same leading constant as the number of arms grows.

One Gaussian rule gives a uniform error bound at three arms, even when the probability of success is small. With a fixed number of batches, the two orders of limits give different powers of the number of arms starting at three batches.

[One-pager](FRL-315/v1/summary.md) · [Paper](FRL-315/v1/manuscript.md) · [Lean](FRL-315/v1/lean/Solution.lean) · [Prior work](FRL-315/v1/review/literature.md)

[**FRL-448 · Can slight changes in transition probabilities leave goal-reaching policy iteration superpolynomially slow?**](FRL-448/v1/) · Yes. Small changes to every positive transition probability can leave the entire sequence of Howard updates unchanged.

With N states, two actions at each decision and fair coins at each random state, the round count grows exponentially in √N. The same sequence holds under every support-preserving perturbation of radius 1/(64√N).

[One-pager](FRL-448/v1/summary.md) · [Paper](FRL-448/v1/manuscript.md) · [Lean](FRL-448/v1/lean/Solution.lean) · [Prior work](FRL-448/v1/review/literature.md)

[**FRL-832 · What is the optimal instance-dependent sample complexity for finding an ε-approximate Nash equilibrium in general noisy two-player zero-sum matrix games?**](FRL-832/v1/) · The proposed affine dependence on log confidence fails for unrestricted real payoffs.

The optimal pointwise cost minimizes a support count plus a confidence-weighted verification cost over candidate equilibria. The cheapest candidate can change with confidence.

[One-pager](FRL-832/v1/summary.md) · [Paper](FRL-832/v1/manuscript.md) · [Lean](FRL-832/v1/lean/Solution.lean) · [Prior work](FRL-832/v1/review/literature.md)

[**FRL-838 · What is the optimal non-asymptotic sample complexity of partially observed linear system identification under process noise, and how do weighted subspace realizations compare?**](FRL-838/v1/) · An inverse-square Hankel dependence is unavoidable on a scalar Gaussian family with fixed process and observation noise.

With Hankel scale s, estimating the pole within ε costs order log(1/δ)/(s² ε²) observations on the scalar family. A two-lag estimator attains this rate with independent Gaussian inputs.

[One-pager](FRL-838/v1/summary.md) · [Paper](FRL-838/v1/manuscript.md) · [Lean](FRL-838/v1/lean/Solution.lean) · [Prior work](FRL-838/v1/review/literature.md)

[**FRL-800 · What is the sharp horizon–particle frontier, N-rate, and weaker-than-χ^2 accuracy law for parallel particle filtering with imperfect process verifiers?**](FRL-800/v1/) · Ordinary multinomial resampling needs a population linear in the horizon even with exact process values.

For bounded average verifier error, arbitrary myopic filters need and attain order H²/log²(eH) particles for constant accuracy. Under exact scores the worst-case error for ordinary multinomial resampling is of order min(1, H/N).

[One-pager](FRL-800/v1/summary.md) · [Paper](FRL-800/v1/manuscript.md) · [Lean](FRL-800/v1/lean/Solution.lean) · [Prior work](FRL-800/v1/review/literature.md)

[**FRL-489 · Can self-directed apple tasting remove the logarithmic mistake penalty?**](FRL-489/v1/) · Randomized tasting removes the logarithmic penalty against adaptive labels.

For a known pool of at most n occurrences, a randomized learner makes at most 5√(dn) expected mistakes at VC dimension d. For d at least two, fixed targets can force deterministic learners to pay an extra factor of order √log(en/d). The paper also determines the worst-case confidence dependence.

[One-pager](FRL-489/v1/summary.md) · [Paper](FRL-489/v1/manuscript.md) · [Lean](FRL-489/v1/lean/Solution.lean) · [Prior work](FRL-489/v1/review/literature.md)

[**FRL-788 · Which parallel-trainable sequence architectures simultaneously achieve exact state tracking and polynomial online exploration in NC^1-complete non-mixing POMDPs?**](FRL-788/v1/) · A parallel scan supports exact representation and online learning with bounded regret.

An input-dependent transition table tracks each regular language exactly at every length when configured for that language. With an unknown target, a learner sampling consistent tables has bounded expected cumulative regret. Recovering the language exactly can take exponentially many episodes.

[One-pager](FRL-788/v1/summary.md) · [Paper](FRL-788/v1/manuscript.md) · [Lean](FRL-788/v1/lean/Solution.lean) · [Prior work](FRL-788/v1/review/literature.md)

[**FRL-596 · Does every finite three-player stochastic game with two non-absorbing states admit a uniform equilibrium?**](FRL-596/v1/) · Uniform equilibrium exists in ordered live blocks without proper traps.

No live block may contain a nonempty proper set that some joint action at each of its states can keep closed. Under this condition the manuscript proves uniform equilibrium for any finite number of players, including two-state live components with no sure self-loop. The unrestricted question remains open.

[One-pager](FRL-596/v1/summary.md) · [Paper](FRL-596/v1/manuscript.md) · [Lean](FRL-596/v1/lean/Solution.lean) · [Prior work](FRL-596/v1/review/literature.md)

[**FRL-598 · Is there a strongly polynomial-time algorithm for discounted MDPs with a variable discount factor?**](FRL-598/v1/) · Variable-discount MDPs have a strongly polynomial algorithm.

OpenAI’s Theorem 11 already answers the question. For polynomial families on a box, the shortest list of policies covering every model from all states has exactly as many entries as the largest collection of pairwise incompatible models.

[One-pager](FRL-598/v1/summary.md) · [Paper](FRL-598/v1/manuscript.md) · [Lean](FRL-598/v1/lean/Solution.lean) · [Prior work](FRL-598/v1/review/literature.md)

[**FRL-599 · Can two-player zero-sum mean-payoff games and tropical linear feasibility be solved in polynomial time?**](FRL-599/v1/) · Deterministic mean payoff and tropical feasibility are strongly polynomial.

OpenAI’s Theorem 11 and Corollary 12 settle the frozen questions. Under shared affine uncertainty the manuscript computes an optimal common margin and an obstruction with at most one scenario per coordinate. This count is sharp.

[One-pager](FRL-599/v1/summary.md) · [Paper](FRL-599/v1/manuscript.md) · [Lean](FRL-599/v1/lean/Solution.lean) · [Prior work](FRL-599/v1/review/literature.md)

[**FRL-711 · Do discounted (s, a)-rectangular L1/TV robust MDPs (at fixed γ) or variable-γ L∞/L1 robust MDPs admit a strongly polynomial-time algorithm?**](FRL-711/v1/) · Both full-simplex balls admit a strongly polynomial algorithm with an input discount.

The manuscript gives a dimension-only arithmetic bound for exact planning with total-variation and box uncertainty, even with different norms and radii by row. It fixes one unknown payment, certifies state comparisons and recovers the payment by scalar search.

[One-pager](FRL-711/v1/summary.md) · [Paper](FRL-711/v1/manuscript.md) · [Lean](FRL-711/v1/lean/Solution.lean) · [Prior work](FRL-711/v1/review/literature.md)

[**FRL-767 · Can an oracle-efficient algorithm achieve minimax-optimal regret in known-structure Factored MDPs, and what are the exact arbitrary-graph and unknown-structure lower bounds?**](FRL-767/v1/) · An exact planner reaches the flat-log rate. Acyclic graphs can force an extra dimension cost.

The manuscript separates logarithms of the full state count from logarithms of the compact model size. It gives an exact planning reduction, a one-log bound for candidate scopes, matching candidate-count dependence on a hidden-scope family and an arbitrary-graph minimax calculation with explicit approximation error.

[One-pager](FRL-767/v1/summary.md) · [Paper](FRL-767/v1/manuscript.md) · [Lean](FRL-767/v1/lean/Solution.lean) · [Prior work](FRL-767/v1/review/literature.md)

[**FRL-776 · What is the optimal dimension-dependent regret–query frontier for safe learning under irreversible multichain dynamics, and does sublinear counterfactual regret survive without an exact OOD oracle?**](FRL-776/v1/) · A bounded domain gives a sharp dimension exponent. Unbounded diameter can force linear loss.

The manuscript matches regret and query rates at fixed fractions below full querying, gives the balanced power 2n/(2n+1) at fixed positive parameters, and characterizes every budget by finite optimization and a limit. It treats additive distance errors, offline examples and specific advice and warning models.

[One-pager](FRL-776/v1/summary.md) · [Paper](FRL-776/v1/manuscript.md) · [Lean](FRL-776/v1/lean/Solution.lean) · [Prior work](FRL-776/v1/review/literature.md)

[**FRL-777 · What is the sharp minimax regret and safety-margin scaling under instantaneous hard state-and-action constraints with zero fatal violations?**](FRL-777/v1/) · The printed conditions allow linear regret. Scaling safe plans and observing their uncertain costs gives a matching rate up to logarithms.

The manuscript proves a linear worst case under the cited preprint’s displayed conditions, gives a stochastic obstruction for the stated matrix interpretation, and matches rates under additional assumptions on repairing plans and observing costs. It characterizes learnability for fixed finite lists with common supports and Gaussian reports.

[One-pager](FRL-777/v1/summary.md) · [Paper](FRL-777/v1/manuscript.md) · [Lean](FRL-777/v1/lean/Solution.lean) · [Prior work](FRL-777/v1/review/literature.md)

[**FRL-781 · Is there a formal algorithmic separation between incremental policy-cover exploration (PC-PG) and Bellman-backup methods under local transfer-error misspecification?**](FRL-781/v1/) · Some greedy value methods fail at zero transfer error. A policy-cover learner using empirical Bellman backups achieves inverse-square accuracy dependence up to logarithms.

For fixed population projections the manuscript characterizes when every greedy backup respects a known outside option. It also gives algorithm-specific lower bounds and a discounted learner that attains the comparator transfer bound with inverse-square dependence on accuracy up to logarithms at fixed dimension, horizon and radius.

[One-pager](FRL-781/v1/summary.md) · [Paper](FRL-781/v1/manuscript.md) · [Lean](FRL-781/v1/lean/Solution.lean) · [Prior work](FRL-781/v1/review/literature.md)

[**FRL-791 · Do nonlinear loss-of-plasticity manifolds trap finite-step SGD, what normal-curvature law governs escape time, and does recovery restore fresh-initialization generalization?**](FRL-791/v1/) · A curved attention trap can attract under stochastic training. At the critical label law, a kick escapes almost surely with infinite mean delay. Full-rank recovery can retain a test error gap.

In a two-key attention head, equal population losses can produce opposite stability. For pure plus kicks the manuscript gives three passage regimes and an order-m advantage for reassigning visits across m independent critical columns. It characterizes which column resets suffice for a uniform comparison on unseen contexts.

[One-pager](FRL-791/v1/summary.md) · [Paper](FRL-791/v1/manuscript.md) · [Lean](FRL-791/v1/lean/Solution.lean) · [Prior work](FRL-791/v1/review/literature.md)

[**FRL-792 · What stochastic gradient dynamics drive Hessian spectral collapse across continual tasks, and how do they generalize to non-symmetric bootstrapped RL semi-gradients?**](FRL-792/v1/) · A fast Hessian direction can return on every SGD path. For Boltzmann expected backups, a sharp discount threshold separates global stability from possible nonuniqueness. At the threshold, residuals can decay as slowly as one over the square root of the update count.

For changing policies and targets, a product of residual maps and a transported drift term give the finite-window learnability test. The submission gives a minimum interpolation repair and computes how much uniform exploration guarantees nonexpansion for every finite transition law.

[One-pager](FRL-792/v1/summary.md) · [Paper](FRL-792/v1/manuscript.md) · [Lean](FRL-792/v1/lean/Solution.lean) · [Prior work](FRL-792/v1/review/literature.md)

[**FRL-407 · Can a continuing learner keep square-root regret when delayed rewards are fully anonymous?**](FRL-407/v1/) · Yes. A continuing learner can use a logarithmic number of anonymous block totals at fixed dimension.

Yes. The learner counts visits during each block and uses the total payment as one noisy measurement. For fixed state and action counts and diameter, regret grows as the square root of time plus the lag cap, up to logarithms and truncation at the horizon.

[One-pager](FRL-407/v1/summary.md) · [Paper](FRL-407/v1/manuscript.md) · [Lean](FRL-407/v1/lean/Solution.lean) · [Prior work](FRL-407/v1/review/literature.md)

[**FRL-737 · How tightly can Generalized Policy Improvement compress the minimal ε-optimal policy basis relative to the ε-Convex Coverage Set, and what is the computational approximability of optimal k-policy GPI library selection?**](FRL-737/v1/) · The largest compression equals the worst whole-policy budget. Small libraries can still be hard to choose.

One policy can suffice for every task, yet some environments need exponentially many policies at dimension-dependent accuracy. Even with a budget of three, no polynomial approximation factor for worst-case loss is possible in general unless P equals NP.

[One-pager](FRL-737/v1/summary.md) · [Paper](FRL-737/v1/manuscript.md) · [Lean](FRL-737/v1/lean/Solution.lean) · [Prior work](FRL-737/v1/review/literature.md)

[**FRL-755 · Are Pareto optimality, pairwise majority consistency, and ranking separability simultaneously achievable by a linear social choice rule for RLHF?**](FRL-755/v1/) · No. The three axioms conflict. A first-place majority guarantee is possible.

No. On 146 alternatives, two ways to group one list of votes force different collective rankings. Requiring only that a strict majority’s first choice wins allows a polynomial-time rule that preserves unanimity and pooling.

[One-pager](FRL-755/v1/summary.md) · [Paper](FRL-755/v1/manuscript.md) · [Lean](FRL-755/v1/lean/Solution.lean) · [Prior work](FRL-755/v1/review/literature.md)

[**FRL-760 · What geometric criterion characterizes unhackable proxy rewards on infinite zero-measure policy manifolds, and what is the tight non-pessimistic Goodhart regret frontier?**](FRL-760/v1/) · Occupancy differences characterize safe proxies. A conic program computes worst-case regret under angular uncertainty.

An exact proxy on a connected analytic policy family must preserve the full ordering when both returns are nonconstant. At positive tolerance, a compact family spanning two directions can hide a real gain. Baseline safety can cause optimal regret to jump as uncertainty grows.

[One-pager](FRL-760/v1/summary.md) · [Paper](FRL-760/v1/manuscript.md) · [Lean](FRL-760/v1/lean/Solution.lean) · [Prior work](FRL-760/v1/review/literature.md)

[**FRL-761 · What is the complexity of minimal multidimensional Markov reward dimension and the tight scalar-Markov approximation regret for MORL and risk-sensitive tasks?**](FRL-761/v1/) · Testing two reward coordinates is NP-complete on explicit menus. Vertex utilities determine the exact loss of using one scalar.

Two rewards already make exact policy selection NP-complete to test. A single scalar can guarantee the best utility floor at any occupancy vertex. With k objectives in the unit interval, the largest loss for max-min welfare is 1 − 1/k.

[One-pager](FRL-761/v1/summary.md) · [Paper](FRL-761/v1/manuscript.md) · [Lean](FRL-761/v1/lean/Solution.lean) · [Prior work](FRL-761/v1/review/literature.md)

[**FRL-793 · What are the exact finite-width nonlinear effective-rank collapse dynamics in bootstrapped Q-learning, and what minimal regularizer guarantees both non-collapse and convergence to Q*?**](FRL-793/v1/) · Full effective rank can persist while every copied policy takes the wrong action. A single extra replay visit can correct it.

Replay count alone cannot predict rank or optimality. In a two-action problem, the parity of replay counts selects between different limiting policies. For a shared ReLU network, sufficiently scaled and well-conditioned initial features permit convergence with both layers trained.

[One-pager](FRL-793/v1/summary.md) · [Paper](FRL-793/v1/manuscript.md) · [Lean](FRL-793/v1/lean/Solution.lean) · [Prior work](FRL-793/v1/review/literature.md)

[**FRL-163 · Can noisy imitation avoid a cost for each candidate policy?**](FRL-163/v1/) · Yes, for finite or countable state and action spaces. Keep a maximum-weight candidate.

Yes, for finite or countable state and action spaces. Lee, Gil and Kang established the logarithmic rate for a policy that can use history. Choosing a highest-weight candidate after training gives the same rate for one Markov policy without additional episodes.

[One-pager](FRL-163/v1/summary.md) · [Paper](FRL-163/v1/manuscript.md) · [Lean](FRL-163/v1/lean/Solution.lean) · [Prior work](FRL-163/v1/review/literature.md)

[**FRL-772 · Does Value-Equivalent Sampling admit a prior-independent uniform information-ratio bound, and what minimal policy set suffices for capacity-limited Proper Value Equivalence?**](FRL-772/v1/) · No. With four actions, every optimal compressor can hide the signal an agent needs.

No. At a fixed positive error budget, every best compression can make the predicted loss large compared with the information gained in play. With the model in hand, one randomized test policy per action suffices for planning in the stated accuracy range, and this number is sharp.

[One-pager](FRL-772/v1/summary.md) · [Paper](FRL-772/v1/manuscript.md) · [Lean](FRL-772/v1/lean/Solution.lean) · [Prior work](FRL-772/v1/review/literature.md)

[**FRL-795 · Why does unmodified gradient descent on self-attention over an experience-replay context prevent continual loss of plasticity while RNNs and MLPs collapse?**](FRL-795/v1/) · No. On the same replay buffer, a trained ReLU network can beat attention. Past training can also slow the head’s next adaptation.

No. On a stream of one-state tasks a flattened network learns to use the latest reward, while attention without positions loses its order. On a later four-state task a trained head needs growing exposure for a fixed gain. A fresh head at the same learning rates needs bounded exposure.

[One-pager](FRL-795/v1/summary.md) · [Paper](FRL-795/v1/manuscript.md) · [Lean](FRL-795/v1/lean/Solution.lean) · [Prior work](FRL-795/v1/review/literature.md)

[**FRL-803 · What is the exact parallel-versus-sequential test-time compute frontier for bounded-depth Transformers and sequential reward-filtered inference?**](FRL-803/v1/) · No. A growing trace can beat proportionally many vertex queries. The best way to spend a sampling budget depends on feedback.

No. A bounded-depth decoder can recover graph connectivity on a family where neighborhood queries stay at chance. For reward-guided sampling, the exact finite game compares which answer sets a policy can reach. In one mixture, the number of rounds needed to match sequential feedback changes from logarithmic to linear.

[One-pager](FRL-803/v1/summary.md) · [Paper](FRL-803/v1/manuscript.md) · [Lean](FRL-803/v1/lean/Solution.lean) · [Prior work](FRL-803/v1/review/literature.md)

[**FRL-842 · How hard is it to certify a reward model’s training distribution?**](FRL-842/v1/) · An exact list can be exponentially long.

An exact list of safety tests can be exponentially long even with two actions. Deciding safety is coNP-complete. Hardness persists with uniform training coverage, deterministic transitions and fixed error thresholds.

[One-pager](FRL-842/v1/summary.md) · [Paper](FRL-842/v1/manuscript.md) · [Lean](FRL-842/v1/lean/Solution.lean) · [Prior work](FRL-842/v1/review/literature.md)

[**FRL-844 · Which policy limits regret when the proxy’s correlation with true reward is unknown?**](FRL-844/v1/) · Two correlations suffice to certify the value.

When correlation stays nonnegative, optimizing against the two endpoints with an efficient tie rule suffices. When the interval crosses zero, one active correlation can lie inside it. The manuscript constructs the minimax policy in both cases.

[One-pager](FRL-844/v1/summary.md) · [Paper](FRL-844/v1/manuscript.md) · [Lean](FRL-844/v1/lean/Solution.lean) · [Prior work](FRL-844/v1/review/literature.md)

[**FRL-847 · When must policy-preserving reward shaping come from a potential?**](FRL-847/v1/) · Every branching-row deletion must leave a full-rank choice.

Delete each state-action row with several possible successors, one at a time. For n states the remaining rows must supply n independent discounted edge vectors, using each row at most once. This test is necessary and sufficient at every discount strictly between zero and one.

[One-pager](FRL-847/v1/summary.md) · [Paper](FRL-847/v1/manuscript.md) · [Lean](FRL-847/v1/lean/Solution.lean) · [Prior work](FRL-847/v1/review/literature.md)

[**FRL-851 · Can one expert action per visit suffice for agnostic online imitation?**](FRL-851/v1/) · Yes. One clean label per visit suffices.

Yes. The learner can return one candidate even when the expert lies outside the class. The trajectory error is at most a constant times the best available error plus an estimation term that decreases inversely with the number of episodes. The bound has no horizon factor.

[One-pager](FRL-851/v1/summary.md) · [Paper](FRL-851/v1/manuscript.md) · [Lean](FRL-851/v1/lean/Solution.lean) · [Prior work](FRL-851/v1/review/literature.md)

[**FRL-860 · Can underestimating delayed rewards cause linear regret in DUCRL2?**](FRL-860/v1/) · Yes. The average-gain condition alone permits linear regret. The stated value iteration rules it out at fixed parameters.

Yes. A planner satisfying only the average-gain condition can incur linear regret even with immediate feedback. Under statewise extended value iteration with confidence input 1/T, the worst-case expected regret has order √(T log T) for fixed parameters and at least two actions.

[One-pager](FRL-860/v1/summary.md) · [Paper](FRL-860/v1/manuscript.md) · [Lean](FRL-860/v1/lean/Solution.lean) · [Prior work](FRL-860/v1/review/literature.md)

[**FRL-609 · Does minimax regret for weakly observable feedback graphs depend on the fractional or integer weak domination number?**](FRL-609/v1/) · The proposed cover-gap lower bound fails even at equal cover costs.

The fractional and integer cover costs can agree and grow while the cubed regret coefficient divided by that cost tends to zero. The paper gives sharp worst-case rates at each integer cover value and bounds the possible long-run coefficients. The rate for each individual graph remains open.

[One-pager](FRL-609/v1/summary.md) · [Paper](FRL-609/v1/manuscript.md) · [Lean](FRL-609/v1/lean/Solution.lean) · [Prior work](FRL-609/v1/review/literature.md)

[**FRL-597 · What is the exact minimax exponent of sequential binary calibration?**](FRL-597/v2/) · The exact calibration exponent is strictly above 0.580275433.

Two filters of the visible walk yield a lower bound of 0.580275433 for exact binary calibration. The previous submission gives the upper bound 125/206. Compressed records give an algorithm for approximating the exponent. Its exact value and relation to 3/5 remain open.

[One-pager](FRL-597/v2/summary.md) · [Paper](FRL-597/v2/manuscript.md) · [Lean](FRL-597/v2/lean/Solution.lean) · [Prior work](FRL-597/v2/review/literature.md)

[**FRL-809 · Can random-order continual linear classification, convex POCS, and smooth interpolating last-iterate SGD achieve a logarithm-free O(1/k) rate?**](FRL-809/v2/) · Worst-case mean squared projection error scales as log²(k)/k. For smooth convex interpolation, the stability power is 3/2 for i.i.d. quadratics and 2 in general.

Exact projections onto polyhedral cones can have mean squared error of order log²(k)/k at unit initial norm. Unit-margin classification from zero also incurs the logarithmic penalty. Near instability, the paper gives matching orders for quadratic SGD and a joint time and stepsize law for smooth interpolating SGD.

[One-pager](FRL-809/v2/summary.md) · [Paper](FRL-809/v2/manuscript.md) · [Lean](FRL-809/v2/lean/Solution.lean) · [Prior work](FRL-809/v2/review/literature.md)

[**FRL-600 · Is the worst-case expected iteration count of Mansour–Singh randomized policy iteration polynomial on binary-action MDPs?**](FRL-600/v2/) · No. The earlier proof rules out polynomial time. This revision proposes nearly exponential time even when the subset size adapts to the history.

A single binary discounted process is proposed to require exp(N/polylog N) policy changes with high probability for every rule uniform at its chosen size. The paper extends the construction to most starting policies and to Random-Edge on linear programs over combinatorial cubes.

[One-pager](FRL-600/v2/summary.md) · [Paper](FRL-600/v2/manuscript.md) · [Lean](FRL-600/v2/lean/Solution.lean) · [Prior work](FRL-600/v2/review/literature.md)

[**FRL-602 · What is the sharpest worst-case Puiseux ramification index in finite zero-sum stochastic games?**](FRL-602/v1/) · The proposed sharp order is m^S − (m−1)^S for one starting state and for the whole vector.

The maximum index lies between one tenth of this quantity and the quantity itself, uniformly in the state and action counts. With two states the proposed maximum is m, but the sharp worst convergence power stays at one half for every m ≥ 2.

[One-pager](FRL-602/v1/summary.md) · [Paper](FRL-602/v1/manuscript.md) · [Lean](FRL-602/v1/lean/Solution.lean) · [Prior work](FRL-602/v1/review/literature.md)

[**FRL-603 · Can optimal memoryless stochastic policies in discounted POMDPs be approximated to a constant factor in polynomial time?**](FRL-603/v1/) · The proposed reduction makes any fixed positive approximation ratio NP-hard with just two states per observation.

Discount 1/2, binary actions and deterministic transitions suffice. A separate average-reward family forces exponentially many bits in one probability even for a fixed ratio when policies use ordinary fractions.

[One-pager](FRL-603/v1/summary.md) · [Paper](FRL-603/v1/manuscript.md) · [Lean](FRL-603/v1/lean/Solution.lean) · [Prior work](FRL-603/v1/review/literature.md)

[**FRL-605 · Can online portfolio selection achieve O(d log T) regret in poly(d, log T) time per round?**](FRL-605/v1/) · Jouanne, Santoni and Scullin meet the target with exact logs and exponentials. This proposal uses arithmetic and comparisons alone.

For arbitrary nonzero nonnegative returns, the rule attains O(d log(T+d)) regret with O(d) groups, O(d³) total real storage and O(d⁵ log²(2d)) field operations and comparisons per round.

[One-pager](FRL-605/v1/summary.md) · [Paper](FRL-605/v1/manuscript.md) · [Lean](FRL-605/v1/lean/Solution.lean) · [Prior work](FRL-605/v1/review/literature.md)

[**FRL-613 · What is the assumption-free minimax regret for heavy-tailed bandits with unknown moment parameters?**](FRL-613/v1/) · Genalti and Metelli give the polynomial tradeoff. This proposal removes the logarithms and treats every cap on the moment scale.

Even at unit moment bound, the finite-variance target forces a worse exponent than the balanced target at each order 1+ε with 0<ε<1/4. The proposed policy matches the profile across orders at each cap up to universal factors.

[One-pager](FRL-613/v1/summary.md) · [Paper](FRL-613/v1/manuscript.md) · [Lean](FRL-613/v1/lean/Solution.lean) · [Prior work](FRL-613/v1/review/literature.md)

[**FRL-601 · Can simple stochastic games with k random vertices be solved deterministically in single-exponential 2^O(k) poly(n) time?**](FRL-601/v1/) · Ibsen-Jensen and Miltersen give the deterministic fair-coin bound. OpenAI covers rational probabilities. This proposal treats a whole family of chance laws.

A subset graph represents every attainable value order. Regular equality partitions count the shortest list of optimal strategy pairs. A sharp formula gives the common level spacing possible under probability floors.

[One-pager](FRL-601/v1/summary.md) · [Paper](FRL-601/v1/manuscript.md) · [Lean](FRL-601/v1/lean/Solution.lean) · [Prior work](FRL-601/v1/review/literature.md)

[**FRL-611 · Does two-step feature-primed least squares achieve O(k log d) online regret for k-sparse linear regression?**](FRL-611/v1/) · No. Even independent sign inputs defeat the two least-squares fits. Xu and coauthors already gave the adversarial obstruction.

On one active coordinate, expected clipped loss is at least T/4 for 4T² ≤ d. The proposed raw loss law has order √d without ridge. An alternative cutoff respects the same ranking and reaches logarithmic loss for each fixed sparse target.

[One-pager](FRL-611/v1/summary.md) · [Paper](FRL-611/v1/manuscript.md) · [Lean](FRL-611/v1/lean/Solution.lean) · [Prior work](FRL-611/v1/review/literature.md)

[**FRL-619 · Can streaming asynchronous Markovian Q-learning match the instance-optimal local minimax l_∞ rate?**](FRL-619/v1/) · Yes with a gap-dependent remainder. No uniform remainder of smaller order than the leading term works, even with unique optimal actions.

A proposed one-pass estimator uses O(SA) words. On rapidly mixing examples with shrinking gaps, every estimator can pay an extra factor of order √S. A separate matrix test predicts when ties slow down ordinary averaging.

[One-pager](FRL-619/v1/summary.md) · [Paper](FRL-619/v1/manuscript.md) · [Lean](FRL-619/v1/lean/Solution.lean) · [Prior work](FRL-619/v1/review/literature.md)

[**FRL-610 · Can the log|M| radius gap between upper and lower bounds in the Constrained Decision-Estimation Coefficient be eliminated?**](FRL-610/v1/) · No choice of radius based only on the two global curves works in general. Equal curves can hide a factor of order T in regret.

Two tasks share the observation experiments, reward rows up to permutation, the entire constrained DEC curve and online estimation costs. A proposed calculation that keeps the pairing of costs and observations gives arbitrarily accurate bounds for finite models and actions.

[One-pager](FRL-610/v1/summary.md) · [Paper](FRL-610/v1/manuscript.md) · [Lean](FRL-610/v1/lean/Solution.lean) · [Prior work](FRL-610/v1/review/literature.md)

[**FRL-620 · Does direct policy gradient converge globally on the noisy dynamic output-feedback LQG landscape?**](FRL-620/v1/) · Ordinary gradient descent can fail from a minimal, nonstationary controller. The proposed perturbed method gives geometric cost convergence for each fixed instance.

The method tries small offsets in controller coordinates, runs ordinary gradient steps, and retains the best stable result. The bound needs exact cost and gradient queries, including rejection of unstable trials. The constants can be large.

[One-pager](FRL-620/v1/summary.md) · [Paper](FRL-620/v1/manuscript.md) · [Lean](FRL-620/v1/lean/Solution.lean) · [Prior work](FRL-620/v1/review/literature.md)

[**FRL-617 · Can an oracle-efficient offline RL algorithm achieve the O(N^(−1/2)) rate under Bellman-consistent pessimism?**](FRL-617/v1/) · A polynomial number of ordinary supervised calls can leave a constant loss, even with exact Bellman closure and a covered optimal policy.

Two states can reveal separate decisions while hiding how they fit together. The lower bound allows arbitrary output policies. With a greedy selector for mixtures of critics, the proposed reduction recovers the inverse square root rate.

[One-pager](FRL-617/v1/summary.md) · [Paper](FRL-617/v1/manuscript.md) · [Lean](FRL-617/v1/lean/Solution.lean) · [Prior work](FRL-617/v1/review/literature.md)

[**FRL-616 · Can online self-play learn a Markovian Nash equilibrium in zero-sum Markov games with Õ(H³ S (A+B)/ε²) episodes?**](FRL-616/v1/) · Two batches suffice on each fixed game above an instance-dependent threshold. Every fixed batch count can still pay the full action product in the worst case.

An alternating sequence of hidden rows and columns forces many changes of experimental plan. On a fixed game, a preliminary estimate and two simultaneous response experiments give the desired leading rate. The uniform question with unrestricted adaptation remains open.

[One-pager](FRL-616/v1/summary.md) · [Paper](FRL-616/v1/manuscript.md) · [Lean](FRL-616/v1/lean/Solution.lean) · [Prior work](FRL-616/v1/review/literature.md)

[**FRL-612 · What is the exact minimax regret of linear contextual bandits under joint differential privacy?**](FRL-612/v1/) · The privacy input matters. In one dimension with bounded rewards, exact scalar privacy allows square-root regret. Table privacy can force linear regret.

A test for the effect of an action gives matching rates up to logarithms in a high-privacy regime with fixed scalar inputs. A separate algorithm protects whole reward tables. The general minimax curve remains open.

[One-pager](FRL-612/v1/summary.md) · [Paper](FRL-612/v1/manuscript.md) · [Lean](FRL-612/v1/lean/Solution.lean) · [Prior work](FRL-612/v1/review/literature.md)

[**FRL-626 · Does uncoupled single-timescale policy gradient descent-ascent converge globally to the Nash equilibrium in zero-sum LQ dynamic games?**](FRL-626/v1/) · A single scalar game defeats every shared simultaneous step rule from the same feasible start. No fixed schedule works from every start under either alternating order.

Recomputing the second gradient can rescue the scalar game. In a second family the best margin a controller-first recovery can preserve has exponent three to the power of a spectral approximation degree.

[One-pager](FRL-626/v1/summary.md) · [Paper](FRL-626/v1/manuscript.md) · [Lean](FRL-626/v1/lean/Solution.lean) · [Prior work](FRL-626/v1/review/literature.md)

[**FRL-637 · What is the exact dimension exponent in dynamic regret for non-stationary linear bandits with general time-varying action sets?**](FRL-637/v1/) · The proposed dimension exponent is two thirds. A single policy can adapt to the variation budget when menus are fixed in advance. For adaptive menus that guarantee is impossible.

In dimension three with bounded variation, matching the stationary rate can raise the worst-case time exponent from two thirds to three quarters. The two environments can give the learner exactly the same distribution of observations.

[One-pager](FRL-637/v1/summary.md) · [Paper](FRL-637/v1/manuscript.md) · [Lean](FRL-637/v1/lean/Solution.lean) · [Prior work](FRL-637/v1/review/literature.md)

[**FRL-627 · Can a linear bandit algorithm with unknown misspecification simultaneously match linear and finite-arm minimax regret?**](FRL-627/v1/) · No. On one fixed list of arms, good performance with exact features can force linear regret when a single arm changes.

The proposed bounds quantify the cost at every level of approximation error. A policy with a fixed regret budget for the linear case can attain the tradeoff without knowing that error.

[One-pager](FRL-627/v1/summary.md) · [Paper](FRL-627/v1/manuscript.md) · [Lean](FRL-627/v1/lean/Solution.lean) · [Prior work](FRL-627/v1/review/literature.md)

[**FRL-636 · What is the exact horizon exponent in dynamic regret for model-free non-stationary episodic MDPs with unknown variation budget?**](FRL-636/v1/) · The proposed drift exponent is two thirds in the large-sample regime. There is a separate stationary term, even at some positive budgets.

A model-free learner compares fresh policies with its main policy over the same intervals. The sum of squared confidence widths limits the cost of changes missed by short tests.

[One-pager](FRL-636/v1/summary.md) · [Paper](FRL-636/v1/manuscript.md) · [Lean](FRL-636/v1/lean/Solution.lean) · [Prior work](FRL-636/v1/review/literature.md)

[**FRL-625 · Can online nonstochastic control of an unknown linear system with purely adversarial disturbances achieve square-root policy regret?**](FRL-625/v1/) · The proposed uncapped rate is square root for globally Lipschitz costs. Allowing the slope to grow linearly with radius gives exponent two thirds.

A large pulse reveals the response of an unknown system. A bounded disturbance construction limits how much a learner can learn from moving or taking large actions.

[One-pager](FRL-625/v1/summary.md) · [Paper](FRL-625/v1/manuscript.md) · [Lean](FRL-625/v1/lean/Solution.lean) · [Prior work](FRL-625/v1/review/literature.md)

[**FRL-630 · Can single-loop unregularized Nash learning from human feedback achieve optimal last-iterate sample complexity with degenerate-support equilibria?**](FRL-630/v1/) · Yes. Both responses can be sampled from the same current policy. Its last-iterate gap has the optimal order up to logarithms.

The proposed update uses two vectors, rounds to an integer grid and never restarts. A separate packing argument bounds the bits needed to describe a usable policy.

[One-pager](FRL-630/v1/summary.md) · [Paper](FRL-630/v1/manuscript.md) · [Lean](FRL-630/v1/lean/Solution.lean) · [Prior work](FRL-630/v1/review/literature.md)

[**FRL-632 · Can a model-free online constrained MDP algorithm achieve hard zero constraint violation and square-root regret with unknown Slater margin?**](FRL-632/v1/) · The proposed model-free learner keeps every episode’s expected cost within budget and achieves square-root reward regret without knowing the safety margin.

Two saved policies let the learner try a new policy safely. A second construction uses fresh action randomness at each step with a Markov baseline.

[One-pager](FRL-632/v1/summary.md) · [Paper](FRL-632/v1/manuscript.md) · [Lean](FRL-632/v1/lean/Solution.lean) · [Prior work](FRL-632/v1/review/literature.md)

[**FRL-623 · Can Matrix Hedge achieve dimension-free second-order variance and quantum-quantile regret on the spectraplex?**](FRL-623/v1/) · The proposed Matrix Hedge strategy adapts to every comparator’s second moment and relative entropy, even when the losses do not commute.

One trace inequality pays for all learning rates. Squaring the mean instead of averaging the square can make the guarantee impossible.

[One-pager](FRL-623/v1/summary.md) · [Paper](FRL-623/v1/manuscript.md) · [Lean](FRL-623/v1/lean/Solution.lean) · [Prior work](FRL-623/v1/review/literature.md)

[**FRL-621 · Can online kernel-based reinforcement learning achieve order-optimal regret across all Matérn smoothness regimes?**](FRL-621/v1/) · The proposed learner attains the information-gain rate for every positive Matérn smoothness under the catalogue’s bounded-backup assumption.

The learner freezes two value estimates and replaces them when observations show that the gap between them has closed enough. It needs no transition density.

[One-pager](FRL-621/v1/summary.md) · [Paper](FRL-621/v1/manuscript.md) · [Lean](FRL-621/v1/lean/Solution.lean) · [Prior work](FRL-621/v1/review/literature.md)

[**FRL-638 · Do N-player closed-loop Nash equilibria of non-monotone mean-field games converge at a quantitative rate and select a canonical equilibrium?**](FRL-638/v1/) · Smooth games can converge arbitrarily slowly. Without common noise the proposed construction recovers every weak equilibrium law in the stated model.

The players read earlier choices from differences between groups. When drift vanishes on time intervals, missing common noise inside each gap can rule out even a strong equilibrium.

[One-pager](FRL-638/v1/summary.md) · [Paper](FRL-638/v1/manuscript.md) · [Lean](FRL-638/v1/lean/Solution.lean) · [Prior work](FRL-638/v1/review/literature.md)

[**FRL-631 · Can oracle-free online learning solve general well-conditioned low-rank predictive state representations in quasipolynomial time?**](FRL-631/v1/) · A short observation can suffice for efficient prediction. With two observations the action between them can make planning PSPACE-hard.

The proposed learner runs in quasipolynomial time when every policy sees predictive differences promptly. A four-action example passes every fixed test yet defeats this condition.

[One-pager](FRL-631/v1/summary.md) · [Paper](FRL-631/v1/manuscript.md) · [Lean](FRL-631/v1/lean/Solution.lean) · [Prior work](FRL-631/v1/review/literature.md)

[**FRL-635 · Can an offline least-squares regression oracle achieve optimal contextual bandit regret under adversarial contexts?**](FRL-635/v1/) · No. Even when the learner knows every possible context, a polynomial number of offline fits can cost a power of the horizon in regret.

The submission proposes matching regret bounds when each context has a fixed unordered pair of mean rewards. A separate lower bound on large public pools requires linearly many fits in the class size for sublinear regret.

[One-pager](FRL-635/v1/summary.md) · [Paper](FRL-635/v1/manuscript.md) · [Lean](FRL-635/v1/lean/Solution.lean) · [Prior work](FRL-635/v1/review/literature.md)

[**FRL-633 · Can an ERM-oracle-efficient local-simulator RL algorithm work under plain coverability and optimal action-value realizability?**](FRL-633/v1/) · No. A learner can restart at any state and still need more than polynomially many action-value fits or simulator calls.

The proposed lower bound allows a convex loss on all actions at each state. A separate regression oracle for the maximum value makes the same examples easy to learn.

[One-pager](FRL-633/v1/summary.md) · [Paper](FRL-633/v1/manuscript.md) · [Lean](FRL-633/v1/lean/Solution.lean) · [Prior work](FRL-633/v1/review/literature.md)

[**FRL-640 · Is there a polynomial-time asymptotically instance-optimal algorithm for online best-policy identification in communicating or linear MDPs?**](FRL-640/v1/) · Yes for the pointwise small-error limit. The proposed learner attains the leading constant one in the communicating tabular model.

One linear program chooses where to sample after a pilot. A separate construction handles explicit finite linear models. The time to approach the leading rate can grow very quickly with dimension.

[One-pager](FRL-640/v1/summary.md) · [Paper](FRL-640/v1/manuscript.md) · [Lean](FRL-640/v1/lean/Solution.lean) · [Prior work](FRL-640/v1/review/literature.md)

[**FRL-648 · Does plain frequentist information-directed sampling achieve a non-asymptotic finite-time instance-dependent regret bound in linear bandits?**](FRL-648/v1/) · No uniform guarantee holds as stated. On actions of norm at most one, separate scores can cost √(T log T) in regret while the pairwise score gives logarithmic regret.

The proposed analysis gives the leading constant for separate scores on each fixed finite instance with a nonzero best vector and rank at least two. It also gives the pairwise allocation on orthogonal arms.

[One-pager](FRL-648/v1/summary.md) · [Paper](FRL-648/v1/manuscript.md) · [Lean](FRL-648/v1/lean/Solution.lean) · [Prior work](FRL-648/v1/review/literature.md)

[**FRL-646 · What is the exact network-topology and instance-dependent scaling of the transient cost of learning in multi-queue queueing bandits?**](FRL-646/v1/) · The proposed policy bounds average total backlog on every prefix by a constant times the edge count divided by slack. No logarithmic factor is needed.

For at least two queues and two servers the manuscript gives matching worst cases at fixed counts for small slack. It also gives a one-server law and a finite-game approximation for individual graphs.

[One-pager](FRL-646/v1/summary.md) · [Paper](FRL-646/v1/manuscript.md) · [Lean](FRL-646/v1/lean/Solution.lean) · [Prior work](FRL-646/v1/review/literature.md)

[**FRL-644 · Can a model-free oracle-efficient algorithm achieve polynomial sample complexity and sharp horizon scaling in imitation learning from observation alone?**](FRL-644/v1/) · The proposed tabular method matches state paths without seeing expert actions. Arbitrary hidden action rewards make imitation impossible.

For normalized state returns the horizon powers depend on stationarity and on how rewards can accumulate. A separate procedure for small stage rewards uses learner replay.

[One-pager](FRL-644/v1/summary.md) · [Paper](FRL-644/v1/manuscript.md) · [Lean](FRL-644/v1/lean/Solution.lean) · [Prior work](FRL-644/v1/review/literature.md)

[**FRL-647 · Can optimization-free Follow-the-Perturbed-Leader achieve best-of-both-worlds regret for non-size-invariant combinatorial semi-bandits?**](FRL-647/v1/) · With the source arm gaps, even two routes of unequal lengths rule out the requested pair of rates for every algorithm.

The manuscript classifies when those gaps are compatible with robustness. It gives a stochastic rule for any family under a strict ordering and a separate FTPL bound for products of disjoint routes.

[One-pager](FRL-647/v1/summary.md) · [Paper](FRL-647/v1/manuscript.md) · [Lean](FRL-647/v1/lean/Solution.lean) · [Prior work](FRL-647/v1/review/literature.md)

[**FRL-645 · What is the trajectory-based sample complexity and unregularized identifiability of feasible reward sets in multi-agent inverse RL?**](FRL-645/v1/) · A uniform polynomial guarantee fails. Even with full support, bounded logit payoffs can require exponentially many demonstrations in the number of players.

The manuscript proposes sharp one-stage rates, rollout bounds under coverage and a two-design test for the rewards visible through unilateral comparisons.

[One-pager](FRL-645/v1/summary.md) · [Paper](FRL-645/v1/manuscript.md) · [Lean](FRL-645/v1/lean/Solution.lean) · [Prior work](FRL-645/v1/review/literature.md)

[**FRL-641 · Can a tractable adaptive LQG controller close the T^(2/3) to square-root regret gap without closed-loop persistence of excitation?**](FRL-641/v1/) · Well-conditioned local information still allows exponential startup cost. In an identifiable three-state family a Fisher singularity can even coexist with no limiting regret exponent.

The manuscript gives matching bounds for unknown orthogonal actuators, a rate formula for a family of nonlinear response curves and a scalar example with a vanishing actuator.

[One-pager](FRL-641/v1/summary.md) · [Paper](FRL-641/v1/manuscript.md) · [Lean](FRL-641/v1/lean/Solution.lean) · [Prior work](FRL-641/v1/review/literature.md)

[**FRL-643 · Can a polynomial-time online controller achieve square-root regret on unknown bilinear or adversarially switched linear dynamical systems?**](FRL-643/v1/) · A uniform square-root guarantee fails when the comparator knows the modes. In a separate bilinear example even a known, contractive zero-input plant poses a hard planning problem.

The manuscript proposes sharp rates for two hidden scalar modes and a reduction from approximating maximum cut to low regret in a noisy bilinear system.

[One-pager](FRL-643/v1/summary.md) · [Paper](FRL-643/v1/manuscript.md) · [Lean](FRL-643/v1/lean/Solution.lean) · [Prior work](FRL-643/v1/review/literature.md)

[**FRL-642 · Can model-free continuous-time q-learning achieve non-asymptotic sublinear regret on general nonlinear controlled diffusions?**](FRL-642/v1/) · The optimal advantage can support learning from whole episodes. A small parameter count for the diffusion alone gives no such guarantee.

The manuscript proposes matching regret bounds up to logarithms under linear optimal advantage and specified weak smoothness. A change of clock hides action effects even from an exact final payoff.

[One-pager](FRL-642/v1/summary.md) · [Paper](FRL-642/v1/manuscript.md) · [Lean](FRL-642/v1/lean/Solution.lean) · [Prior work](FRL-642/v1/review/literature.md)

[**FRL-149 · Which resolute shifts come from one stationary reward?**](FRL-149/v1/) · Characterization

A prescribed shift is realizable exactly when its change from time zero equals the successor-weighted continuation drift for every action. Lean checks the local test and the classification of initial slices for a finite recursion with bounded survival. The manuscript proves the translation from the stochastic process and the refinements for exponential discounting, support and discount windows. The 2026 journal version of Skalse and Abate has not been read.

[One-pager](FRL-149/v1/summary.md) · [Paper](FRL-149/v1/manuscript.md) · [Lean](FRL-149/v1/lean/Solution.lean) · [Prior work](FRL-149/v1/review/literature.md)

[**FRL-156 · Exact action values need not identify the kernel for goal-dependent policies**](FRL-156/v1/) · Disproof

Two different transition laws on three states give the same exact action values for every state, first action and goal in an open set, under one policy that depends on the goal. Lean checks the finite counterexample and the uniqueness of its action values. The manuscript proves the link to expected returns, a version on the real line with atomic transition laws and a five-state version for every real goal. Optimal goal-dependent policies on infinite state spaces are not settled.

[One-pager](FRL-156/v1/summary.md) · [Paper](FRL-156/v1/manuscript.md) · [Lean](FRL-156/v1/lean/Solution.lean) · [Prior work](FRL-156/v1/review/literature.md)

[**FRL-150 · Can policy iteration cycle when it regroups similar states?**](FRL-150/v1/) · Yes

Policy iteration that rebuilds its state groups in every round can switch between two policies forever, for every number of metric steps and also with the exact metric. Lean checks a two-state family for every finite number of metric steps and one three-state model for 18 or more steps and the exact metric. The convergence of the metrics and the smallest cycling depth are shown outside Lean. The result does not say how often such cycles occur.

[One-pager](FRL-150/v1/summary.md) · [Paper](FRL-150/v1/manuscript.md) · [Lean](FRL-150/v1/lean/Solution.lean) · [Prior work](FRL-150/v1/review/literature.md)

[**FRL-148 · Can a small change in dynamics and constraints expose a hidden reward difference?**](FRL-148/v1/) · Proof

Yes, for every source instance. Two rewards that explain the same expert can prescribe different behavior after an arbitrarily small change of the task. Lean checks the statement as posed, and a stronger version with one fixed pair of rewards when the expert lies in the interior of the regularizer domain. The change is in the transition law. The limits can stay the same. Nothing is claimed for every bounded class of rewards.

[One-pager](FRL-148/v1/summary.md) · [Paper](FRL-148/v1/manuscript.md) · [Lean](FRL-148/v1/lean/Solution.lean) · [Prior work](FRL-148/v1/review/literature.md)
