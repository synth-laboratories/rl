# Which Bellman backups preserve a policy-cover guarantee?

## 1. Results and quantifiers

A learner must decide whether to take a known outside option or follow its fitted values into a badly represented part of the state space. It can lose even if the prediction problem on the comparator's states has **zero** transfer error. There is also a way to use empirical Bellman backups inside policy-cover exploration without paying for the worst prediction error in that part of the state space.

We give four results.

1. **A separation for specific methods.** A three-coordinate example makes a branch worth $1/5$ look worth $8/25$. There is an outside option worth $1/4$. The transfer error is zero for all cover distributions and policies. Least-squares value iteration with the usual confidence bonus plays the inferior branch in all but a logarithmic number of episodes at fixed horizon, with high probability. We also give a failure result for a specified linear Q-learning update. Separately, a class of globally optimistic algorithms must inspect exponentially many leaves to return a near-optimal policy. An incremental policy-cover algorithm succeeds on the two base examples. The proofs specify the readout of each algorithm.
2. **An exact test for projected max backups.** Fix arbitrary transitions and a linear projection at each layer. Allow the rewards to vary. For every policy $g$ obtainable by greedy choices from the feature spaces, let $d_{h,g}$ be its state-action law in layer $h$. The condition is
   $$
     d_{h,g}^{\mathsf T}\Pi_h=d_{h,g}^{\mathsf T}
     \quad\text{for every such }g\text{ and every }h.
     \tag{1}
   $$
   It is necessary and sufficient for these backups to be safe against all outside options. Under a mild reachability condition, it also implies the comparator transfer-error bound for the greedy output, with **no** assumption of Bellman completeness. If (1) fails, an outside comparator with zero transfer error suffices to break that bound. For separate action regressions we classify the feature spaces and sampling measures that pass (1).
3. **A positive result with actual Bellman backups.** Consider a learner starting only at the initial state. It pools continuation data by state, solves successive empirical Bellman equations, and uses the resulting targets in policy-cover exploration. Write $H=(1-\gamma)^{-1}$ in the discounted problem. For a fixed comparator $\pi^*$ the guarantee is
   $$
   V^{\pi^*}-V^{\widehat\pi}
   \le H\sqrt{2A\epsilon_{\rm bias}}+
        \frac{\operatorname{poly}(H,W,J,\log(AN))}{\sqrt N}
   \tag{2}
   $$
   with probability at least $1-\delta$. Here $N$ is a power of two, $J\ge 1+\mathcal I_{N+1}(1)$ is an information gain bound, and the number of real environment steps is at most
   $$
   N\operatorname{poly}(H,W,J,\log(AN/\delta)).
   \tag{3}
   $$
   We give explicit choices in §§6–10. Thus for bounded $H,W$ and a fixed finite feature dimension the accuracy exponent is two up to logarithms, including under misspecification. This exponent is necessary even at zero transfer error. The result addresses the sample-cost question at the end of [Zanette, Cheng and Agarwal, pp. 12–13](https://proceedings.mlr.press/v134/zanette21a/zanette21a.pdf#page=13) under a uniform bound on the transfer errors at the solver iterates. We do not match every dimension or discount factor in the well-specified rates.
4. **Which continuation estimates work.** We give a necessary and sufficient condition on linear pooling operations to preserve the required reward moments for arbitrary state fields. Predictable pooling with this property and controlled weight growth suffices. There is also a version which preserves the original policy-cover fit on *each realized batch*. This matters if the premise is imposed only on the original algorithm's run.

A prohibition on *any* Bellman backup would be false. Incremental exploration and Bellman policy evaluation can occur in the same learner. Even having a polynomial number of calls to a Bellman routine is not an invariant of input-output behavior. One may implement an evaluation recursively or expand the same expression. The restrictions that give actual lower bounds include which predictions must be propagated, how they are fitted, which alternatives are kept optimistic and how a policy is selected. We characterize those restrictions in the indicated models. No assumption in the question defines a disjoint class of all programs called “value algorithms.”

### 1.1. Transfer error

We use the source version [Agarwal, Henaff, Kakade and Sun, Assumption 4.1 and Theorem 4.3](https://arxiv.org/pdf/2007.08459v2#page=15). In particular the target is a policy value with an immediate bonus subtracted. Let $\rho$ be a cover distribution, $b$ a known bonus, $\pi$ a policy and $\phi$ the feature map. For
$$
  f=Q^\pi_{r+b}-b,\qquad
  \theta_*\in\arg\min_{\|\theta\|\le W}
  \mathbb E_\rho(\theta^\top\phi-f)^2,
$$
the test is
$$
  \mathbb E_{s\sim d^{\pi^*},a\sim{\rm Unif}(A)}
     (\theta_*^\top\phi(s,a)-f(s,a))^2\le\epsilon_{\rm bias}.
  \tag{4}
$$
Here $d^\pi$ is the normalized discounted occupancy, with actions omitted when a state law is required. We take a witnessing minimizer if the fit is not unique. The estimation inequalities below apply to each minimizer separately. The transfer promise only has to hold for one of them. The test concerns the population regression. An algorithm does not observe its transfer error.

We consider finite states and actions, including arbitrarily large finite spaces. The bound in (2) has no direct state count. Features may take values in a Hilbert space and have norm at most one. We work in their finite span, so all the matrices below are ordinary matrices independent of the choice of basis. Assume $W\ge1$, rewards in $[0,1]$, and access to independent restarts at the common initial state. A comparator is fixed independently of the data. It need not be optimal. We omit the initial-state argument from scalar values. For finite-horizon models with $H$ reward stages, use stage-indexed features and the uniform mixture of the $H$ occupancy laws, with no discount unless specified.

For (2), condition (4) is required for the actual cover, bonus and continuation policies at the solver steps, as in the on-run formulation of Assumption 4.1. A sufficient, stronger condition is that (4) holds for all those choices irrespective of the run. A statement about one sequence of actor updates alone does not imply a statement about any other such sequence. Section 5 treats the literal same-run interpretation separately. The counterexamples satisfy the transfer premise uniformly.

For (1) the fit uses fixed layerwise projections. When they are least-squares projections, the transfer test uses the corresponding measures and the output policy, with bonus zero. The radius is taken large enough to allow the unconstrained predictions under discussion. This is a classification of the population recursion. No supposition about sampling those measures from the initial state is used to claim an online upper bound for that recursion. Equations (2)–(3) are the online result.

## 2. Two failures with zero transfer error

### 2.1. A regression that sends the wrong value back to the root

There are two actions. At stage one $L$ pays $1/4$ and enters a zero-reward chain. Action $R$ pays zero and reaches one of two states, called high and low, with probabilities $1/5,4/5$. At stage two both actions pay one at high and zero at low. Subsequent rewards are zero. Below the right branch we may attach a full deterministic binary tree of the remaining depth. The choice of actions there has no effect on rewards. Use $H\ge3$.

The stagewise features are the following three coordinates.

| Location | Feature |
| --- | --- |
| Root, $L$ | $e_1$ |
| Root, $R$ | $e_2$ |
| Left chain, either action | $e_1$ |
| High, either action | $e_3$ |
| Low, either action | $e_3/4$ |
| Rest of right tree | $0$ |

Here a fit has separate coefficients in different layers. Equivalently block the features by time. The stage-two fit has predictor $xw$ with $(x,y)=(1,1)$ or $(1/4,0)$. With the actual sampling frequencies,
$$
 \mathbb E x=2/5,\quad \mathbb E x^2=1/4,\quad
 \mathbb E xy=1/5,\quad
 w=4/5.
$$
Consequently the exact backup of the fitted value at the root predicts $8/25$ for $R$. The reward of *every* policy starting with $R$ is $1/5$ in expectation. The root has independent coordinates and can represent both answers. The error is caused by sending one answer in place of the other.

No linear predictor has uniform error less than $1/5$ even at stage two, since $|1-w|$ and $|w|/4$ cannot both be smaller. This lower bound is attained. Independently, the matrix of transitions from the penultimate right layer has exponentially many distinct basis rows. Exact linear representations require dimension $\Omega(2^H)$. The same rank obstruction holds for row $\ell_1$ errors strictly below one, by extracting a strictly diagonally dominant square submatrix. This padding is needed only to illustrate the large dimension of the dynamics. The scalar error occurs in the first two layers.

Take the comparator choosing $L$. At its states every target $Q^\pi_{r+b}-b$ is represented by the indicated independent coordinates, for all policies and all bonuses $0\le b\le H$. In particular the target on the left chain is independent of the current action even for an action-dependent bonus. Crucially the comparator test includes **both** actions at the root. Their exact values for the particular continuation policy, including its shaped reward, are free coordinates.

To check the norm constraint, every target is bounded in absolute value by $U=H(1+H)$. On the high and low states a scalar least-squares solution, if there are observations, is a convex combination of $f/x$ with weights proportional to the sampling masses times $x^2$. Its magnitude is at most $4U$. Unobserved coordinates may be set to any needed comparator values or to zero. Taking $W=6U\sqrt H$ suffices in the blocked representation under **every** training law. The other right rows make constant contributions to the fitting objective. This proves zero transfer error for the entire family of fits. In particular no lower bound against all learners is at work.

The discounted embedding uses a single absorbing left state, an independent unit coordinate for that state and fresh root coordinates. The right branch is as before, with a zero-feature, zero-reward absorbing end. There are four coordinates in total. The chain can be absorbing because for any stationary $\pi,b$ its target after removing the current bonus is independent of its action. Use $U=(1+\bar H)\bar H$ where $\bar H=(1-\gamma)^{-1}$. For $\gamma\ge 19/20$ the population prediction $\gamma\,8/25$ still exceeds $1/4$ and the true value $\gamma/5$ is smaller. Time may be included in the state. The same calculation of the fit works.

### 2.2. A finite-sample lower bound for LSVI-UCB

Use exactly the update of [Jin, Yang, Wang and Jordan, Algorithm 1](https://arxiv.org/pdf/1907.05388#page=6), with regularization one, upper cap $H$, and bonus multiplier $\beta$ fixed for a run of $K$ episodes. The estimate is the ridge fit to reward plus the next maximum, with the usual bonus $\beta\sqrt{\phi^\top\Lambda^{-1}\phi}$ added. The executed action maximizes the estimate. Ties may be broken arbitrarily. The example deliberately lies outside their linear MDP hypothesis.

Fix $0<\delta<1$. Set
$$
 n_0=\max\left\{1000,\left\lceil5000\log
       \frac{2}{\delta(1-\exp(-1/5000))}\right\rceil\right\},
 \qquad \beta\ge (29/100)\sqrt{1+n_0}.
$$
For any standard positive constant in the choice $\beta=c\,dH\sqrt{\log(2dKH/\delta)}$, the inequality holds eventually at fixed $H,d,\delta$. Pre-generate an independent sequence of right outcomes. By Hoeffding and a geometric sum, with probability at least $1-\delta$, every prefix of length $n\ge n_0$ has its proportion $a$ of high outcomes in $[.19,.21]$. This simultaneous assertion holds at the algorithm's adaptive counts.

After $n$ right plays the unbonused high-state ridge prediction, before clipping, is
$$
 w_n=\frac{a}{1/16+15a/16+1/n}
 \qquad(n>0).
$$
All next predictions below this layer are zero on the right. The low-state prediction is $w_n/4$. These numbers are already in $[0,1]$, so adding the bonus and clipping at $H$ preserves them as lower bounds. The root estimate for $R$ is at least
$$
 \frac{n}{n+1}\left(\frac14+\frac{3a}{4}\right)
     \frac{a}{1/16+15a/16+1/n}.
 \tag{5}
$$
The right side is increasing in $a$ and $n$. At $a=.19$ and $n=1000$ it exceeds $.30$. For $n<n_0$ the root bonus alone gives at least $.29$ even after clipping.

After $m$ left plays the left root estimate is at most
$$
 1/4+H\beta/\sqrt{1+m}.
$$
Indeed the same count occurs on the whole left chain. At each layer ridge multiplies the target by $m/(m+1)\le1$, and the bonus adds at most the indicated single-layer amount. Thus whenever $m\ge m_0=\lceil(40H\beta)^2\rceil$ the left estimate is at most $.275$. The learner plays $L$ at most $m_0$ times, giving the following simultaneous conclusions on the displayed event.

* Pseudo-regret is at least $(K-m_0)/20$. For fixed horizon and the specified logarithmic choice of $\beta^2$, this is linear for all sufficiently large budgets.
* The uniform mixture of past policies has loss at least $(1-m_0/K)/20$. A uniformly sampled past policy incurs loss $1/20$ with conditional probability at least $1-m_0/K$.
* If $K\ge m_0+n_0$, recomputing the **entire** final fitted recursion with the bonuses removed still selects $R$. This follows from (5) and the upper bound $1/4$ on the unbonused left estimate.

These are algorithm-dependent statements. They do not assert that every final optimistic iterate is wrong. An independent comparison of candidate policies by rollout can rescue the better branch, if that branch is among the candidates. In §2.4 we consider a different output rule for which optimism itself imposes a sample lower bound.

### 2.3. What happens to a Q-learning update

Use the same episodic instance and the forward semi-gradient update with target $r+\max Q_{\rm next}$, step $1/j$ on the $j$th update of the relevant scalar parameter, and zero initialization. All unrepresented states have prediction zero. The left chain stays at zero and the left root prediction is $1/4$ after its first update. In the order of right visits the high coefficient and root right coefficient are
$$
 w_j=w_{j-1}+\frac{x_j}{j}(y_j-x_jw_{j-1}),\qquad
 u_n=\frac1n\sum_{j=1}^n x_j w_{j-1}.
$$
The previous weight is used because the root is updated first. This is linear Q-learning, not tabular learning on the two separate outcomes.

The interval $[0,1]$ is invariant for $w_j$. Put $z_j=w_j-4/5$. Its recursion is
$$
 z_j=(1-1/(4j))z_{j-1}+\xi_j/j,
$$
where $\xi_j$ is a centered conditional noise of magnitude at most two. The product from $j+1$ through $n$ is bounded by $((j+1)/(n+1))^{1/4}$ by summing reciprocal indices. The sum of squared coefficients of the $\xi_j$ is at most $5/\sqrt n$ by comparison with $\sqrt2\sum_{j\ge1}j^{-3/2}/\sqrt n$. Azuma's inequality yields
$$
 \Pr\big\{|z_n|>(n+1)^{-1/4}+t\big\}\le 2\exp(-t^2\sqrt n/40).
$$
Also $u_n-(2/5)n^{-1}\sum_{j=1}^n w_{j-1}$ has two-sided tail at $t$ at most $2\exp(-nt^2/2)$. Both bounds are summable at each fixed positive $t$. Thus $w_n\to4/5$, $u_n\to8/25$ almost surely. These statements are about the pre-generated right sequence and hence apply to all sampling rules taking infinitely many right samples. With infinite visits to both root actions, the greedy recommendation is eventually wrong almost surely. There is no guarantee here about every possible stepsize, sampling reweighting or representation.

### 2.4. Paying for unseen leaves

Now consider a class defined by output behavior. There is a known option with value $1/4$ and a depth-$l$ deterministic binary decision tree on the other branch, with $M=2^l$ leaves. The total horizon is $H=l+O(1)$. There is a single unknown payoff at each leaf. Equivalently, known rewards at three final states $0,1/8,1$ may be used, with one unknown deterministic transition per leaf. A restart or a single trajectory can reveal at most one leaf. The base instance has one leaf with reward $1/8$ and zeros elsewhere. For each leaf there is a completion changing only that leaf to one. Use independent coordinates for the two root actions and the left chain, and zero features everywhere on the right below the root. Global error is bounded below by a constant, and many layers have exponentially many distinct deterministic successors. On **all** completions the left comparator has zero transfer error by the argument of §2.1. It is optimal on the base instance. It need not be optimal on a completion.

Consider any algorithm, with arbitrary sampling and internal computations, satisfying both conditions below.

* On each completion, with probability at least $1-\delta$ its returned upper estimate for the right action is at least $1/2$. In particular pointwise global optimism for the true optimal value suffices. Its left estimate is at most $3/8$ on the same event, as it would be if it simply used the disclosed left value.
* It recommends an action greedy to within **strictly less** than $1/8$ of the larger estimate. For a randomized recommendation the chosen action is included in the randomness here.

These conditions force a right recommendation with probability at least $1-\delta$ on every completion. They cover exact optimistic planning that keeps all consistent leaves possible, and max backups preserving an upper bound at an unseen leaf and along its ancestors. A learner that recommends using a separate pessimistic or validation rule need not belong to this class.

Couple each completion to the base instance until the changed leaf is first sampled. Even at an adaptive stopping time the probabilities of a right recommendation differ by at most the base probability of having sampled that leaf. If a left recommendation on the base instance has probability at least $1-\delta$, every leaf must have been sampled there with probability at least $1-2\delta$. Summing proves
$$
 \mathbb E_{\rm base}[\text{episodes}]\ \ge\ (1-2\delta)2^l .
 \tag{6}
$$
In fact a budget $m$ gives probability at least $1-\delta-m/2^l$ of a loss of at least $1/8$ on the base instance. Deterministic enumeration suffices in $2^l$ episodes. This is a sharp exponential separation for the stated global optimism class. The same proof works with discount $\gamma=1-1/(2H)$, since the high payoff is then worth at least $1/2$.

The distinction between optimism and the comparator guarantee is essential. Competing with the left comparator on a completion does **not** require finding its exceptional leaf. Requiring a near-optimal policy there without any transfer hypothesis on that completion's optimum would be a stronger task. Nor does (6) require a single simultaneous confidence statement over all completions. The probability calculation uses each one separately.

### 2.5. An explicit policy-cover run and the radius issue

Consider the discounted high–low example of §2.1 and the discounted **base** tree of §2.4. We do not claim the same sign for the actor update on the altered-leaf completions. On these two base instances a simple choice of the parameters of [Algorithms 1–3](https://arxiv.org/pdf/2007.08459v2#page=8) suffices. Start with the uniform cover. Take $\lambda=4,\ \beta=1/2$ in the bonus rule of Algorithm 2 so that no bonus fires, regardless of the covariance sample. This $\beta$ is a leverage threshold, unrelated to the multiplier in §2.2. Use the first critic and one exponentiated actor update, including the initial and updated policies in the comparison as for $T=2$. A root action has mass $(1-\gamma)/2$ in the cover because the root is never revisited. Its conditional return label in Algorithm 1 is bounded by one in these examples. The two means differ by at least $1/20$. With $O(\bar H\log(1/\delta))$ samples both counts suffice to estimate both means within $1/100$ with probability at least $1-\delta$, by the binomial lower tail and Hoeffding. The independent root fits are their two sample averages. The radius above suffices also for this empirical fit since all observed returns are in $[0,1]$. The root log odds in favor of $L$ after the update are at least $.03\eta$ for learning rate $\eta$. Taking $\eta\ge(100/3)\log(4/\varepsilon)$ makes the right mass at most $\varepsilon/4$. Each policy continuing on the left has the same left value. An independent comparison to accuracy $\varepsilon/4$ of the candidate values costs $O(\varepsilon^{-2}\log(1/\delta))$ returns. This proves polynomial cost, including if one appends the unused last critic update. Geometric lengths can be capped by a union bound on their tails. The example needs no oracle for the comparator. The full theorem below is for general instances and uses active cover growth.

A technical point in applying [Appendix F of the preprint](https://arxiv.org/pdf/2007.08459v2#page=48) is worth recording. Altering orthogonal coordinates cannot hurt the other predictions, but it can leave the ball. For example take two orthogonal basis inputs with target one on each, radius one, and training and test laws concentrated on the first and second respectively. The fitted first coordinate consumes the whole radius. Our examples use a radius that allows the extension. More generally, with a fixed finite feature matrix and bounded targets a uniform finite radius allowing all unconstrained fits, with a suitable choice on unobserved rows, can be obtained as follows. One should not infer a polynomial bound on it without a conditioning argument.

Use independent columns spanning the full evaluation space, with rank $k$. For positive row weights the weighted least-squares solution is a convex combination of the interpolating solutions on the nonsingular $k$-row subsets. To see this, expand the normal determinant by Cauchy–Binet. A subset contributes the product of its row weights times its squared determinant. In Cramer's numerator replace the corresponding feature column in the second factor by the target. The ratio on each contributing subset is the interpolating coordinate. This proves the formula and bounds the norm uniformly for bounded targets. With zero weights, add positive weights tending to zero and take a cluster point. Independent blocks can be handled separately, setting missing comparator coordinates directly. For (1) arbitrary linear projections are allowed, and this radius discussion is needed only when translating least-squares examples into (4).

## 3. An exact criterion for fitted max backups

Let a finite $H$-stage process have an arbitrary fixed start distribution $\nu$, transition operators $P_h$ and a finite common action set. Each feature space $F_h$ is a linear subspace of the real functions on the layer's state-action pairs, containing the constant functions. Fix a linear projection $\Pi_h$ onto $F_h$, with $\Pi_h^2=\Pi_h$. For this section use the population recursion
$$
 \widehat V_{H+1}=0,\qquad
 q_h=\Pi_h(r_h+P_h\widehat V_{h+1}),\qquad
 \widehat V_h=\max_a q_h(\cdot,a),\qquad
 g_h=\operatorname{greedy}(q_h).
 \tag{7}
$$
Break ties by a fixed action ordering. There are no confidence bonuses at readout. Let $\mathcal G$ be the product of the sets of greedy choices from each $F_h$ with this tie rule. Membership does not refer to $r$. The policy $g$ returned by (7) belongs to $\mathcal G$.

We may attach an independent outside option of value $c\in[0,H]$. Its value is known, its branch has no effect on the fitted recursion, and the entry decision compares $c$ with $\nu^\top\widehat V_1$. This can be realized with a new initial decision, rewards $c/H$ on a separate chain and independent features at the decision and on the chain. Running (7) on the inside branch is unchanged. A policy entering that branch follows the fitted greedy feedback. Say the recursion respects the outside option if its *true* output value is at least $c$ for all $c$ and all $r_h$ with entries in $[0,1]$.

**Theorem 1.** The following three conditions are equivalent.

1. Equation (1) holds.
2. For every such reward, (7) gives the true value of its own greedy policy at the start, and this value is maximal over $\mathcal G$.
3. The recursion respects the outside option.

Further, define the occupancy defect by
$$
 D=\max_{g\in\mathcal G}\sum_{h=1}^H
 \min_{v\in{\rm range}(\Pi_h^{\mathsf T})}\|d_{h,g}-v\|_1 .
$$
The supremum of the shortfall against the outside option is at least $D/2$. There is a finite linear programming formula for this supremum.

**Proof.** For any $p\in\mathcal G$ and any sequence of candidate values $U_h$ with $U_{H+1}=0$,
$$
 V^p-\nu^\top U_1
 =\sum_h d_{h,p}^{\mathsf T}(r_h+P_h U_{h+1}-U_h).
 \tag{8}
$$
An occurrence of $U_h$ as a state-action vector denotes replication across actions. This is the telescoping identity obtained by pushing the next value through the actual transitions. Under (1) the right side at $U=\widehat V$ equals $\sum_h d_{h,p}^\top(q_h-\widehat V_h)$. Every term is nonpositive and they all vanish for $p=g$. This proves the second statement, which implies the third.

To prove necessity, first observe the finite-dimensional dual identity
$$
 \min_{v\in{\rm range}(\Pi^\top)}\|d-v\|_1
 =\max_{z\in\ker\Pi,\ \|z\|_\infty\le1}d^\top z .
 \tag{9}
$$
Indeed minimize $\sum t_i$ subject to $-t\le d-\Pi^\top y\le t$ over free $t,y$. The two nonnegative dual vectors sum to the all-ones vector, and their difference ranges over precisely the feasible $z$. Strong duality applies to this feasible finite linear program with finite optimum. Also $d\in{\rm range}(\Pi^\top)$ iff $\Pi^\top d=d$, by idempotence.

Choose a maximizing policy $p$ in $D$ and optimizing $z_h$ in (9). Take $f_h\in F_h$ realizing $p_h$, with $\|f_h\|_\infty\le1$, possible by positive rescaling. Write $u_h=\max_a f_h(\cdot,a)$ and $u_{H+1}=0$. Fix $0<t<1/4$ and set
$$
 r_h=\frac12+t(f_h-P_h u_{h+1})-(1/2-2t)z_h .
 \tag{10}
$$
These rewards are in the unit interval. Backward substitution shows that $q_h=(H-h+1)/2+t f_h$. The projection kills the last term in (10), the next value cancels $-tP_h u_{h+1}$, and constants are preserved. The greedy policy is exactly $p$, including ties. Equation (8) shows
$$
 \nu^\top\widehat V_1 - V^p=(1/2-2t)D.
$$
The predicted value is strictly inside $[0,H]$. For $D>0$ take $c$ arbitrarily close to it from below. Then the greedy comparison rejects $c$ strictly and incurs a shortfall approaching $(1/2-2t)D$. Send $t$ to zero. This proves necessity and the quantitative lower bound. The case $D=0$ is immediate.

For the exact supremum enumerate the finitely many deterministic feedback policies $p$. Fix one, replace each maximum in (7) by its value at $p_h$, and impose all its greedy comparisons. Comparisons to actions with higher tie priority must be strict. Include $0\le r_h\le1$, $0\le c\le H$ and the comparison to $c$, strict if entry loses the tie. All constraints are linear. Discard an infeasible pattern, testing strict feasibility by maximizing a common slack on strict rows with slack capped at one. In a nonempty pattern relax the strict rows and maximize $c-\sum_h d_{h,p}^\top r_h$. The relaxation gives the supremum because points in it can be mixed with a strictly feasible point in the same pattern. Take the maximum with zero across all these programs. This proves the formula without an efficiency assertion. $\square$

The necessity example has zero transfer error for the comparator taking the outside option. In the layerwise least-squares case use independent coordinates on the outside chain and both entry actions. All the inside errors are invisible to (4) except through the **true** value of entering with the specified continuation, a free scalar in the comparator regression. For any fixed finite design a large enough radius suffices by §2.5. This does not force (7) to send that true value to the entry decision. The assignment (10) tests the entire greedy class, including choices that could require different rewards to realize.

### 3.1. From the test to comparator performance

Suppose every state under consideration can be reached with positive probability by a prefix from $\mathcal G$. For instance it suffices that each $F_h$ includes arbitrary functions of the action alone. Then all open-loop action sequences belong to the prefix class, and a reachable state has a positive-probability path for one of these sequences. Unreachable states can be ignored for the performance statement.

**Theorem 2.** Under (1), the policy $g$ in (7) is greedy at each reachable state for
$$
 \widetilde q_h=\Pi_h Q_h^g,\qquad Q_h^g=r_h+P_h V^g_{h+1}.
 \tag{11}
$$
In particular, writing $d_h^*$ for the state law of any comparator,
$$
 V^{\pi^*}-V^g
 \le H\sqrt{2A\epsilon_{\rm bias}},\qquad
 \epsilon_{\rm bias}=\frac{1}{HA}
  \sum_h\mathbb E_{s\sim d_h^*}\sum_a(\widetilde q_h(s,a)-Q_h^g(s,a))^2 .
 \tag{12}
$$
In the least-squares case this is (4) for the fixed projections discussed in §1.1. Together with the outside-option construction this is an iff test for a uniform transfer bound when such outside options are allowed and error is evaluated on the executed policy's true continuation. If the initial choice takes the outside option, specify the same fitted $g$ for the unused inside continuation.

**Proof.** Let $E_h=\widehat V_h-V_h^g$. Under every prefix from $\mathcal G$ ending just before stage $h$, the expectation of $E_h$ is zero. Apply (8) on the suffix, extending this prefix by $g$. Every residual in its expectation vanishes by (1) and the greedy equality. This need not give pointwise equality of state values.

Fix any such prefix at stage $h$, with state law $\alpha$. Follow it by either $g_h$ or a greedy choice $p_h$ for (11), breaking ties by the prescribed rule. Both lie in the stage class. The expected value of $\Pi_h P_h E_{h+1}$ under either state-action law equals that of $P_h E_{h+1}$ by (1), and is zero by the suffix assertion. As $q_h-\widetilde q_h=\Pi_h P_h E_{h+1}$, this gives
$$
 0\le \mathbb E_\alpha[\widetilde q_h(s,p_h(s))-\widetilde q_h(s,g_h(s))]
 =\mathbb E_\alpha[q_h(s,p_h(s))-q_h(s,g_h(s))]\le0.
$$
The left integrand is nonnegative. Varying the prefix proves the pointwise greedy assertion. This step is why merely proving optimality within $\mathcal G$ at the original start would be insufficient.

Finally use (8) with the comparator and $V^g$ in the ordinary performance-difference formula. At each state the difference of the two action distributions has Euclidean norm at most $\sqrt2$. Dropping its nonpositive inner product with $\widetilde q_h$ and applying Cauchy–Schwarz proves (12). For an outside option the algorithm attains exactly the larger of $V^g$ and $c$. If the comparator enters with probability $p$ and has conditional inside value $V^{\rm in}$, then
$$
 p V^{\rm in}+(1-p)c-\max(V^g,c) \le p(V^{\rm in}-V^g).
$$
The only relevant squared errors are on the inside layers, since the two true entry action values and the outside chain have independent coordinates. The new averaged error is $pH\epsilon_{\rm bias}/(H+1)$. Applying (12) to the conditional comparator suffices, since $pH\le\sqrt{pH(H+1)}$. At $p=0$ the comparison follows directly from the achieved value. Thus the bound holds with the extra initial stage and uniform time normalization. $\square$

### 3.2. Approximate backups

There is a useful perturbation version. Suppose the fitted scores lie in $F_h$ and
$$
 \|q_h-\Pi_h(r_h+P_h\widehat V_{h+1})\|_\infty\le\alpha_h .
$$
The residual $e_h$ inside this norm belongs to $F_h$. Treat it as a reward perturbation. Since $\Pi_h e_h=e_h$, the computed recursion is exact for $r+e$. The proof of Theorem 2 works for arbitrary real rewards. Its greedy assertion compares actions for $\Pi_h Q_h^{g,r+e}$. This vector differs from $\Pi_h Q_h^{g,r}$ by at most $\|\Pi_h\|_{\infty\to\infty}\sum_{j\ge h}\alpha_j$ in uniform norm, using the *same* $g$ for both continuations. Thus (12) holds for the original reward and its original transfer error with the additive term
$$
 2\sum_h\|\Pi_h\|_{\infty\to\infty}\sum_{j\ge h}\alpha_j .
$$
This requires control of numerical or sampling errors in the fitted scores. It puts no small uniform approximation condition on the distance of a true Bellman target to $F_h$. In particular there is no product of the projection norms across time. A bonus outside $F_h$ that changes the greedy class need not satisfy this result.

### 3.3. What the test means for actionwise regression

Consider weighted least squares with strictly positive weight $\mu_h(s,a)$ and a separate linear space $F_{h,a}$ containing constants for each action. Assume at least two actions and restrict the layer sets to reachable states. The following conditions are jointly equivalent to (1).

* At each stage all actions use the same partition into cells. Each $F_{h,a}$ is the **full space** of functions constant on the cells.
* Inside any cell, for each action, normalizing its regression weights within the cell gives the conditional state law for **every** prefix of cell-based policies reaching the cell.

To prove this, fix a layer and abbreviate a reachable prefix law by $d(s)$. For a deterministic stage choice $p$ from the greedy class the weighted normal equations make (1) equivalent to
$$
   \frac{d(s)}{\mu(s,a)}{\bf1}_{\{p(s)=a\}}\in F_a
   \quad\text{for all }a.
   \tag{13}
$$
Necessity and sufficiency here follow because the residual space is precisely the orthogonal complement for the weighted inner product. The prefix may be changed independently of the stage choice. We may take a convex combination of finitely many such $d$ positive at every state, by reachability and the inclusion of action constants. Use this positive mixture for the next argument.

First $w_a=d/\mu(\cdot,a)\in F_a$ by choosing $a$ everywhere. The natural cells of $F_a$ identify two states if every member has the same value there. There is a single member taking distinct values on the distinct cells. A generic linear combination of a basis avoids the finitely many proper hyperplanes of equality. Compare it to a constant at a second action, keeping all other actions strictly below, and vary the threshold in the gaps. Equation (13) places $w_a$ times each upper-set indicator in $F_a$. Taking differences gives $w_a$ times each cell indicator. Since $w_a$ is positive and constant within each natural cell, $F_a$ contains every cell indicator.

Next if a second action $b$ can distinguish two states in one $a$-cell, a threshold comparing this $b$ score with a constant at $a$ makes the indicator in (13) distinguish them as well. This is impossible. Reversing the roles proves equality of the partitions. Every deterministic cell-based choice is now realizable. Returning to *each* actual prefix law, (13) with constant choices says precisely that $d(s)/\mu(s,a)$ is constant inside each cell, which is the second condition. Conversely these conditions give (13), proving sufficiency. Randomized mixtures of such prefixes obey the same conditional-law assertion whenever the cell has positive mass.

For example, a forced fresh fair draw of a bit may precede the last action. The two bit values may share a cell and have very different action rewards. If every prefix has this conditional law and both action regressions use it, the test passes. The fitted reward vector need not equal the true rewards on either bit. This example violates the requirement that all rewards be exactly represented.

For context, occupancy ratios are a standard way to turn a fitting error into a policy-value error. See, for instance, the offline evaluation problem of [van der Laan and Kallus](https://arxiv.org/pdf/2607.05375#page=1). The issue in (1) is the *necessity* of preserving a whole endogenous greedy class for a particular control recursion. The conditions are not claimed for arbitrary off-policy evaluation procedures.

## 4. What a separation can and cannot require

The negative part of §2 requires no narrow comparator classes, bad initial coverage or small statistical fluctuations. The actual right outcomes suffice to induce a bad least-squares backup in §2.1. In §2.4 it is maintaining optimism on all the specified alternatives **at recommendation** that forces the exponential search. The lower bound would apply to a policy-gradient program too if it imposed that same recommendation rule. The well-known hardness phenomenon for learning with globally inaccurate features, as in [Lattimore, Szepesvári and Weisz](https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=3), does not itself imply either separation.

There is a second sense in which global optimism is relevant. Suppose the prediction used below the root is constant on high and low in §2.1, is required to dominate their individual optimal values, and is backed up exactly at the root. The common prediction must be at least one. A greedy comparison with the known left value then fails even with the true model. This explains a pointwise-optimism obstruction. The calculation for Algorithm 1 in §2.2 is needed because a misspecified implementation need not actually remain optimistic at every state.

A universal classification by whether an algorithm takes maxima, evaluates a value function or calls a policy update has no such force. The same numerical recursion can have both policy and value interpretations. Here are two precise ways to see the distinction.

* Any pointwise linear projection inserted into a one-step decision procedure has a residual subspace. Theorem 1 tests it against the laws generated by that procedure over the allowed reward family. If rewards were restricted to a smaller family, the necessity construction (10) would have to be checked against that restriction.
* An empirical Bellman evaluation used as an input to regression has a different requirement. Its job is to deliver certain **moments** of a continuation return. Prediction of the optimal action at every successor is unnecessary for that purpose. We next characterize one such interface and use it in an exploration algorithm.

## 5. Bellman evaluation with pooled successors

Take $m$ independent draws of a root state-action pair from a fixed $\rho$. Here “root” means the beginning of a critic rollout, which may be far from the start of the environment. Take the root action, then run a fixed Markov policy $\pi$. Use $D$ reward steps numbered $0,\ldots,D-1$. Let $\Phi$ have rows equal to the initial features. At each depth $h\ge1$, $C_h$ is the zero-one incidence matrix of the current states of the $m$ samples, with one column for each distinct state at that depth. The same rollout may revisit a state at another depth.

For now consider full batches of equal length. Before drawing the actions and outcomes at depth $h\ge1$, choose an $m\times m$ pooling matrix $L_h$ from the available past and the current states. The principal case is
$$
 L_h=C_h(C_h^\top C_h)^{-1} C_h^\top .
$$
It averages the rows visiting a given state. Starting at the last reward, use
$$
 Y_h=R_h+\gamma L_{h+1}Y_{h+1},\qquad
 R_0=r_0,\quad R_h=r_h+b_h\quad(h>0),
 \tag{14}
$$
with a zero term beyond the horizon. Rewards here are sample vectors. At depth $h>0$, $L_hY_h$ is a tabular estimate of the state value obtained by a one-step empirical Bellman update on the visited states alone. The randomized actions are averaged using sampled frequencies under $\pi$. There is no need for repeated observations of every action. Regress $Y_0$ on the initial features, constrained to the ball of radius $W$. The missing immediate bonus in $R_0$ implements (4).

These updates can change the fit. With two distinct unit basis features at the roots, both transitions into the same next state, and two terminal rewards zero and one from a random policy there, the two-step labels become $(\gamma/2,\gamma/2)$ instead of $(0,\gamma)$. With a nonbinding ball they change both fitted coordinates. A stochastic successor after the common state with a reward attached one step later gives the same effect at the next discount power. The learning rule in §§6–10 actually uses the changed fits.

### 5.1. An exact conservation test

Set $W_0=\Phi$ and $W_h=L_h^\top W_{h-1}$, using $W_h$ only in this section for a matrix of propagated weights. For fixed batch geometry, the necessary and sufficient condition to cancel all intermediate state fields in the projected telescoping identity is
$$
          (W_h-W_{h-1})^\top C_h=0,\qquad 1\le h<D .
          \tag{15}
$$
In fact put arbitrary $v_h=C_h u_h$ at the intermediate depths and $v_D=0$. For any root target vector $f$ define $\xi_0=R_0+\gamma v_1-f$ and $\xi_h=R_h+\gamma v_{h+1}-v_h$ for $h>0$. Expand (14) to get
$$
 \Phi^\top(Y_0-f)
 =\sum_{h=0}^{D-1}\gamma^h W_h^\top \xi_h
   +\sum_{h=1}^{D-1}\gamma^h (W_h-W_{h-1})^\top v_h .
 \tag{16}
$$
Equation (15) is sufficient. For $\gamma>0$ and independent choices of all the fields it is necessary, by using just one field and one indicator at a time. This is a pointwise test for this identity, not a necessity claim for statistical consistency under a restricted transition family.

A single step that must work for **every** input weight matrix satisfies $L_h C_h=C_h$. For nonnegative row-stochastic pooling, this is equivalent to mixing only samples at the same state. If the transpose must also be nonexpansive in Euclidean norm, the exact condition in that family is double stochasticity. Sufficiency follows by squaring each average, then summing. Conversely the column sums have mean one and, by applying $L_h^\top$ to the all-ones vector, mean square at most one. They must all be one. These tests allow more than uniform averaging. For a restricted set of initial features, (15) itself can be weaker.

Take the fields in (16) to be the true finite-tail state values and the target to be $f_D=Q^\pi_{r+b,D}-b$ evaluated at the sampled pairs. The innovations $\xi_h$ are conditionally centered, and independent across rows conditional on the past at that depth. At zero we condition also on the root actions. Predictability of the pooling matrices matters here. Choosing them after observing the current rewards can introduce bias even if (15) holds. Equations (15)–(16) then give an unbiased feature moment and martingale variance bounds. Nothing requires the fitted linear model to predict the conditional values at the intermediate states.

### 5.2. The same realized run of the original algorithm

A related, stronger algebraic condition allows direct transfer of a guarantee that was given only for the original run. In [Algorithm 1](https://arxiv.org/pdf/2007.08459v2#page=8) use the realized geometric stopping times, so the backward recursion has coefficient one, a zero continuation on a terminated row and no further reward on that row. At each positive depth group living trajectories by their current state **and their root feature**. Apply the empirical Bellman average within each group. Extend the matrix by identity on stopped rows, with zero padding of all the rewards after termination. Every such matrix satisfies $\Phi^\top L_h=\Phi^\top$. Therefore the fitted cross moment equals that from the individually stopped returns, for every batch. The same holds if the immediate bonus is subtracted before fitting.

The design is unchanged, so the two squared-loss objectives differ by a constant in the parameter. Use the same deterministic rule on the minimizer set, for example its least-norm member. Every actor and cover can be coupled to the original one by induction. Exact invariance for **all** reward arrays on a fixed full-length batch is equivalent to $\Phi^\top L_1\cdots L_h=\Phi^\top$ for each prefix, by turning on only that depth's reward. The variable-length version only needs this on the living columns. This calculation is about the exact critic minimization in [Algorithm 3](https://arxiv.org/pdf/2007.08459v2#page=10). A finite optimization procedure inspecting individual labels can behave differently.

The same-run construction deliberately preserves the sufficient statistics. It does not establish an improvement in complexity for that run. The following learner uses the less restrictive (15). Its upper bound is proved afresh. For comparison on the statistical distinction between bootstrapping and rollouts in policy evaluation see [Mou and Qian](https://arxiv.org/pdf/2411.09731#page=1).

## 6. A learner with inverse-square sample cost

We give details of the construction behind (2). The comparatively large numerical constants keep the roles of the estimation, optimization and stopping arguments separate. All logs are natural unless a base is displayed. Use $0<\gamma<1$, $N=2^l\ge2$, $H=(1-\gamma)^{-1}$ and the information bound
$$
 J\ge1+\sup_{\pi_1,\ldots,\pi_{N+1}}\log\det
       \left(I+\sum_{i=1}^{N+1}\mathbb E_{d^{\pi_i}}\phi\phi^\top\right).
 \tag{17}
$$
This is the quantity of [Definition 4.2](https://arxiv.org/pdf/2007.08459v2#page=12), plus one. A known upper bound is enough. In dimension $d$ take $J=1+d\log(N+2)$. Larger than necessary upper bounds are permitted. Let $R=H(1+H)$ and choose
$$
 \begin{aligned}
 D&=\lceil H\log(RN)\rceil,\qquad
 D_0=20(R+W+1)\sqrt{(D+1)J},\\
 B&=D_0\sqrt{1+32J},\qquad
 Q=10(B+H+W+1)\sqrt{l+1},\\
 L&=1+\log(A\sqrt N),\qquad C=128 Q L .
 \end{aligned}
 \tag{18}
$$
Here $Q$ without a policy superscript is a scale constant. These parameters have only polynomial dependence on $H,W,J,\log(AN)$. In particular the width bonus will not increase the label bound $R$ as $C$ increases.

**Cover.** Add one uniform policy initially. Each time a policy is added, draw **one** independent discounted occupancy sample from it by a geometric roll-in and record its feature $x_i$. Repetitions of the same policy count as separate additions. Let $n$ denote the number added. Maintain
$$
 \widehat M_n=I+\sum_{i=1}^n x_i x_i^\top,\qquad
 \rho_n=n^{-1}\sum_{i=1}^n d^{\pi_i}.
$$
Draw a fresh sample from $\rho_n$ by drawing a policy index uniformly with replacement and repeating its roll-in. This uses fresh trajectories, not a draw from the empirical set of $n$ features. To estimate an action value, continue from the sampled pair before resetting.

**Epochs.** Freeze the matrix and cover at the start of an epoch, first at $n=1$. For a pair with feature $x$ set
$$
 s(x)=\max\{N^{-1/2},\sqrt{x^\top\widehat M_n^{-1}x}\},
 \qquad b(x)=\min\{H,Cs(x)\}.
 \tag{19}
$$
We use $s(x)$ for a scalar width, writing the actual states as $u$ when confusion is possible. A state is known if all its actions satisfy $Cs(x)\le H$. In an unknown state force an action attaining the largest width, so its bonus is $H$. Use the solver below to choose a single policy. Add this policy repeatedly, with fresh occupancy draws, until the current determinant has at least doubled from the frozen one or $N$ additions beyond the initial policy have been made. If necessary start a fresh epoch. Use at most
$$
 E_0=2+\lceil33J/\log 2\rceil
$$
epochs, declaring the run unsuccessful if another would be needed. Save each epoch's policy. At the end select the best by fresh original-reward evaluation, as specified in §10. The use of determinant doubling is related to [COPOE, §3](https://proceedings.mlr.press/v134/zanette21a/zanette21a.pdf#page=4).

**Solver.** Its training phase makes $N$ successive actor decisions in an attempt, using one randomized critic estimate per decision. Its validation phase samples the resulting policies on several accuracy scales. Repeat a logarithmic number of attempts to find a high shaped-value policy in each epoch. The following sections specify the estimates, stopping rules, step budgets and final comparison.

### 6.1. What one covariance sample per addition buys

Write $\Sigma_i=\mathbb E_{d^{\pi_i}}\phi\phi^\top$ and $M_j=I+\sum_{i\le j}\Sigma_i$. These matrices are for analysis. The next policy may depend on all earlier observations. Before the next occupancy sample, its covariance is predictable. To reason about a full $N+1$ additions even if an algorithm aborts, continue with arbitrary fixed policies and fresh draws for analysis.

Define $T_j=\sum_{i\le j} x_i^\top M_i^{-1}x_i$. The current index in $M_i$ is deliberate. By conditional expectation,
$$
 \mathbb E T_{N+1}
 =\mathbb E\sum_{i\le N+1}\operatorname{tr}(M_i^{-1}\Sigma_i)
 \le \mathbb E\log\det M_{N+1}\le J .
 \tag{20}
$$
For the first inequality conjugate each increment by $M_{i-1}^{-1/2}$ and use $t/(1+t)\le\log(1+t)$ on its eigenvalues. This works for random policies since (17) is a pathwise bound on any sequence of policy covariances.

Cauchy–Schwarz gives $x_ix_i^\top\preceq(x_i^\top M_i^{-1}x_i) M_i$. Consequently
$$
 \widehat M_j\preceq (1+T_j)M_j,\qquad
 \log\det\widehat M_j\le J+T_j .
 \tag{21}
$$
For the log bound use concavity about $M_j$, drop the nonpositive trace contribution from the population covariances and use $M_j^{-1}\preceq M_i^{-1}$ for $i\le j$. In particular (21) does not multiply $\log(1+T_j)$ by an ambient dimension. With probability at least $31/32$, $T_{N+1}\le32J$. This bounds the number of epochs by $E_0$. At an epoch start $n$, call the past good if $T_n\le32J$. We will condition on this predictable past alone in the solver estimates.

There is a second useful bound. Put $a_i(x)=x^\top\widehat M_{i-1}^{-1}x$ with $\widehat M_0=I$, and denote by $m_i$ its conditional mean under the next policy. Since $0\le a_i\le1$, the determinant lemma gives
$$
 \mathbb E\sum_{i\le N+1} m_i
 =\mathbb E\sum_{i\le N+1}a_i(x_i)
 \le 2\mathbb E\log\det\widehat M_{N+1}\le4J.
 \tag{22}
$$
Hence $\sum m_i\le128J$ except with probability $1/32$. Prior to a doubling, $\widehat M_{i-1}\preceq 2\widehat M_n$ for the epoch's frozen matrix. All relative eigenvalues are at least one and their product is below two. Equation (19) then gives over the $N$ new additions
$$
 \frac1N\sum_{i=2}^{N+1}\mathbb E_{d^{\pi_i}} b_i
 \ \le\ C\sqrt{(1+256J)/N}
 \tag{23}
$$
by Cauchy–Schwarz, where $b_i$ is the bonus that produced $\pi_i$. A single frozen policy may occur many times. The expectations in (23) are those of the indicated policies at the actual history. They are not conditioned on the terminal success event.

## 7. A critic with small conditional bias

Fix a good epoch start. Write $\rho=\rho_n$, $\Sigma=\mathbb E_\rho\phi\phi^\top$ and $G=\Sigma+I/N$. Every conditional estimate here holds also after the solver has chosen its current policy. By (21),
$$
 \widehat M_n\preceq (1+32J)NG,\qquad
 \mathbb E_\rho\|\phi\|_{G^{-1}}^2=\operatorname{tr}(\Sigma G^{-1})\le J .
 \tag{24}
$$
For the trace bound use $\operatorname{tr}(\Sigma G^{-1})\le\log\det(I+N\Sigma)$. A mixture of discounted occupancies is itself the occupancy of a stationary policy. Indeed, normalize the mixture state-action masses by state, arbitrarily at zero masses. The discounted flow equations are linear in the masses and have a unique solution for this normalized policy by contraction. Thus (17) bounds the last determinant by repeating that policy. This argument requires no knowledge of the normalized mixture by the learner.

### 7.1. The regression estimate

For any batch size $1\le m\le N$ draw independent roots from $\rho$ and use the uniform state pooling in (14). Define
$$
 \widehat\Sigma=\Phi^\top\Phi/m,\qquad
 \widehat y=\Phi^\top Y_0/m,\qquad y=\mathbb E_\rho[\phi f].
$$
Let $\widehat\theta_m$ minimize the resulting empirical objective in the $W$-ball. Choose the least-norm minimizer when needed. For $p_m(x)=x^\top\widehat\theta_m$ and $p_*(x)=x^\top\theta_*$ we claim
$$
 \mathbb E\|\widehat\theta_m-\theta_*\|_G^2\le D_0^2/m,
 \qquad
 \mathbb E(p_m(x)-p_*(x))^2\le B^2 N s(x)^2/m.
 \tag{25}
$$
Use the same $D$ as in (18) at every level. Dropping the tail changes $f$ by at most $R\gamma^D\le1/N$. The bound $R$ includes the bonus since $0\le b\le H$. Apply (16) with the initial weights replaced by the rows $G^{-1/2}\phi_i$ transposed. At each depth the sum of squared lengths of the weights is at most its initial value, by the contraction of averaging. For the true truncated fields the innovations are bounded in magnitude by $R$, since each realized one-step reward plus discounted true remainder and its conditional expectation lie in $[0,R]$. Cross terms vanish across rows by conditional independence, and across depths by conditional centering. Therefore
$$
 \mathbb E\left\|\frac{1}{m}\sum_i
           G^{-1/2}\phi_i (Y_{0,i}-f_D(x_i))\right\|^2
 \le D R^2 J/m .
$$
In this formula $x_i$ as an argument of $f_D$ denotes the actual sampled state-action pair. Function values need not depend only on its feature. The notation $p_m(x)$ and $s(x)$ always takes a feature as argument. Variation of the root moment with $f_D$ contributes at most $R^2J/m$ in mean square by independence. The difference of population moments for $f_D$ and $f$ has squared $G^{-1}$ norm at most $J/N^2$ by Cauchy–Schwarz. Also the centered covariance has
$$
 \mathbb E\|G^{-1/2}(\widehat\Sigma-\Sigma)\|_{\rm F}^2\le J/m
$$
by the same independent averaging and $\|\phi\|\le1$. In particular
$$
 \mathbb E\|\widehat y-y\|_{G^{-1}}^2
 \le 3\big((D+1)R^2+1\big)J/m .
$$

Set $v=\widehat\theta_m-\theta_*$. The two variational inequalities for the same constraint ball give
$$
 v^\top\Sigma v
 \le v^\top\big[(\widehat y-y)-(\widehat\Sigma-\Sigma)\widehat\theta_m\big].
$$
For example, $v^\top(\widehat\Sigma\widehat\theta_m-\widehat y)\le0$ by testing the empirical minimum at $\theta_*$, while $v^\top(\Sigma\theta_*-y)\ge0$. It follows that
$$
 \|v\|_G^2\le
 \|v\|_G\big(\|\widehat y-y\|_{G^{-1}}+
       W\|G^{-1/2}(\widehat\Sigma-\Sigma)\|_{\rm F}\big)+4W^2/N .
$$
The elementary implication $u^2\le au+b^2\Rightarrow u\le a+b$ for nonnegative arguments, followed by squaring and taking expectations, proves the first inequality of (25) with (18). The second follows from (24) and Cauchy–Schwarz. This calculation works for a constrained population solution on the boundary, a singular covariance or correlated empirical Bellman labels.

### 7.2. Randomized levels

One large batch per update would be too costly. We apply the randomized telescoping idea for stochastic optima of [Asi, Carmon, Jambulapati, Jin and Sidford, §2](https://arxiv.org/pdf/2106.09481#page=6) to **predictions** at the different cover widths.

Draw one base fit $p_1$. Independently choose an integer $j\in\{1,\ldots,l\}$ with probability $\alpha_j=2^{-j}/(1-1/N)$. Draw two fresh fits at $m=2^j$ and $m/2$. Use the same level, fits and base across every state-action pair in this update. Set
$$
 Z(x)=p_1(x)+\frac{p_m(x)-p_{m/2}(x)}{\alpha_j},
 \qquad Z_c(x)=\operatorname{clip}_{[-QNs(x),QNs(x)]} Z(x) .
$$
The fits on the right are independent even if an index coincides with the base size. The expected number of root trajectories is at most $1+3l$ because $1/(1-1/N)\le2$. Telescoping and (25) yield, at each feature $x$,
$$
 \mathbb E Z=\mathbb E p_N,\qquad
 |\mathbb E Z-p_*|\le B s,\qquad
 \mathbb E Z^2\le 2W^2+12lB^2 Ns^2\le Q^2 Ns^2.
$$
For the second moment, $\mathbb E(p_m-p_{m/2})^2\le6B^2 Ns^2/m$ and $m\alpha_j\ge1$. The width floor gives $Ns^2\ge1$. Clipping changes the expectation by at most $\mathbb E Z^2/(QNs)\le Qs$. In particular
$$
 |\mathbb E Z_c-p_*|\le2Qs,\qquad \mathbb E Z_c^2\le Q^2 Ns^2 .
 \tag{26}
$$
All expectations are conditional on the current policy and history. No union over the number of states has been taken.

## 8. Paying for the critic's variance

At a known state write $s_a=s(\phi(u,a))$ for brevity. In an attempt initialize cumulative scores to zero and use the following regularizer on the probability simplex:
$$
 q_0=\frac{1}{A\sqrt N},\qquad
 \eta_a=\frac{1}{4QN s_a},\qquad
 F(p)=\sum_a\frac{p_a\log(p_a/q_0)-p_a+q_0}{\eta_a}.
 \tag{27}
$$
Use the continuous convention at zero. The reference vector has total mass $1/\sqrt N$. This choice prevents the cost of starting with uncertain actions from being charged to a comparator that never uses them. Each summand is nonnegative. The score in update $t$ is
$$
    g_t(a)= Z_{c,t}(\phi(u,a)) + b(u,a)/2.
$$
The actor $\pi_t$ at that state maximizes $\langle p,\sum_{i<t}g_i\rangle-F(p)$ over the simplex. Unknown states always use the forced policy in §6. Once the actor is chosen, fit the critic of §7 with this very $\pi_t$. This specifies a Markov policy at every step. It can be evaluated at a new state using its features and saved scores as functions of the features. The optimization uses the same reward observations that define the empirical Bellman backups. No enumeration of unvisited states is needed.

### 8.1. A pathwise bound

For every action $|\eta_a g_t(a)|\le1$ by clipping and $b\le H\le Q\le QN s_a$. Also
$$
 \mathbb E_{t-1}[\eta_a g_t(a)^2]\le Qs_a
 \tag{28}
$$
by (26), since $\mathbb E_{t-1} g_t(a)^2\le2Q^2 N s_a^2+H^2/2$. Let $p^*$ be any action distribution. For every prefix of length $k$,
$$
 \sum_{t\le k}\langle p^*-\pi_t,g_t\rangle
 \le 4QN L\langle p^*,s\rangle+
       \sum_{t\le k}\sum_a \pi_t(a)\eta_a g_t(a)^2 .
 \tag{29}
$$
Here and below $s$ in an inner product is the vector of widths. Indeed $F(p^*)\le4QN L\langle p^*,s\rangle$ because $s_a\le1$, $s_a\ge1/\sqrt N$ and $\sum_a q_0 s_a\le1/\sqrt N$.

For completeness let $\Psi(y)=\sup_p\{\langle p,y\rangle-F(p)\}$ on the simplex. For current scores $y$ the maximizer $p$ is positive since every derivative at zero from the interior tends to $-\infty$ for $F$. Its first-order equations make $y-\nabla F(p)$ constant across actions. For a score increment $g$, subtracting the linearization gives
$$
 \Psi(y+g)-\Psi(y)-\langle p,g\rangle
 \le \sum_a\frac{p_a}{\eta_a}
     \big(\exp(\eta_a g_a)-1-\eta_a g_a\big).
$$
For each coordinate the supremum after relaxing the simplex to the nonnegative orthant is attained at $p_a\exp(\eta_a g_a)$. The inequality $\exp(z)-1-z\le z^2$ for $|z|\le1$ follows from the power series. Sum and use $\Psi(0)\le0$ and the comparator lower bound on $\Psi$ to obtain (29). Charging the learner's second moments with separate rates in (29) is important. A uniform rate chosen for the largest width need not be accurate enough on the comparator's actions.

### 8.2. A stopped comparison to the comparator

Let $d^0$ be the normalized discounted **state** occupancy of the comparator, counting only times strictly before its first visit to an unknown state. This is a subprobability measure dominated by $d^{\pi^*}$. It and
$$
              M=\sum_u d^0(u)\langle\pi^*(u),s(u)\rangle
$$
are fixed at the start of the epoch, regardless of the training outcomes. All solver attempts at that epoch use the same frozen cover. Put $B_0=\sqrt{2A\epsilon_{\rm bias}}$. For the policy in update $t$, let
$$
        w_t=V_{r+b}^{\pi_t}/H,\qquad v_*=V_r^{\pi^*}/H .
$$
We have $0\le w_t\le H+1$. Before drawing the update's critic data, its policy is known. With $p_{*,t}$ denoting a population fit as in (4), the performance difference satisfies
$$
 v_*-w_t-B_0
 \le \sum_u d^0(u)
  \left[\langle\pi^*(u)-\pi_t(u),p_{*,t}(u)\rangle
              -\langle\pi_t(u),b(u)\rangle\right].
 \tag{30}
$$
To prove this, telescope the comparator rewards against the shaped value of $\pi_t$. At first hitting an unknown state the latter value is at least $H$ by the forced action, which dominates all possible future original rewards in expectation. The leftover term is nonpositive. On the known states the expression before fitting is
$$
 \langle\pi^*-\pi_t,Q^{\pi_t}_{r+b}\rangle-\langle\pi^*,b\rangle
 =\langle\pi^*-\pi_t,Q^{\pi_t}_{r+b}-b\rangle-\langle\pi_t,b\rangle .
$$
The contribution of replacing the target by $p_{*,t}$ is at most $B_0$. This follows by Cauchy–Schwarz, $d^0\le d^{\pi^*}$ and $\|\pi^*(u)-\pi_t(u)\|_2\le\sqrt2$. This gives the indicated constant for the squared error definition in (4).

For every bounded stopping time $\sigma\le N$ with the decision to include round $t$ made before that round's critic draw,
$$
 \mathbb E\sum_{t=1}^{\sigma}
       \big[v_*-w_t-B_0+(C/4)M\big]\ \le\ 4QN L M .
 \tag{31}
$$
Indeed, replace $p_{*,t}$ in (30) by $\mathbb E_{t-1} g_t-b/2$ and use (26). At each known state the upper bound is the expected regret increment of (29) minus at least
$$
     (C/2-2Q)\langle\pi^*+\pi_t,s\rangle .
$$
This uses $b=Cs$ there. Because the inclusion indicator is predictable, the expected sum of the score increments is unchanged if the realized scores are used. Apply (29) at the stopped prefix and (28) on each included round. The resulting charge $Q\langle\pi_t,s\rangle$ is covered by the negative learner term. The comparator retains a credit of at least $(C/4)\langle\pi^*,s\rangle$. Summing over $d^0$ proves (31). The argument conditions only on the good past at the start of this solver. In particular it does not condition the noisy updates on successful future selection.

## 9. Converting stopped performance to a single policy

A bound against an arbitrary comparator is a bound on a signed gap. Markov's inequality applied directly to that gap would be invalid. The next construction avoids paying a further inverse power of the accuracy for selecting a policy.

Set
$$
        e=\frac{16(H+3)}{\sqrt N},\qquad v=v_*-B_0-e .
$$
The solver need not know $v$, $M$ or the transfer error. Its target is a shaped normalized value at least $v$. For the analysis suppose $v>0$. One training attempt has a cap of $\lceil32N(1+3l)\rceil$ root trajectories. Draw the level for the next update before collecting its data. If this draw would put the attempt over budget, abandon the attempt. Include the current policy and its full virtual draw in the analysis of that last step, although the draw does not have to be executed. The expected cost of $N$ levels would be at most $N(1+3l)$, so the probability of a cap failure is at most $1/32$. The next policy is chosen before the level. The virtual step uses only the transfer test for this already chosen policy.

Consider the first time the sum of $(w_t-v)_+$ reaches $\sqrt N$. Stop for analysis at that time, the first cap failure step, or $N$, whichever is first. This is a stopping time of the required kind, even though the true shaped values are unknown to the algorithm. The total of the positive parts so far is at most $\sqrt N+H+1$. It follows from (31) that
$$
 (e+CM/4)\mathbb E\sigma
      \le \sqrt N+H+1+4QN L M
      \le \tfrac18(e+CM/4)N .
$$
Thus with probability at least $1-1/8-1/32$ the full attempt finishes and
$$
                  \sum_{t=1}^N(w_t-v)_+\ge\sqrt N .
                  \tag{32}
$$
We used the cap bound for the *entire* attempt, including steps beyond the analytical stopping point. Only the analysis stops on a crossing.

**Validation.** For every completed attempt take dyadic scales $a_j=2^j/(2\sqrt N)$, starting at $j=0$ and including the first scale at least $H+1$. Let $L_v$ be their number. Under (32), the terms below the smallest scale sum to at most $\sqrt N/2$. Thus one interval $[a_j,2a_j)$ contains a fraction at least $1/(4L_v a_j\sqrt N)$ of the $N$ policies' positive excesses. Sample
$$
          \lceil4L_v a_j\sqrt N\log 16\rceil
$$
indices uniformly with replacement at *each* scale. With conditional probability at least $15/16$ some selected policy has excess at least its scale. Evaluate each selected shaped normalized value within $a_j/8$ and subtract $a_j/8$ to form a lower confidence bound. Choosing the greatest of these lower bounds gives true value at least $v$ on the stated events. If $v\le0$ any completed attempt can supply a suitable policy.

For example use independent geometric endpoint samples of $r+b$ from the initial state under the selected policy. Their mean is exactly the normalized discounted value. Each is in $[0,1+H]$. For $D_v$ selected indices in an attempt, $\lceil32(1+H)^2 a_j^{-2}\log(32D_v)\rceil$ samples per estimate suffice for a total failure probability at most $1/16$, by Hoeffding. Use the deterministic sum of the indicated index counts for $D_v$. In particular the cost over all scales is polynomial in $H,\log N$ times $N$. Indeed the terms with a factor $\sqrt N a_j$ are multiplied by $a_j^{-2}$ and $\sum a_j^{-1}<4\sqrt N$. The terms from rounding involve $\sum a_j^{-2}=O(N)$ and $D_v=O(L_v(H+1)\sqrt N+L_v)$. This selection works both when a single scale accounts for many accurate policies and when a small number of policies greatly outperform the comparator.

**Repetition.** With the frozen cover, one attempt supplies a policy satisfying the target with conditional probability at least $1/2$, including validation and any cap failure. Make $\lceil\log_2(64 E_0)\rceil$ such attempts with fresh randomness. Keep a candidate from each successful completion of the algorithm, which means each attempt not abandoned for size. There is no test of whether its value actually reaches $v$. If none completes declare failure. By conditioning successively the probability of no good candidate at a good epoch start is at most $1/(64 E_0)$. Re-evaluate the candidates with fresh geometric endpoint samples to accuracy $1/(2\sqrt N)$ and simultaneous failure probability $1/(64E_0)$. Return a policy maximizing these estimates. Its shaped normalized value is at least $v-1/\sqrt N$ except on the combined failure event. This rule chooses one stationary policy for the next additions, so subsequent occupancy samples have exactly the stipulated law.

## 10. Sample cost and sharpness

### 10.1. Completing the guarantee

With probability at least $1-1/32-1/32-1/32$, the two bounds following (21)–(22) hold and all epoch solvers at good starts meet their targets. The union bound on the solvers is over predictable starts, with at most $E_0$ such calls. There is no abort for excessive epoch count on this event. For each of the $N$ new policy additions,
$$
 v_*-\frac{V_r^{\pi_i}}H
 \le B_0+e+N^{-1/2}+\mathbb E_{d^{\pi_i}} b_i .
$$
This uses the same policy for the shaped and unshaped values. By (23) there is a saved policy whose final term is at most $C\sqrt{(1+256J)/N}$. Compare the at most $E_0$ saved policies by independent original-reward geometric endpoint samples within $1/(2\sqrt N)$ each, with total error probability $1/32$. Return the policy with greatest estimate. Failed runs may return any fallback. This gives a constant-success run with normalized gap at most
$$
 B_0+\frac{16(H+3)+2+C\sqrt{1+256J}}{\sqrt N}.
$$

To bound actual interactions rather than only calls to samplers, observe first that the number of geometric roll-ins, including endpoint samples, has a deterministic polynomial budget. Each epoch costs at most the indicated $O(\log(2E_0))$ attempts with their caps and multiscale comparisons, plus $O(N(H+1)^2\log(2E_0)\log(2E_0\log(2E_0)))$ endpoint samples for comparing the attempt winners. Indeed, for $m$ completed attempts this comparison uses $\lceil2N(H+1)^2\log(128mE_0)\rceil$ samples per winner when $m\ge1$. Each critic rollout after a sampled root costs $D$ steps. The cover itself takes $N+1$ geometric draws. There are at most $E_0$ epochs. For a comparison of $m$ policies to accuracy $b'$ for normalized values in $[0,U]$ with error budget $\xi$, use
$$
 \left\lceil \frac{U^2}{2(b')^2}\log(2m/\xi)\right\rceil
$$
endpoint samples per policy. These formulas provide an integer bound $F_0$ on all geometric calls in a run, using $U=H+1$ for shaped comparisons and $U=1$ for original rewards. Abort a run if a geometric call exceeds $1+\lceil H\log(32F_0)\rceil$ steps. Coupling to the uncapped experiment and summing the tails adds at most $1/32$ to failure probability. This step does not change any fitted target by conditioning on a short trajectory.

Use $\lceil\log_2(4/\delta)\rceil$ fresh runs and compare their outputs to normalized accuracy $1/(2\sqrt N)$ with failure probability $\delta/4$. Cap these final geometric lengths with total error probability $\delta/4$ by the same calculation. The combined probability of failure is at most $\delta$. We obtain the explicit version of (2),
$$
 V^{\pi^*}-V^{\widehat\pi}\le
 H\sqrt{2A\epsilon_{\rm bias}}+
 \frac{H}{\sqrt N}\big(16(H+3)+3+C\sqrt{1+256J}\big).
 \tag{33}
$$
The trivial upper bound $H$ also holds. The resulting number of steps satisfies (3). For fixed finite dimension the second term has only powers of logarithms in $N$ multiplying $N^{-1/2}$. Choosing a sufficiently large power of two for $N$ gives $\widetilde O(\varepsilon^{-2})$ dependence on additive accuracy. There is no assumption on the condition number of a behavior distribution. These are sample bounds, not bounds on the complexity of solving arbitrary numerical optimization problems. The empirical critic is a finite constrained least-squares problem. The entropy update can be implemented with a scalar multiplier enforcing total probability one.

The proof permits a useful event formulation. For a fixed comparator and deterministic bound on its transfer errors, the probability that **every executed transfer test holds but (33) fails** is at most $\delta$. To see this in (31), stop *before* the first would-be update whose population test fails. This is predictable since the policy is chosen before the level. The previous inequalities bound the event of an unsuccessful attempt with no failed test. A cap abort can always be charged to its own probability regardless of the unobserved update. At a good epoch start, the event that all attempts fail and all tests hold has probability at most the product of the conditional bounds, by induction. The same argument works for the independent full runs. Thus a separate high-probability verification of (4) can be combined by a union bound. This formulation does not involve conditioning on the transfer event. If the premise is enforced deterministically on the run as in §1.1, (33) holds with the stated probability.

### 10.2. The accuracy exponent

A two-action problem with deterministic state rewards gives a lower bound. At the root the first action reaches a rewarding absorbing state with probability $1/2$. The second does so with probability $1/2\pm a$ in the two instances. The alternative destination is a zero-reward absorbing state. The root rewards are zero. Take discount $1/2$, giving effective horizon two and expected return equal to the probability of the rewarding destination. With tabular features and a fixed sufficiently large radius, the transfer test holds with zero error for any policy, cover and bounded bonus used here.

Set $a=4\varepsilon$ for $0<\varepsilon\le1/16$. A recommendation within $\varepsilon$ must put at most $1/4$ on the second action in one instance and at least $3/4$ in the other. All data distinguishing the models come from second-action transitions at the root. Their binary relative entropy per sample is at most $32a^2$, by bounding it by the chi-squared divergence. The chain rule for a randomized adaptive learner with at most $T$ transitions bounds its full relative entropy by $32Ta^2$. If it succeeds with probability at least $3/4$ in each instance, the recommendation event has probability difference at least $1/2$. Pinsker's inequality gives $T\ge1/(64a^2)$. Thus even with full representation the accuracy exponent in (3) cannot be improved below two up to logarithms.

### 10.3. Why an action factor occurs in the transfer term

Here is an additional lower bound illustrating the difference between a test along a run and one for all conceivable cover laws. There is one initial state, with zero reward and uniform transition to a set of $m$ contexts. Thereafter contexts are fresh independent uniform draws. All actions share a feature at a context, **the same unit vector across contexts**. Use a separate unit feature at the root. There are $A\ge2$ actions and an unknown label $j(u)$ per context. The reward is $a\in(0,1]$ for matching it and zero otherwise. The comparator always matches. Take $\gamma\ge1/2$.

For any fixed policy and bonus the target after removing the immediate bonus is the reward plus a common continuation constant everywhere, including the root. For a cover consisting of a mixture of policy occupancies write $q$ for its probability of matching conditional on being in a context. A sufficiently large ball allows both coordinates to fit their means. The transfer error is exactly
$$
     \gamma a^2\left[\frac{A-1}{A^2}+(q-1/A)^2\right].
     \tag{34}
$$
The comparator visits the same context distribution as everyone else. In particular if the labels are exactly balanced and every policy depends on the common feature alone in the contexts, then $q=1/A$ for every cover they can generate. Every such policy has gap $\gamma H a(1-1/A)$. This gives order $H\sqrt{A\epsilon_{\rm bias}}$ for that policy class, with a deterministic transfer bound.

There is also a finite-sample statement allowing arbitrary use of the state identities. Fix a step budget $T$ and a bound $L'$ on the number of coverage policies, counting also any output policy being tested. Take independent uniform labels. Even if each visited context reveals its correct label, at most $T+1$ labels can have been seen. Given each adaptive policy when it is produced, conditional on the history and its own random seed, labels on unseen contexts remain independent uniform. Each such context contributes an independent $[0,1]$ number to the sum of the probabilities of correct decisions, of mean $1/A$. Choose $m$ such that $(T+1)/m\le1/(8A)$ and $2L'\exp(-2m/(64A^2))\le1/8$. By Hoeffding on the unseen sum and a union bound, with probability at least $7/8$ every such policy has match rate within $1/(4A)$ of $1/A$. Earlier policies need not be chosen independently of earlier labels. Each is tested at the history when its mapping is fixed. This argument is for Markov policies committed before their evaluation, the convention used in the transfer test.

On that event every cover made from these policies satisfies (34) with error at most $2a^2/A$, yet the recommended policy loses at least $3\gamma H a/8$. Averaging over assignments gives a fixed assignment with at least that probability of joint occurrence. This proves the necessity of the action dependence up to constants for bounds in the event formulation, uniformly in state count. It would not justify a lower bound with a promise that (34) is small for **every** cover generated by an omniscient policy. The distinction is visible by setting $q=1$ in (34).

## 11. Relation to earlier guarantees and limitations

The motivating observation in [§4.4 of the PC-PG preprint](https://arxiv.org/pdf/2007.08459v2#page=19) is that an error in a subtree can be propagated perfectly at a representable decision. That discussion leaves the algorithm-dependent lower bound unspecified. The examples in §2 quantify it for particular backup and recommendation rules. The error in §2.1 does not even require a conflict between maximizing actions in successive layers, a different phenomenon from policy-class consistency as considered in [non-delusional Q-learning](https://papers.neurips.cc/paper_files/paper/2018/file/5fd0245f6c9ddbdf3eff0f505975b6a7-Paper.pdf#page=1).

There are positive results for value and model methods with local approximation assumptions. In [Li and Yang, Assumption 2](https://proceedings.mlr.press/v238/li24m/li24m.pdf#page=7), for each bounded next value the approximation test controls errors under every policy occupancy. In §2.1 even the zero-next-value reward fit has a positive error on the right under a policy entering it. The transfer test instead evaluates the fitted **policy** target under the comparator's state law. Other policy-cover approaches include [ENIAC](https://proceedings.mlr.press/v139/feng21e/feng21e.pdf#page=7) and [COPOE](https://proceedings.mlr.press/v134/zanette21a/zanette21a.pdf#page=8). The latter explicitly averages root mean squared errors over optimization steps and uses importance sampling between nearby policies. Our stopped-prefix guarantee uses a bound at the included steps. An average over an unobserved extension of a stopped run may not suffice.

Bounds with inverse-square accuracy dependence exist under other hypotheses, for instance [Mondal and Aggarwal](https://proceedings.mlr.press/v238/u-mondal24a/u-mondal24a.pdf#page=6) for natural policy gradient with a Fisher assumption. Multilevel estimation has also been applied in reinforcement learning, for example to a scalarization gradient by [Ganesh and Aggarwal](https://arxiv.org/pdf/2603.08518#page=7). Our use of random levels is for the constrained cover **regression**, followed by a state-action dependent variance charge, a stopped comparison and validation at multiple accuracies. We have not assumed a lower bound on either a Fisher matrix or a nonzero eigenvalue of the cover covariance.

The positive sample result is a hybrid. It uses incremental exploration, genuine empirical Bellman evaluation, and an actor. It does not give an inverse-square guarantee to unmodified greedy least-squares value iteration. The population classification is for a fixed projected max recursion. It does not assert necessity of (1) for a learner that changes the projection, validates a different readout, or evaluates policies before optimizing them. In that sense the algorithmic distinction is real but depends on a precise operational requirement.

The proofs distinguish exact identities and inequalities from probabilistic arguments about the full learning procedure. The finite checks accompanying the analysis are diagnostics. In particular an observed error rate on a finite tree cannot establish an asymptotic sample bound.
