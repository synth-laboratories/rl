# An exploration threshold for QV-learning

**No.** Greedy-in-the-limit exploration and the usual two step-size sums at each updated entry are insufficient for optimal QV control. We give a counterexample with six state-action pairs, one continuing trajectory and deterministic rewards. A power in the exploration schedule decides which branch becomes greedy. The result addresses the [control question of Daley, Nagarajan, White and Machado](https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_309.pdf#page=7) under the timing specified below.

## 1. Model and result

Initialize both tables at zero. At time $t$ choose $A_t$ in the current state $S_t$. If this is the $k$th selection of that pair, including this one, set $\alpha_t=1/k$. The rate can depend on the chosen action and is fixed before the outcome. For the observed reward and next state, compute

$$
Y_t=R_{t+1}+\gamma V_t(S_{t+1}).
$$

Update the visited entries by

$$
Q_{t+1}(S_t,A_t)=(1-\alpha_t)Q_t(S_t,A_t)+\alpha_t Y_t,
$$

$$
V_{t+1}(S_t)=(1-\alpha_t)V_t(S_t)+\alpha_t Y_t .
$$

All other entries stay fixed. This is the common-target update in [equations (5) and (6)](https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_309.pdf#page=5). At the $n$th visit to a state, draw a uniform action with probability $n^{-p}$, otherwise maximize the current Q with ties going to the first action. Each visit uses fresh randomness.

Fix $0<\gamma<1/2$, $1/2<r<1$ and $0<p\le1$. The initial state is $s$.

| State | First action | Second action |
|---|---|---|
| Root $s$ | Move to $x$, earn 0 | Move to $y$, earn 0 |
| Left $x$ | Return to $s$, earn 1 | Return to $s$, earn 0 |
| Right $y$ | Return to $s$, earn $r$ | Return to $s$, earn $r$ |

Define

$$
a=\frac{1}{2-p},\qquad p_\star=2-\frac1r,\qquad
c=a\max(a,r)+(1-a)\min(a,r),\qquad h=\frac{\gamma c}{1-\gamma^2}.
$$

**Theorem.** For each fixed choice of the parameters, almost surely every pair is visited infinitely often, the conditional probability of a nongreedy action tends to zero, and the steps on each updated coordinate have divergent sum and summable squares. Both tables converge. The limiting V entries at $s,x,y$ are respectively

$$
h,\qquad a+\gamma h,\qquad r+\gamma h .
$$

Each limiting Q entry equals its reward plus the discount times the limiting V at its successor. Thus the limiting root Q difference, left minus right, is $\gamma(a-r)$. For $p<p_\star$ the unique greedy root choice is eventually right. For $p>p_\star$ it is eventually left. At equality the limiting Q entries tie. We make no claim about eventual ordering there.

In the actual game one can earn one every other step by always going left and taking the first action. No policy can do better. The optimal root value is $\gamma/(1-\gamma^2)$ and the true difference in first-action returns is $\gamma(1-r)>0$, since either branch returns to the same root after two steps. For every $p<1$, $c<1$ and the limiting root V is too small. At $p=1$ both tables are optimal in the limit. The tables therefore settle for every allowed exponent. For $p_\star<p<1$ they settle on incorrect values while still giving the optimal greedy decision. At $p=p_\star$ only the limiting tie is established.

## 2. Exploration on three local clocks

Index each state's visits from one. Presample one sequence of symbols for each state. At visit $n$ the first and second actions each have forced probability $n^{-p}/2$. The remaining symbol means to use the greedy rule. All symbols at distinct addresses are independent.

Here is the connection to the [formal construction](lean/Solution.lean#L2442-L2751). Start from a uniform real on $[0,1)$. Cut the interval into three pieces of the required lengths. Read the symbol of the piece containing the real and rescale that piece onto $[0,1)$ for the next draw. An empty piece is never selected. The digits with addresses $3j,3j+1,3j+2$ serve the three states at local visit $j+1$. The finite product formula for these digits holds for **any** finite set of addresses. It therefore permits revealing them in the order chosen by play.

Specifically, record all previously queried digits, including whether the symbol forced a particular action or called for a greedy choice. The history does not reveal the rest of the seed. By induction the next address is fixed on each possible record. Replaying its specified digits gives exactly that history, regardless of the unqueried digits, so the event of the record is the finite cylinder specifying those digits. The address is unused because each local counter advances after a visit. The [freshness identity](lean/Solution.lean#L2765-L2795) gives the correct next probabilities on every record of positive probability. Taking a union over records gives the same rule conditional on the observable history. Consequently the conditional probability of a nongreedy action is at most $n^{-p}$ on that visit.

Write $f(n)=\sum_{j=1}^n j^{-p}/2$. For either forced action, the count through $n$ divided by $f(n)$ tends almost surely to one. At the first deterministic index with $f(n)\ge j^2$ the overshoot is at most one. The variance of the count is at most its mean. Chebyshev's inequality gives summable probabilities of a relative deviation exceeding any fixed positive tolerance along this subsequence. Intersect over a sequence of tolerances tending to zero and use monotonicity between the indices, whose expected counts have successive ratio tending to one. This proves the limit. Intersect over all six counts before considering which clocks play advances.

The root recurs every other step. Its forced counts diverge, so both branches recur infinitely often. Each branch's forced counts then diverge too. Thus the local estimates repeat on the global clock with their indices tending to infinity. The bound on nongreedy probability tends to zero along that clock because there are only three states. On each Q coordinate the steps are the positive harmonic sequence in order, interspersed with zeros. At V the two pair sequences interleave, proving both sum conditions.

## 3. What the shared step averages

Label the actions at a state G and B. Suppose that eventually B is selected exactly on draws that force it. This premise will be proved where needed. Write $G_n,B_n$ for their counts and let $W_n$ average the indicator of choosing G, starting at zero and using exactly the V steps. Set $P_n=G_nB_n$. Then

$$
P_nW_n=P_{n-1}W_{n-1}+\mathbf 1_{\{A_n=G\}}B_n .
$$

On a G visit, multiplying the retention factor $1-1/G_n$ by the new product recovers the old product. On a B visit the same holds with $B_n$, and the new indicator is zero. The identity also holds while some count is zero.

By §2, $B_n\sim f(n)$ despite a possibly random finite prefix. Integral comparison gives $f(n)\sim n^{1-p}/(2(1-p))$ for $p<1$ and $f(n)\sim(\log n)/2$ for $p=1$. In particular, $G_n\sim n$. The sum of $B_j$ over the visits omitted by the indicator is at most $B_n^2=o(nB_n)$. For each $0<t\le1$,

$$
B_{\lfloor tn\rfloor}/B_n\longrightarrow t^{1-p}.
$$

Bounding the normalized sum above and below on a fixed partition and refining gives

$$
W_n\longrightarrow\int_0^1 t^{1-p}\,dt=\frac1{2-p}.
$$

A short initial interval contributes at most its length in the limit. This also covers $p=1$. The effective share of G can thus stay below one even though its empirical frequency tends to one.

## 4. Deriving the root's preference

All entries stay in $[0,1/(1-\gamma)]$ by induction. At $x$ the first action's target is at least one. The second action's target is at most $\gamma/(1-\gamma)<1$. The first update of the first action uses step one. From then on it is strictly greedy. By §3 the component of $V(x)$ averaging immediate rewards tends to $a$. At $y$ both rewards equal $r$, so this component is exactly $r$ after one visit.

An average with steps in $[0,1]$ of divergent sum forgets every fixed prefix. The remaining prefix coefficient is bounded by the exponential of minus the subsequent step sum. Therefore eventual target bounds, up to arbitrarily small slack, are also limiting bounds for the average. For a Q entry only times with a positive step matter.

Let $l,u$ be the lower and upper limits of the root V sequence. Write $c_x=a,c_y=r$. By linearity subtract each branch's immediate reward average from its V sequence. The remaining component averages $\gamma$ times the root value at the return transition. This is the root value **after** the preceding door update and **before** the button update. Its limiting bounds after discounting are $\gamma l$ and $\gamma u$. Thus the limiting bounds at branch $i$ are

$$
[c_i+\gamma l,\ c_i+\gamma u].
$$

Both visit indices tend to infinity. A late root decision therefore sees both branches inside their respective bounds, up to vanishing slack. This holds even if the choice depends on their current estimates. The limiting bounds for $Q(s,i)$ are the same interval multiplied by $\gamma$. The root V sequence lies asymptotically within their convex hull. Hence

$$
u-l\le\gamma |a-r|+\gamma^2(u-l).
$$

If $a\ne r$, the lower edge of the better-scoring action's interval exceeds the upper edge of the other by at least

$$
\gamma|a-r|\frac{1-2\gamma^2}{1-\gamma^2}>0.
$$

The greedy preference therefore settles in the order of $a$ and $r$. Since $a<r$ exactly when $p<p_\star$, this proves both strict orderings. Nothing here assumed convergence of the policy.

## 5. Taking the limits

At a visit to the root selecting branch $i$, decompose the target into $\gamma c_i$ and $\gamma(V(i)-c_i)$. When $a\ne r$, the first component averages to $\gamma c$ by §3 applied to the now established greedy choice. Explicitly, its average is the smaller amount times the averaged constant one, plus the difference times the weight on the more frequent action. If $a=r$ this component is constant $\gamma a$ and the same formula holds. The second component has limiting bounds $\gamma^2 l$ and $\gamma^2 u$. Thus

$$
l\ge\gamma c+\gamma^2l,\qquad
u\le\gamma c+\gamma^2u.
$$

These imply $l=u=h$. In the tied case $h=\gamma r/(1-\gamma^2)$. Substitution in §4 gives both branch values, and averaging the now convergent targets gives every Q limit.

For $\gamma=1/10$ and $r=3/4$ the critical exponent is $2/3$. The exponents $1/2$ and $4/5$ give $a=2/3$ and $5/6$ respectively. Their limiting Q differences are $-1/120$ and $+1/120$. The predictions hold simultaneously almost surely for this pair of schedules, even if the two experiments use the same uniform seed. They do not imply a finite time by which the preference will have settled.

## 6. A criterion for finite MDPs

The rest of this paper is a written extension. The Lean development covers the three-state result.

Consider any finite discounted MDP with bounded rewards, fixed finite initial tables and $0<\gamma<1$. Actions and exploration rules may depend on the past. Use a common step in $[0,1]$ for the selected Q and V updates, chosen by the time the action has been selected and before the transition and reward. Conditional on this information, assume the prescribed Markov law for the outcome. On each pair assume the steps have infinite sum and finite sum of squares almost surely. This implies the two conditions for each state too.

Let $T_a v(s)$ be the conditional mean of the one-step target computed with $v$. Put $q^*(s,a)=T_a v^*(s)$, with $v^*(s)=\max_a q^*(s,a)$. At state $s$ keep a vector $w$ of action weights starting at zero. On each visit update it using the same step as V,

$$
w_n=(1-\alpha_n)w_{n-1}+\alpha_n e_{A_n}.
$$

Here $n$ counts visits to $s$, $e_a$ puts a unit mass on $a$, and the subscript $s$ is suppressed. The total mass tends to one since the remaining initial weight is the product of $1-\alpha_n$. Define the local average loss in true action value by

$$
d_n(s)=\sum_a w_n(a)\bigl(v^*(s)-q^*(s,a)\bigr).
$$

**Criterion.** Almost surely both tables tend to their optimal values if and only if $d_n(s)\to0$ at every state, as an equivalence of events up to null sets. Equivalently, the total weight assigned to strictly suboptimal actions must vanish at each state. With $D=\max_s\limsup_n d_n(s)$ and $L=\limsup_t\|V_t-v^*\|_\infty$ on the global clock, we have

$$
D\le L\le D/(1-\gamma),\qquad
\limsup_t\|Q_t-q^*\|_\infty\le\gamma L.
$$

This diagnoses a run given the optimal action sets. It does not, on its own, predict which actions the algorithm will sample. Section 7 gives a condition on the schedule alone, subject to coverage.

**Proof.** All entries stay within a fixed absolute bound, the larger of the initial bound and the reward bound divided by $1-\gamma$. Let the history before the action include all previous outcomes and the current state. Enlarge it by the chosen action, step and any randomness used to choose them, then by the new outcome. The noise in a target is its difference from $T_{A_t} V_t(S_t)$. It is bounded and centered given the history through the current action and step. On each updated coordinate the series of step times noise converges almost surely. For example, write $g_t$ for the gain on the coordinate, zero off its updates. Multiply the term at time $t$ by the indicator of $\sum_{j\le t}g_j^2\le B$ for a fixed positive integer $B$. This indicator is known before the outcome. The stopped martingale has bounded second moment by orthogonality, hence converges almost surely. Intersect these events over integers and the finitely many coordinates. Every path with finite square sums is captured by some $B$.

After averaging by the recursion the noise tends to zero. For a fixed initial segment its remaining multiplier tends to zero. In a late tail, the partial sums of step times noise starting at the tail are uniformly small. Their coefficients in the expansion are the products of subsequent retention factors, increasing from at least zero to one. Summation by parts bounds the tail by twice the largest absolute partial sum. The same expansion shows that any eventual bounds on the conditional targets apply to the iterates up to vanishing errors. Pauses between updates simply repeat entries, with every local clock diverging. Thus each coordinate has the same upper and lower limits on its local and global clocks. For finitely many coordinates the limsup of their maximum is the maximum of their limsups.

Let $U$ be the limsup over global time of the largest positive part of any $V_t(s)-v^*(s)$. Since the conditional V target exceeds $v^*(s)$ by at most $\gamma$ times the current largest positive error, we have $U\le\gamma U$ and $U=0$. At a local update the conditional target minus $v^*(s)$ is

$$
-\bigl(v^*(s)-q^*(s,A_n)\bigr)
+\gamma P_{A_n}(V_t-v^*)(s),
$$

where $P_a$ averages over successor states. In the recursion the first term averages to $-d_n(s)$. All late values of the second term lie between $-\gamma L$ and zero up to arbitrarily small slack. Thus $V(s)-v^*(s)+d_n(s)$ has lower and upper limits bounded by $-\gamma L$ from below and zero from above. This gives $D\le L\le D+\gamma L$. The Q update for a fixed pair has only the continuation error and noise, giving the stated Q bound and also $\limsup_t(Q_t(s,a)-q^*(s,a))\le0$. Finiteness turns vanishing weighted loss into vanishing suboptimal weight. Strictly suboptimal actions then eventually leave the greedy sets whenever the tables converge to optimum.

## 7. Which exponent works across all games?

Suppose every pair receives the common step $1/k$ at its $k$th selection, and at the $n$th visit to each state the learner explores uniformly with probability $n^{-p}$ and otherwise plays a greedy action. Draws are fresh. Include all past exploration symbols in the history, even when the action alone does not reveal the symbol. Ties can be resolved using any rule based on available history. Assume every state is visited infinitely often almost surely. This coverage follows automatically for a finite communicating MDP, where some finite sequence of actions can take any given state to any other with positive probability. Indeed, at a visit to a state with $m$ actions, the conditional probability before acting that a given action is forced is $n^{-p}/m$. The sum of these probabilities, counting zeros elsewhere, is infinite on the event that the state recurs infinitely often. By conditional Borel–Cantelli the action then occurs infinitely often almost surely. Apply the same argument after action selection to the occurrence of any given successor having positive transition probability. Intersect these implications over the finite state and action sets. Some state recurs infinitely often, so reachability propagates this property to all states.

After coverage is established, every local visit time is almost surely a finite stopping time for the pre-action history. Its forced-action probabilities are the prescribed ones by splitting according to the possible visit times. Successive forced indicators for one action on a local clock are independent because these probabilities are deterministic given the local index and earlier indicators are in the history. Thus §2 applies with $m$ replacing two. The smallest state visit count tends to infinity, so the conditional probability of a nongreedy action on the global clock tends to zero.

**Universal boundary.** Fix $0<\gamma<1/2$. Among $0<p\le1$, the only exponent guaranteeing optimal table limits and eventual optimality of every greedy choice for all such MDPs is $p=1$. Exploration still takes place. Eventual optimality concerns the greedy choices, which can differ from the actions used to explore. Smaller exponents may work on particular games.

**Proof.** Both step conditions hold. At a state with $m$ actions, let $N_a(n)$ count uses of action $a$ among the first $n$ visits. For any action that is eventually never greedy and $p=1$ we have almost surely

$$
N_a(n)\sim(\log n)/m.
$$

This follows by the forced-count argument of §2 on simultaneous events, so it applies also to the random set of eventually excluded actions. On a block from $\lfloor tn\rfloor+1$ through $n$, with $0<t<1$ fixed, all the weights left from the prefix are multiplied by

$$
\prod_a \frac{N_a(\lfloor tn\rfloor)}{N_a(n)}\le
\frac{\lfloor tn\rfloor}{n}.
$$

For sufficiently large $n$ all counts in this expression are positive. The identity telescopes the factors $1-1/k$ separately for each action. Each ratio is at most one, so the product is at most their average weighted by $N_a(n)/n$. For an eventually excluded action the new weight is at most the sum of its steps over this block. That sum is at most $\log(N_a(n)/N_a(\lfloor tn\rfloor))$, which tends to zero. Taking $t$ down to zero shows $w_n(a)\to0$ for all such actions.

By §6 every optimal action has estimated value at least $v^*(s)-\gamma L$ up to vanishing slack, and any action with true gap strictly greater than $\gamma L$ is eventually excluded. The remaining actions have gaps at most $\gamma L$. Consequently $D\le\gamma L$, whence $L\le 2\gamma L$. This forces $L=0$. For each $p<1$ the three-state game with $1/(2-p)<r<1$ is communicating and gives a strictly wrong eventual greedy action. This proves the claim. We leave the endpoint $\gamma=1/2$ and larger discounts outside the positive guarantee.

## 8. A limit formula from visit counts

The same computation gives a more detailed prediction when counts are regular. Keep the common pair step $1/k$ and assume infinite visits to every pair. This part permits any nonanticipating behavior under the outcome law of §6 and any $0<\gamma<1$. At each state suppose the counts obey, for $0<t\le1$,

$$
N_a(\lfloor tn\rfloor)/N_a(n)\longrightarrow t^{b_a},
\qquad B=\sum_a b_a>0.
$$

This is regular variation on the local clock. Nondecreasing counts imply $b_a\ge0$. Subpolynomial growth such as logarithmic growth can give $b_a=0$. A limiting ratio of log count to log time alone would not justify this assumption. To specify a measurable event, first require a positive limit $z$ at $t=1/2$ and set $b_a=\log(z)/\log(1/2)$. Use arbitrary defaults off coverage or when an initial ratio is undefined. Test the displayed law at the remaining rational $t$ and require $B>0$. Monotonicity and continuity then give the law for all $t$ in the indicated range.

**Limit formula.** Almost surely on such paths, write $\mu(a\mid s)=b_a/B$ at each state. Then V and Q converge to the ordinary policy evaluation tables $v^\mu,q^\mu$. In particular the rule weights actions according to their count growth exponents. For the schedule of §7 at $p=1$, this yields optimality on the event of coverage and regular variation for any discount in $(0,1)$. The actual greedy action need not be unique at a limit.

**Proof.** For $P(n)=\prod_a N_a(n)$, multiplying the update by the product gives

$$
P(n)w_n(a)=
\sum_{k\le n}\bigl(N_a(k)-N_a(k-1)\bigr)
\prod_{j\ne a}N_j(k).
$$

Empty products are one. While any action remains unseen, both sides are zero. Once all have been sampled, every product in the denominator below is positive. Normalize by $P(n)$. The contribution through $\lfloor \eta n\rfloor$ is bounded by $P(\lfloor\eta n\rfloor)/P(n)$, tending to $\eta^B$. On $[\eta,1]$, partition the interval and bound the factors other than $a$ by their left and right endpoint values on each block. The normalized count increments telescope. Passing to the limit for a fixed partition, then refining and sending $\eta$ down to zero, gives

$$
\lim_n w_n(a)=\int_{0+}^{1} t^{B-b_a}\,d(t^{b_a})=b_a/B .
$$

For $b_a=0$ the integrator is constant away from zero and the small initial contribution vanishes. The argument also works with one action.

Subtract $v^\mu(s)$ in the V recursion. As in §6 the weighted noise disappears. The action-dependent offset now averages to zero since the weights converge and $\sum_a \mu(a\mid s)T_a v^\mu(s)=v^\mu(s)$. The limsup sup-norm error relative to $v^\mu$ is at most $\gamma$ times itself. The Q limits follow. This comparison is pathwise after controlling the original martingale noise. It never conditions a martingale on a future random policy. Under the exploration and greedy choice rule of §7 with $p=1$, any action strictly worse than the best in $q^\mu$ is eventually never greedy, hence has logarithmic count and zero weight. Therefore $\mu$ is greedy for its own value, which gives $v^\mu=v^*$ by Bellman contraction.

These predictions require information about the action counts. In the three-state argument we derived the ordering from the dynamics before using it at the root. The general formula alone would not justify assuming that ordering, especially at a tie.
