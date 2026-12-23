# Sharp upper bounds with a hard limit on delayed bandit observations

Yes. Announcing the current delay allows a single rule to achieve $141\sqrt{K(T+D/C)+D\log K}$ with any positive number of tracking slots. The horizon and total delay are unknown to that rule. Here $D$ is the sum of all delays through $T$, including waits for unrecorded losses and releases after $T$. This is an upper bound for the [archived protocol](../../../questions/FRL-476/v1). It leaves open the full minimax problem.

## First proof with one tracking slot

In the [specified clairvoyant non-preemptive bandit protocol](../../../questions/FRL-476/v1), a learner with one slot and known $T$ has
$$
R_T\le 10\sqrt{(2L+1)K(T+D)\log K},\qquad L=1+\log T.
$$
It does not know $D$. Since $C\le\lfloor\log T\rfloor$ in the question and $K(T+D)\le C(KT+KD/C+D\log K)$, this answers the stated question throughout the small-capacity range. The first proof isolates the selection effect with one tracking slot. The second proof removes the logarithmic losses and handles **every** capacity. Both bandit proofs have direct Lean theorems over their randomized learners. The second also gives a stronger guarantee when a few delays dominate the sum.

## Schedule

Fix an arbitrary oblivious array of delays and losses. Before play at $t$ the learner knows $d_t$. For the proof define
$$
J_t=\{s<t:s+d_s\ge t\},\qquad
q_t=\frac1{2L(d_t+1)},\qquad
r_t=q_t\prod_{s\in J_t}(1-q_s).
$$
After drawing and playing its action it flips a fresh independent Bernoulli coin $B_t$ of mean $q_t$, **even when busy**. Track $t$ exactly when
$$
A_t=\mathbf 1\{B_t=1,\; B_s=0\text{ for every }s\in J_t\}=1 .
$$
The coins are independent of the random numbers used for the actions. A proposed interval blocks later admissions through its release date even if the proposal itself was declined. Only accepted proposals enter the tracking set. For the blocking rule one need remember only the largest release date of earlier positive coins. The propensity can be computed from past revealed delays alone, for instance by rescanning them. This uses no additional unreleased loss or feedback slot.

Every pair of tracked intervals $[t,t+d_t]$ is disjoint, including endpoints, so admission always respects one slot and no removal is needed. The unconditional chance of tracking $t$ is $r_t$. For $s\in J_t$, $d_s+1\ge t-s+1$, whence
$$
\sum_{s\in J_t}q_s\le \frac1{2L}\sum_{j=1}^{t-1}\frac1{j+1}\le\frac12,\qquad
q_t/2\le r_t\le q_t .
$$
Use $1/(j+1)\le\log(j+1)-\log j$ for $j\ge1$. The product lower bound follows by a union bound. The argument works for any $L\ge\max(1,\log T)$. All of this is predictable from the deterministic delays. Conditional on the internal past the probability of tracking a particular round can be zero. The proof will not assert conditional unbiasedness given that past.

## Learner

Put $S_t=\sum_{i\le t}(1+d_i)$. Give the current round the smallest dyadic budget $U\in\{1,2,4,\ldots\}$ with $S_t\le U$. Each occupied budget defines a contiguous epoch. Reset exponential weights to uniform when that budget changes, keeping both the blocking rule and physical tracking unchanged. Use
$$
\eta_U=\sqrt{\frac{\log K}{(2L+1)K U}}.
$$
Play $I_t\sim p_t$, where $p_t$ is proportional to the exponential of $-\eta_U$ times the sum of already released estimates belonging to the current epoch. Upon release of a tracked round use
$$
\widehat\ell_{t,i}=\frac{A_t\,\mathbf1\{I_t=i\}\ell_{t,i}}{r_t p_{t,i}} .
$$
Use zero for untracked rounds. Store the probability of the played action and its deterministic propensity when tracking. If an earlier epoch's observation arrives, let it release normally and ignore it in the new weights. Actions of untracked rounds have no effect on weight updates. These instructions use only information available in the protocol.

In the analysis define the same estimates even for releases beyond $T$. At any accepted round **every earlier accepted estimate has already arrived**. Thus the exponential-weights potential inequality on the subsequence of accepted rounds of an epoch applies exactly. A final update that would arrive after the epoch can be appended for analysis because no later accepted action of that epoch needs it.

For any fixed arm $i$ and epoch $F$ of budget $U$, the deterministic inequality is
$$
\sum_{t\in F}\big(\langle p_t,\widehat\ell_t\rangle-\widehat\ell_{t,i}\big)
\le\frac{\log K}{\eta_U}+
\frac{\eta_U}{2}\sum_{t\in F}\langle p_t,\widehat\ell_t^2\rangle.
$$
Indeed use $e^{-x}\le1-x+x^2/2$ for $x\ge0$ and $\log z\le z-1$ on each ratio of total weights, telescope and bound the last total weight below by arm $i$'s weight. There is no bound on the magnitude of an individual importance weight.

Condition on the full coin schedule. The action still has its stated distribution conditional on past action randomness. Consequently, on averaging over both sources of randomness,
$$
\mathbb E\widehat\ell_{t,i}=\ell_{t,i},\qquad
\mathbb E\langle p_t,\widehat\ell_t^2\rangle
=\frac{\sum_i\ell_{t,i}^2}{r_t}\le4LK(1+d_t),
$$
while
$$
\mathbb E\langle p_t,\widehat\ell_t\rangle
=\mathbb E[\langle p_t,\ell_t\rangle\mid A_t=1].
$$
The last expression is a selected distribution of plays. Replacing it by an unconditional expectation without a correction could invalidate the result.

## Coupling the actual and selected plays

For one fixed $t$, take the actual independent coins and replace all coins in $J_t$ by zero and $B_t$ by one. Keep all other coins and all independent action random numbers the same. The modified law is exactly the law conditional on $A_t=1$. Use primes in that run. The delays, epoch boundaries, learning rates and the numerical denominators $r_i$ are identical.

If no coin in $J_t$ was positive then $p_t=p'_t$. Otherwise let $s$ be the earliest positive coin in $J_t$. Up to the action at $s$ the two processes agree. Every estimate from a round before $s$ that has arrived before $t$ is identical in both processes, even if it arrived after $s$. The actual coin at $s$ blocks all later proposals through $t$, and a possible observation from $s$ itself has not arrived before play at $t$. The modified coin at $s$ is zero. Hence the only extra terms in the modified cumulative loss at play $t$ are its nonnegative estimates from
$$
s<i<t,\quad i+d_i<t,\quad i\text{ in the current epoch}.
$$
This assertion also holds if $s$ precedes the current epoch. Old estimates are then ignored in both runs.

### Charging the extra updates

Condition on all proposal coins, and integrate out arms. For any ordered set $S$ of completed updates in the epoch, let $V(S)$ be the mean loss against the fixed test vector $\ell_t$ after feeding just that sequence into the exponential update. The preceding comparison says that the actual completed set is a prefix of the modified one. At an accepted update, all earlier accepted feedback in the epoch is present. Thus this sequential description gives exactly the distribution of the weights in use at play $t$.

Suppose an extra update $i$ is appended to an ordered prefix, with probability vector $p$ just before it. If arm $j$ is drawn, multiply its weight by $e^{-v_j}$ for $v_j=\eta_U\ell_{i,j}/(r_i p_j)$. Its new probability is at least $p_j e^{-v_j}$ and the other probabilities only increase. The fall in loss against the fixed test vector is at most
$$
p_j(1-e^{-v_j})\le p_j v_j\le \eta_U/r_i .
$$
The same bound holds after averaging the draws. Telescope over the appended updates. Each extra $i$ has $B_i=1$ in the actual coins since $i+d_i<t$ and hence its coin was unchanged. At least one pending positive proposal $s<i$ blocked $i$ in the actual process. Charging **every** such pair gives the upper bound
$$
V(S)-V(S')\le
\sum_{s\in J_t}\sum_{s<i<t}B_sB_i\frac{\eta_U}{r_i}.
$$
Independence and $q_i/r_i\le 2$ now give
$$
\mathbb E\langle p_t,\ell_t\rangle-
\mathbb E\langle p_t,\widehat\ell_t\rangle
\le 2\eta_U\sum_{s\in J_t}q_s(t-s).
$$
This one-sided argument uses the bounded nonnegative test loss. It works even when the actual proposal at $s$ was turned down.

## Total cost

Let $b$ be the last round of the epoch. The total over the epoch is bounded by the following sum over the prefix.
$$
\sum_{t\in F}\sum_{s\in J_t}q_s(t-s)
\le\sum_{s\le b}q_s\sum_{j=1}^{d_s} j
=\sum_{s\le b}\frac{d_s}{4L}\le U/(4L).
$$
Thus the total bias is at most $\eta_U U/(2L)$. Combining with the potential and second moments yields regret against any one fixed arm of at most
$$
\frac{\log K}{\eta_U}+(2L+1)\eta_U K U
=2\sqrt{(2L+1)K U\log K}.
$$
Use the same hindsight-best arm in each epoch. The largest budget is less than $2(T+D)$, and the sum of square roots of occupied budgets is at most its square root times $1/(1-1/\sqrt2)$. This gives a constant $2\sqrt2/(1-1/\sqrt2)<10$ in the displayed bound.

## Stronger result for arbitrary capacity

Let $C\ge1$, $K\ge2$. There is a single anytime learner for the same protocol, with **neither** $T$ **nor** $D$ given, such that
$$
R_T \le 141\sqrt{K(T+D/C)+D\log K}. \tag{1}
$$
All time indices in the manuscript start at one. The formalization starts at zero, which rotates the slot labels by one and leaves the conflict sets unchanged. Delays are still announced before the corresponding actions. The constant is deliberately loose. An optional variation caps the influence of outliers. We first give the argument for (1).

The choice of a combination of two entropy terms is due to [Zimmert and Seldin, §3](https://proceedings.mlr.press/v108/zimmert20a/zimmert20a.pdf#page=3). The source paper already uses this combination with scheduling in [Algorithm 2](https://arxiv.org/pdf/2503.19856v2#page=11). The steps to check here are the new proposal probabilities, use of **marginal** admission weights, and the cost of selection. The conditional admission hypothesis of the source's Definition 4.2 is generally false for this learner, so its Theorem 4.4 is not invoked.

### A deterministic scheduling inequality

Give each round the slot $t\bmod C$. Its closed interval of occupancy includes
$$
a_t = 1+\lfloor d_t/C\rfloor
$$
possible starts in that slot, counting itself. Define
$$
J_t^C=\{s<t:s+d_s\ge t,\;s\equiv t\bmod C\},\qquad
P_t=\{s\in J_t^C:a_s\ge a_t\},\qquad
H_t=\sum_{s\in P_t}1/a_s.
$$
Use proposal probability
$$
q_t=\frac{1}{2a_t(2+H_t)^2}.
$$
Use the initial independent-coin admission rule with $J_t^C$ in place of $J_t$. Earlier positive coins assigned to other slots never veto. Thus within each slot accepted intervals are disjoint even at an endpoint. All probabilities can be computed by scanning public delay information. No proposed-but-rejected round enters the tracking set.

We claim that for every $t$ and every prefix ending at $n$,
$$
\sum_{s\in J_t^C}q_s\le\tfrac12,\qquad
\sum_{t\le n}\frac1{q_t}\le24\sum_{t\le n} a_t. \tag{2}
$$

**Load at one time.** For any $s\in J_t^C$, consider members of $J_t^C$ of length at least $a_s$. Those earlier than $s$ all cover $s$, and together contribute at most $H_s$ in reciprocal length. Those starting at or after $s$ are at most $a_s$ in number, since their start times lie in that slot from $s$ through $t$ and $s$ covers $t$. They contribute at most one. Thus
$$
\sum_{i\in J_t^C:a_i\ge a_s}1/a_i \le 1+H_s. \tag{3}
$$
Order $J_t^C$ by nonincreasing length, breaking ties arbitrarily. When $s$ is reached let the running reciprocal sum go from $x$ to $y=x+1/a_s$. By (3), $y\le1+H_s$. Therefore
$$
2q_s \le \frac{y-x}{(1+y)^2}\le\frac1{1+x}-\frac1{1+y}.
$$
This telescopes. In particular $r_t=q_t\prod_{s\in J_t^C}(1-q_s)\ge q_t/2$.

**Cost over time.** For any nonnegative weights $f_s$,
$$
\sum_{t\le n} a_t\sum_{s\in P_t}\frac{f_s}{a_s}
 \le\sum_{s\le n} a_s f_s. \tag{4}
$$
Indeed any fixed $s$ can occur at most $a_s-1$ times and each occurrence has $a_t\le a_s$. Taking $f_s=1$ bounds $\sum a_t H_t$ by $\sum a_t$. Each ordered pair of terms in $H_t^2$ has one of its two lengths at least the other, so by (3)
$$
H_t^2\le2\sum_{s\in P_t}\frac{1}{a_s}
        \sum_{i\in P_t:a_i\ge a_s}\frac1{a_i}
       \le 2\sum_{s\in P_t}\frac{1+H_s}{a_s}.
$$
Apply (4) again to get $\sum a_t H_t^2\le4\sum a_t$. Expanding $2\sum a_t(2+H_t)^2$ proves (2). In particular
$$
\sum_{t\le n}1/r_t\le48(n+D_n/C),\quad
D_n=\sum_{t\le n}d_t .
$$

The third inequality bounds the bias.
$$
\sum_{t\le n}\sum_{s\in J_t^C}q_s(t-s)
\le\sum_{s\le n} q_s C(a_s-1)a_s/2\le D_n/16 . \tag{5}
$$
The possible positive lags in that slot are $C,2C,\ldots,(a_s-1)C$ and $q_s\le1/(8a_s)$. The bounds (2)–(5) also hold with any fixed subset of starts deleted from every set and every sum, counting lengths in the original time units.

### Learning rule

At round $t$ use the smallest dyadic budget $U\ge V_t$ with
$$
V_t=K(t+D_t/C)+D_t\log K.
$$
Restart the **learning** state whenever this budget changes. As before keep the scheduling state across changes. On the epoch of budget $U$ set
$$
A=6\sqrt{U/K},\quad B=\sqrt U/\log K,\quad
F(p)=\sum_i[-2A\sqrt{p_i}+B p_i\log p_i],\qquad
p(L)=\arg\min_{p\in\Delta_K}(\langle p,L\rangle+F(p)).
$$
This time $A,B$ are coefficients. Write $Z_t$ for the admission indicator to avoid ambiguity. Define $p_t=p(L_t)$, where $L_t$ sums all estimates of the present epoch released **strictly before** round $t$. Play using a fresh action draw of law $p_t$ and afterwards flip the scheduled coin. For an admitted round use the estimate
$$
\widehat\ell_{t,i}=\frac{Z_t\mathbf1_{\{I_t=i\}}\ell_{t,i}}{r_t p_{t,i}}
$$
on release. Store the index, its arm, the probability of that arm, and $r_t$ in that slot. Only public delays and internal coins are needed to determine admissions. The learner must not use a pending action to alter future plays before its estimate is released. Its weights ignore all unreleased actions, even when their indices are already in the tracking set. There is no action-dependent delay.

### Sensitivity to unfinished feedback

Every minimizer is strictly positive by the infinite negative slope at zero. Strict convexity gives uniqueness. Write $\phi(z)=-2A\sqrt z+Bz\log z$. For $R\ge0$ coordinatewise put $p=p(L)$, $p'=p(L+R)$. The stationarity equations read $L_i+\phi'(p_i)=\nu$ and $L_i+R_i+\phi'(p'_i)=\nu'$. One has $\nu'\ge\nu$, since otherwise every probability would decrease. Where $p'_i<p_i$, integrate the decreasing curvature $\phi''(x)=A/(2x^{3/2})+B/x$ to find
$$
(p_i-p'_i)_+\le \min\{2p_i^{3/2}/A,\ p_i/B\} R_i . \tag{6}
$$
In particular for **any** test loss $y\in[0,1]^K$,
$$
|\langle p-p',y\rangle|
 \le\sum_i (p_i-p'_i)_+\le\langle p,R\rangle/B. \tag{7}
$$
The first inequality uses that the positive and negative parts have equal sum. This one-sided perturbation of cumulative inputs permits comparison of two different action processes via their common initial scores.

### Estimated regret, conditional on a schedule

Fix all coins and analyze the action draws. Augment each epoch $E$ by defining estimates for all its admissions, including those that arrive too late. Define $p_t^+$ as the minimizer using **every** estimate of $E$ through round $t$, in chronological order. For comparator $i$, telescoping the minimum value of the objective gives
$$
\sum_{t\in E}\langle p_t^+-e_i,\widehat\ell_t\rangle
 \le F(e_i)-\min F\le 2A\sqrt K+B\log K.
$$
Indeed the minimum increment is at least its new optimizer's linear increment. The range bound follows from $\sum\sqrt{p_i}\le\sqrt K$ and the entropy bound $\log K$.

Let $W_t=\{s\in E:s<t,\ s+d_s\ge t\}$ include all slots. Apply (6) to $R=\widehat\ell_t+\sum_{s\in W_t}\widehat\ell_s$ and separate its two parts.
$$
\langle p_t-p_t^+,\widehat\ell_t\rangle
 \le \frac{2}{A}\sum_i p_{t,i}^{3/2}\widehat\ell_{t,i}^2
   + \frac{1}{B}\sum_{s\in W_t}\sum_i p_{t,i}\widehat\ell_{s,i}\widehat\ell_{t,i}.
$$
The first sum has conditional mean at most $\sqrt K\,Z_t/r_t^2$, since the expectation over the fresh draw leaves $\sum_i\sqrt{p_{t,i}}\,\ell_{t,i}^2$.

For the second sum fix $s\in W_t$. All estimates from rounds before $s$ are functions of the earlier draws and the deterministic coin schedule. Given those draws and every later random seed through $t$ except the one at $s$, the distribution $p_t$ and draw $I_t$ ignore $I_s$ because that estimate has yet to arrive. Equivalently average first over the fresh action at $t$, then over the action at $s$, keeping all intervening seeds fixed. The conditional expected contribution from this pair is bounded by
$$
\frac{Z_sZ_t}{r_s r_t}\ \mathbb E\sum_i p_{t,i}\ell_{s,i}\ell_{t,i}
 \le\frac{Z_s Z_t}{r_s r_t}.
$$
On averaging the schedule, $\mathbb E Z_t=r_t$ and $\mathbb E Z_sZ_t\le q_sq_t\le4r_sr_t$ by independence of proposals, with no independence assumption on admissions. Thus up to the last time $n$ of the epoch the second-moment term costs at most $96\sqrt K(n+D_n/C)/A$, and the pending cross terms at most $4D_n/B$.

### Selection with several slots

The estimated play loss still averages to the play loss conditional on $Z_t=1$. Couple actual and selected schedules by forcing the current coin to one and the coins in $J_t^C$ to zero. At $t$ the current coin is irrelevant to the action. If no earlier coin changes, the policies coincide. Otherwise let $s$ be the first changed earlier coin. The two processes use common random seeds, hence have identical actions and estimates for all indices before $s$.

Let $L^0$ be the sum of all those common estimates from before $s$ that belong to the current epoch and are released before $t$. The same $p^0=p(L^0)$ serves as a reference for both policies. At $s$ itself no feedback is available by play $t$. In **each** process the remaining part of its scoring vector consists of nonnegative estimates from indices $s<i<t$ with $i+d_i<t$. These indices have unchanged proposal coins, although admissions, policy probabilities and the arms drawn may differ.

Condition on the original coins. For an eligible $i$, the reference $p^0$ is a function of earlier action random seeds. The expected inner product of $p^0$ with that run's estimate at $i$ is at most $\mathbf1_{\{B_i=1\}}/r_i$ by ordinary importance weighting over its fresh action draw. Here $B_i$ denotes the original proposal coin and the same **numerical** propensity $r_i$ is used in both runs. Apply (7) to each run against this reference. An upper bound on their expected absolute test loss difference is
$$
\frac{2}{B}\sum_{s\in J_t^C}\sum_{s<i<t}
       \mathbf1_{\{B_s=1\}}\frac{\mathbf1_{\{B_i=1\}}}{r_i}.
$$
The extra terms for unneeded pairs only increase this bound. Using independence of the original coins, $q_i/r_i\le2$, and (5), the total bias on the epoch is at most $D_n/(4B)$. This argument does not require that the two processes choose the same arms after $s$. With several slots they generally do not.

### Bound and extensions

Combining the three estimates, the expected actual regret on an occupied epoch is at most
$$
 2A\sqrt K+B\log K+
 96\sqrt K(n+D_n/C)/A+\frac{17D_n}{4B}
 \le 29\sqrt U .
$$
Use $K(n+D_n/C)+D_n\log K\le U$ in the last inequality. The largest budget is less than $2V_T$, and $29\sqrt2/(1-1/\sqrt2)<141$. This proves (1) against every fixed arm.

**A few large delays.** The analysis gives the following anytime variant.
$$
 R_T\le142\min_{S\subseteq[T]}\left\{|S|+
 \sqrt{\sum_{t\notin S}\big[K+(K/C+\log K)d_t\big]}\right\}. \tag{8}
$$
Set $z_t=K+(K/C+\log K)d_t$, $y_0=0$ and
$y_t^2=y_{t-1}^2+\min\{z_t,1+2y_{t-1}\}$ with $y_t\ge0$. When the second option is strictly smaller, skip this round for learning and scheduling and play any arm. On retained rounds use (1) with the budget statistic summing only retained $z_t$, ignoring deleted starts in the proposal rule and preserving the original time units. The inequalities above only used upper bounds on the number of possible later starts and pairs, so they hold for the retained sequence. Each skip adds exactly one to $y$. Retained weight sums to at most $y_T^2$. For any fixed $S$, induction gives $y_t\le|S\cap[t]|+\sqrt{\sum_{s\le t,s\notin S}z_s}$. On $S$ this uses $y_t\le y_{t-1}+1$, elsewhere it uses $\sqrt{(a+b)^2+z}\le a+\sqrt{b^2+z}$ for $a,b,z\ge0$. Thus skips cost at most $y_T$ and retained regret at most $141y_T$.

**Full information.** For this feedback variant one slot suffices at all capacities. Set $C=1$, use $\widehat\ell_t=Z_t\ell_t/r_t$ and retain only the $B$-entropy term. In (6) apply the $p_i/B$ estimate to both current and pending terms. The current contribution in expectation is at most $\sum_{t\le n}1/(B r_t)\le48(n+D_n)/B$. The remaining cross, bias and range bounds are unchanged with $A=0$. Dyadic budgets for $V_t=(t+D_t)\log K$ and $B=\sqrt U/\log K$ give $O(\sqrt{(T+D)\log K})$.

The bandit and full-information rates have the same parameter dependence as the source's fixed-delay comparisons in their applicable regimes. These are upper bounds. They do not establish a lower bound for every fixed delay array, nor do they address non-clairvoyant or action-dependent delays.
