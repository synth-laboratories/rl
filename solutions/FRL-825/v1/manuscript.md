# When another epoch makes PPO learn the wrong action

A rare, large win can cross the upper clipping threshold on its first update. Smaller losses can stay active on every pass over the very same batch. Their relative weight then grows with the number of epochs. This effect survives an infinite stream of fresh data and a learned TD critic.

Here are answers to [FRL-825](../../../questions/FRL-825/v1/) for unregularized, tabular, finite-horizon softmax PPO-Clip.

* **Global convergence fails in general.** In a two-stage problem, two epochs converge to the strictly worse action almost surely. Both actions are sampled infinitely often. With exactly the same steps and critic, a single epoch or removal of the clip yields the optimal limit. One can instead get recurrent swings from near zero to near one, or random selection between the two corners. Section 2 gives an exact drift test, including zero drift, and Section 3 an exact worst-case step threshold for a binary family. The threshold depends on the upper clip, the individual minibatch weight and the epoch count.
* **Vanishing steps change the answer.** For square-summable, nonsummable steps, we give a sharp universal condition for the relative speed of the TD critic in a broad schedule class. It is an iterated logarithm test. For power laws the critic exponent can be at most the actor exponent. Equal exponents with any positive ratio suffice. Without the condition, even sampling every state infinitely often need not suffice. Sections 4–6 prove the result for any finite number of states and actions, allowing ties, asymmetric clipping, arbitrary fixed epoch counts and GAE.
* **Finite-time stationarity.** For any fixed positive ratio between the two effective steps, the mean squared gradient and the mean on-policy squared TD critic error are $O(N^{-1/2})$ over $N$ fresh batches of fixed size. The bound needs no policy or state coverage constant. It also applies to simultaneous updates with a refreshed critic. With $B$ trajectories per batch the bound becomes $O(1/N+1/\sqrt{NB})$. There is no error floor from reusing a fixed-size random batch. Section 7 explains why a triangular argument works even on one time scale.
* **Speedup depends on the comparison.** At the same small per-update actor step one can get an actual factor approaching $K$ in batches to a target. At matched total steps per batch the two methods have the same fluid limit. There is no general strict speedup. Section 8 makes the budgets and the performance criteria explicit.

These statements distinguish increasing the amount of data, reusing it more times, and enlarging the step. They do not characterize arbitrary optimizers, critics with shared parameters, or every finite MDP at constant step.

## 1. The updates

There are $H$ layers of decisions, indexed from zero. States carry their layer, with independent vectors of logits $\theta_s$. Write $p_s=\operatorname{softmax}(\theta_s)$, $d_s$ for the on-policy probability of visiting $s$ in an episode, and $V_s,Q_{sa}$ for current policy values. Rewards are bounded. The discount satisfies $0<\gamma\le1$, the start law is fixed and $J$ is its expected discounted return. All initial parameters are finite. Terminal values are zero. We discuss all states reachable with positive probability under some policy.

Each outer iteration collects $B$ independent complete trajectories from the current policy. Fix the denominators of the ratios at that policy. There are $K$ epochs, each with $m$ equal-sized minibatches of the $BH$ transitions, $m$ dividing $BH$. Random reshuffling means a fresh uniform permutation each epoch. Unless indicated otherwise each sample occurs once per epoch. Use ascent on the minibatch average of
$$
 \gamma^h\min\{r\widehat A,\ [r]_{1-\epsilon_-}^{1+\epsilon_+}\widehat A\},\qquad
 r=p_{\rm current}(a\mid s)/p_{\rm old}(a\mid s).
$$
Here $[\,\cdot\,]_l^u$ denotes clipping into the indicated interval. Use any fixed samplewise choice between the two slopes at a kink. Both clip widths are strictly positive. There is no explicit regularizer, KL projection, gradient normalization, entropy term or advantage standardization.

For a trace $0\le l\le1$ use detached advantages
$$
 D_h^l(w)=\sum_{t=h}^{H-1}(\gamma l)^{t-h}
       (R_t+\gamma w_{s_{t+1}}-w_{s_t}).
$$
The actor uses $l=\lambda$. This $\lambda$ is a trace, not a regularization coefficient. The tabular critic uses the semigradient increment $D_h^\nu(w)$ at the visited row, for a possibly different trace $\nu$. TD(0) has $\nu=0$. Write the effective actor and critic steps as $\alpha=Km\eta_a$ and $\beta$. We use two protocols.

1. **Frozen advantages.** Compute advantages at the start of the batch. Take one critic step per batch, adding $\beta/B$ times the sum of the visited increments to each row. Take the $Km$ actor steps of size $\eta_a$ with the frozen advantages. In the binary experiment below the last layer may also use a visit-wise TD update.
2. **Joint steps.** At each minibatch, compute both increments with the current critic and update simultaneously. Use a critic step $\eta_c=\beta/(Km)$ on the minibatch average of $H D_h^\nu$ at the sampled rows. This includes recomputing traces on the stored paths. The same minibatch can drive both updates. The positive results also allow independent sampling with replacement from the stored transitions in place of reshuffling, taking $BH$ draws per epoch for each gradient.

The units matter. [Döring et al., Algorithm 1 and Eq. (1)](https://arxiv.org/pdf/2602.03386v1#page=8) include an extra factor $H$ in the gradient, absorbed here into the actor step. Their absolute-ratio indicator discards both tails. We use the signed minimum in the question. In the single-trajectory counterexample the two conventions agree for symmetric thresholds. We take the ordinary truncated GAE in their Section 7. [Su et al., Section 2 and Theorem 3.1](https://arxiv.org/pdf/2610.10273v1#page=7) study joint updates, a Monte Carlo critic, policy coverage and a population KL budget. Our rates are specific to the tabular structure, with a different proof.

For the general results take $0<\beta\le1$ in the frozen protocol and $0<\beta H/(Km)\le1$ in the joint protocol. Both keep the critic bounded. Indeed $w_s+D_h^\nu(w)$ is a convex combination of the sampled one-step through remaining-horizon targets, so induction backwards gives deterministic finite bounds at every layer. Each individual row update is a convex interpolation. The same argument applies at all the intermediate steps.

## 2. An exact constant-step test

### A binary decision with a TD critic

Consider two initial actions, $i$ and $j$. Each leads to a random outcome with finite support. The outcome specifies the first reward and a second state with just one action and a deterministic payment. Write $Y_i,Y_j$ for the total discounted returns. The last-layer value is learned by TD with step one on a visit, so each observed payment is stored after the batch. The first layer uses the frozen protocol with constant $0<\beta\le1$. Use any two traces, any $\eta_a>0$, and any fixed $B,K,m$. Use independent uniform reshuffling, allowing $m=1$. For $B=1,\beta=1$ this is precisely the single batch TD rule at both layers.

Let $x=\theta_i-\theta_j$, $p=1/(1+\exp(-x))$. Within one batch let $u$ be the change so far in $x$. A sample of $i$ with frozen advantage $a$ adds, when active,
$$
 h\frac{e^u(1-p)}{(1+p(e^u-1))^2},\qquad
 h=c a,\qquad c=\frac{2\eta_a m}{BH}.
 \tag{1}
$$
A sample of $j$ with advantage $a$ adds $-ca\,p e^u/(1+p(e^u-1))^2$. All contributions in the same minibatch use the same $u$. This follows by differentiating both logits. The two likelihood ratios are $e^u/(1+p(e^u-1))$ and $1/(1+p(e^u-1))$.

The change per batch is uniformly bounded at every $x$. Each step has a bound exponential in the accumulated absolute change, and we iterate this bound a fixed finite number of times. If all samples are $j$, the change is $O(p)$ near zero. Both actions occur infinitely often almost surely. Otherwise after a finite time all samples are of one kind. On such a suffix $e^{-x}$ grows by at most a constant per batch if the missing action is $i$, also when $p$ is away from zero by the bounded change. Hence the conditional batch probabilities of seeing $i$ have divergent sum, contradicting conditional Borel–Cantelli. Interchange the roles for $j$. Each positive-probability outcome is therefore observed in finite time almost surely.

From then on the frozen root advantages are exactly $Y-w$ and the TD critic obeys
$$
 w'=(1-\beta)w+\beta\overline Y,
$$
with $\overline Y$ the batch average. All the following transition arguments can start at the stopping time of full discovery. In particular the critic keeps learning. It is not a supplied baseline.

### The two numbers

Imagine an indefinitely long run of batches of $j$ alone. Its stationary root critic has law
$$
 W_j=\beta\sum_{t\ge0}(1-\beta)^t\overline Y_{j,t}
$$
with independent averages of $B$ returns. Draw $w$ from that law independently of a new batch containing one $i$ and $B-1$ copies of $j$, all with independent returns. Use the ordinary random permutations. Let $G_i$ be the right limit as $p\downarrow0$ of the resulting change in $x$. Put
$$
 M_i=\mathbb E G_i.
$$
Define $M_j$ after interchanging the actions and reversing $x$. These are changes per single rare observation. For finite inputs the limit has a direct evaluation.

Start $u=0$. Put $h=c(Y_i-w)$. On each of $K$ passes add $h e^u$ unless the directional clip stops the update. For $h>0$ the stopping inequality is $e^u>1+\epsilon_+$, for $h<0$ it is $e^u<1-\epsilon_-$. The other samples contribute zero in the limit. At an exact equality, take the sign for sufficiently small positive $p$ using (1) with the actual other samples, rather than rounding the limiting ratio. A clipped sample can be tested again next pass. This prescription is finite in the following sense. For each possible earlier sequence of active branches the expression in $p$ is real analytic near $[0,1]$. A rare ratio cannot be identically at the threshold, since the same analytic branch at $p=1$ has ratio one. The common ratios tend to one. Hence the tests stabilize for all small $p>0$, and the limiting change has error $O(p)$ for those fixed inputs. At no point does the prescription depend on the derivative convention at an exact tie.

**Theorem 1.** Exclude only the case of two identical deterministic returns.

* A corner $p_i=0$ attracts with positive probability from every finite initialization exactly when $M_i<0$.
* If exactly one number is negative the policy tends almost surely to its associated corner. If both are negative there is almost sure convergence with both limits having positive probability.
* If neither is negative, $\liminf p=0$ and $\limsup p=1$ almost surely. Zero drift at an endpoint already prevents convergence to that endpoint.
* On convergence to $p_i=0$,
$$
 \frac{x_n}{\log n}\longrightarrow -1,\qquad
 \frac{\#\{i\text{ draws before batch }n\}}{\log n}
       \longrightarrow \frac{1}{|M_i|}\quad\text{almost surely}.
 \tag{2}
$$

If both deterministic returns coincide, $w$ approaches their common value geometrically after discovery, the actor increments are absolutely summable and the limit is interior.

### A block estimate including the discontinuities

We give the proof because using the mean advantage in (1) can give the wrong sign. Even averaging the rare jump at the initial critic value generally gives the wrong answer.

At a large negative starting $x$, set $b=1+|x|$ and $L=\lceil b^4\rceil$. Hold this length fixed for the block. Write $\Delta=x_{n+L}-x_n$, $D$ for the number of draws of $i$ within it, and condition on the past. The estimates below are uniform over the bounded initial critic. For some constants $a,A>0$, in the nondegenerate case,
$$
\begin{aligned}
 \mathbb E\Delta &= BLp\{M_i+O(b^{-2})\},&
 a Lp &\le \mathbb E\Delta^2\le A Lp,\\
 \mathbb E D &= BLp(1+o(1)),&
 \mathbb E D^2 &\le A Lp .
\end{aligned} \tag{3}
$$
Here $B$ and the other algorithmic parameters remain fixed. The contributions of $|\Delta|>b/2$ to polynomial moments are $o(Lp/b^q)$ for every fixed $q>0$.

First expose independent potential returns and permutations. On an all-common path the logits move by $O(Lp)$ in total. Up to and including a single rare draw they move by at most a constant, with total motion from all-common batches $O(Lp)$. The probability of any specified single-rare location with all other draws common is $p+O(Lp^2)$ uniformly in the potential data. The no-rare path has probability $1-O(Lp)$. These statements follow by multiplying conditional action probabilities. Before the exceptional batch the instantaneous rare probability is $p(1+O(Lp))$, and afterwards it is $O(p)$.

To control large displacements, argue as follows. Through $r$ exceptional batches, before a possible next one, the rare probability is bounded by $C p e^{Cr}$ as long as $r\le\delta b$ for sufficiently small fixed $\delta>0$. Indeed the exceptional changes are bounded and $CLp e^{Cr}=o(1)$ bounds the common motion by induction, enlarging $C$ if necessary. Count individual rare draws instead of batches for an upper bound. For $2\le r\le\lfloor\delta b\rfloor$,
$$
 \Pr(D\ge r)\le (CBLp)^r e^{Cr(r-1)} .
$$
This uses the union bound over the $BL$ indices, stopping at the $r$th rare draw, including several in a single batch. Shrink $\delta$ so the sum against a fixed exponential in $r$ times any fixed polynomial in $r$ is $O((Lp)^2)$ for $r\ge2$ in this range. Reaching $\lfloor\delta b\rfloor$ already costs $\exp(-\Omega(b^2))$ in probability. Beyond it the deterministic bounds $CL,BL$ on absolute motion and count suffice for all polynomial moments. Take $\delta$ small enough that before this cutoff the motion is less than $b/2$. These estimates also show that the probability of a displacement larger than $b/2$ **anywhere** in the block is at most $\exp(-\Omega(b^2))$.

Along the all-common path the first-order change is
$$
 -KcBp\sum_{t=0}^{L-1}(\overline Y_{j,t}-w_t)
 =-KcBp(w_L-w_0)/\beta
$$
with error $O(L^2p^2)$, since all the common ratios stay strictly inside the clip. The first-order sum thus costs only $O(p)$. Its dependence on the no-rare path probability costs at most $O(L^2p^2)$. On a single-rare path it remains to average the exceptional batch change over its $BL$ possible locations. Permutations make the location within the batch immaterial in expectation. The changes outside this batch cost $O(Lp)$ before multiplying by its path probability.

We record exactly why in this average the exceptional change can be replaced by $G_i$ evaluated at stationarity, to an error of $O(b/L)+o(b^{-2})$ for its first two moments.

* If $\beta=1$, discard the first batch. The pre-batch critic then has its finite stationary law on the common path. The preceding right-limit estimate is uniform over the finite inputs.
* If the common return is deterministic and $\beta<1$, discard the first $C_0 b$ batches. After them the initial error in $w$ is $O((1-\beta)^{C_0 b})$. For the finitely many limiting inputs, every ratio test at a limiting equality on a fixed branch has some finite order of vanishing in $p$, by analyticity and the value at $p=1$. Choose $C_0$ so the critic error is smaller in order than all of these powers. The actual rare probability before that batch is between $p/2$ and $2p$. The branch signs agree, and the smooth branches give $O(p)$ error.
* Otherwise the common stationary law has a uniform concentration estimate $\sup_z\Pr(|W_j-z|\le r)\le C r^\xi$ for some $\xi>0$. To see this, retain every $k$th independent digit $\overline Y_{j,t}$ in the geometric sum, conditioning on all other digits. Take $k$ so large that the maximum retained tail after any digit has range less than half the minimum spacing of that digit at its scale. The first $q$ retained digits then give disjoint sets separated by at least $c_0(1-\beta)^{k(q-1)}$. At sufficiently small interval length only one prefix is possible, with probability at most $(\max_v\Pr(\overline Y_{j,0}=v))^q$. Taking $q$ proportional to $\log(1/r)$ proves the claim.

  Couple from stationarity using exactly the same prior common returns. After discarding $C_0 b$ batches the two baselines differ by $O(p)$ for large $C_0$. At $p=0$ each possible rare ratio on a fixed branch is real analytic in the baseline and equals one at $w=Y_i$. Thus its difference from either threshold has only finitely many zeros on the bounded interval, each of finite order. The $O(p)$ neighborhoods in **test value** of these zeros have probability $O(p^{\xi'})$ for some $\xi'>0$, by the concentration estimate and the finite orders. Include also the possible sign change at $w=Y_i$. Off this exceptional set (use sufficiently large constants in the neighborhoods), the branches agree and the change differs by $O(p)$. The estimate follows by uniform boundedness.

In all cases the limiting second moment is positive. A nonzero rare advantage moves on the first pass and subsequent limiting rare moves have the same sign. Independence would force both actions to have the same deterministic return if the rare advantage vanished almost surely. The estimates now give (3), in fact with $\mathbb E\Delta^2/(BLp)\to\mathbb E G_i^2$.

### From the block to the limit

Observe the process at successive block ends, choosing the next length from the current $x$. Consider its negative tail $x<-R$ and stop on exit, for large fixed $R$. Use positive smooth extensions of functions of $-x$ away from this tail. The following drift calculations use Taylor's formula on $|\Delta|\le b/2$ and the preceding tail bounds otherwise.

If $M_i\ge0$, the function $\log(-x)$ has negative drift at most $-a' Lp/b^2$. Indeed its linear term is $\mathbb E\Delta/x$, at most $O(Lp/b^3)$ in the adverse direction, and the uniformly negative second derivative on the Taylor interval contributes at most $-a' Lp/b^2$ after adjusting the constant. The extension can be bounded on the right. The stopped positive supermartingale converges to a finite value and its accumulated drift loss is finite almost surely, by summing the expectation inequalities. Nonexit would keep $|x|$ bounded by convergence of the logarithm, forcing infinite drift loss. Thus this tail is exited almost surely from each starting time.

If $M_i<0$, apply the same argument to $1/(-x)$, extended positively with a positive lower bound on $x\ge-R$. Its drift is at most $-a' Lp/b^2$ because now the linear term is strictly negative of this order and the curvature term is $O(Lp/b^3)$. From sufficiently far down the tail the probability of ever exiting at block ends is at most $1/2$ by the stopped supermartingale bound. On nonexit, finiteness of $\sum Lp/b^2$ forces $x\to-\infty$ at block ends. The within-block tail bound and conditional Borel–Cantelli give this convergence at all times. Conversely, any trajectory ultimately tending to this corner stays in the tail from some integer time onward. Taking a countable union allows the stopped arguments on all such events.

To prove (2), let $S$ accumulate $BLp$ at successive block starts. On permanent residence in the attractive tail $S$ must diverge, since otherwise (3) and martingale convergence give finite total logit change. More explicitly, localize at bounded sums of the conditional variance bounds, which here have bounded increments. By (3) the two centered block sums, divided by $S$, tend to zero on divergence. This is the usual martingale strong law obtained by dividing each centered increment by $1+S_{\rm next}$, using $\sum\Delta S/(1+S_{\rm next})^2<\infty$, and applying Kronecker's lemma. Thus $x/S\to M_i$ and the count divided by $S$ tends to one. A block consumes $\Delta S/(Bp)$ batches. For each small $\delta>0$, eventually $1/p$ lies between $e^{(|M_i|-\delta)S}$ and $e^{(|M_i|+\delta)S}$. The increments of $S$ tend to zero, so summing the two exponential bounds by comparison with their integrals gives $\log n/S\to|M_i|$. Block lengths are polynomial in $S$, negligible compared with $n$. Monotonicity interpolates counts. For the logits, the same within-block estimate with $b/2$ replaced by $\delta b$ gives $o(b)$ maximum displacement almost surely, using the finite drift loss. This proves (2).

Finally, if $M_i<0$, some $j$ return is strictly larger than some $i$ return. These two outcomes can force an arbitrarily negative logit starting from any compact set after discovery. Alternate all-$j$ high batches and all-$i$ low batches. The critic approaches its two-cycle geometrically. After a bounded warmup each sampled advantage favors $j$ by a fixed positive margin in the corresponding direction, including for $\beta=1$. The first active step gives progress bounded below on compact logit intervals, and all later steps have the same weak direction. For any fixed target depth this is a bounded-length path with probability bounded below uniformly over the initial compact set and bounded critic. The conditional probability of convergence to the corner is therefore bounded below on each such compact set. Since the conditional probabilities of eventual convergence given the history tend to its indicator, infinitely many returns to a fixed compact set cannot occur on failure of that convergence. With bounded jumps, escape from all compact sets implies convergence to one of the two corners. For two nonnegative numbers both tails must instead be exited, so there are infinitely many visits to a fixed compact interval. Both strict outcome comparisons are then possible, since if one action weakly dominated the other across all pairs of outcomes, one number would be negative. Repeating the forcing argument on separated returns to the interval hits every fixed depth on each side almost surely. This proves Theorem 1.

## 3. How much clipping is safe?

### A concrete failure, and the other regimes

Take $H=2$, $\gamma=1$, $B=m=1$, $\eta_a=\beta=1$, $K=2$, $\epsilon_-=\epsilon_+=1/5$, and both traces zero. All first rewards are zero. The second-state payment on action $j$ is zero. On $i$ it is $1/2$ with probability $q$ and $-1/20$ otherwise, in distinct states. Thus $c=1$. For $q=1/8$ the true gap is $3/160>0$. From (1),
$$
 M_i=\frac1{16}-\frac7{160}(1+e^{-1/20})<0,\qquad
 M_j=-\frac1{16}+\frac7{160}(1+e^{1/20})>0 .
$$
The first jump on the large observation crosses the threshold in either direction, and the small one crosses neither. Theorem 1 gives $p_i\to0$ almost surely. In particular even the liminf of the value gap is positive. The mean policy gradient nevertheless tends to zero. The stored second-layer values are eventually exact. The root critic equals the previous observed return and converges in probability to zero, with infinitely many nonzero observations almost surely.

For a single epoch the two numbers are the true gap and its negative. With two epochs and **no clip**, replace $1/16$ in the first expression by $(1+e^{1/2})/16$, and the negative contribution in the second by $-(1+e^{-1/2})/16$. The signs reverse. The proof of Theorem 1 applies verbatim with no stopping tests. Thus deletion of just the clip, or deletion of just the extra epoch, restores almost sure optimality here. More generally $K=1$ always has the mean-difference test. This comparison is consistent with the bandit and REINFORCE results of [Mei et al.](https://arxiv.org/abs/2502.07141) and [the NeurIPS 2025 analysis](https://papers.neurips.cc/paper_files/paper/2025/hash/17a84369cf6e2803101294b5d74dd92c-Abstract-Conference.html).

With the original clip and $q=1/6$, both numbers are positive, since $1+e^{-1/20}<2<1+e^{1/20}$. This gives persistent oscillation with a strict true gap. At $q=(1+e^{-1/20})/(11+e^{-1/20})$ the first number is zero and the second is positive, still giving oscillation. For bistability take instead the two $i$ payments $1/5,-1/5$ with probabilities $11/20,9/20$, and $(\epsilon_-,\epsilon_+)=(1/2,1/10)$. Positive jumps clip immediately and negative ones continue. Both numbers are strictly negative and the true gap is $1/50$.

### Exact uniform threshold

Fix the binary TD protocol of Section 2, including $B,m,K,\beta$ and both widths, and allow any finite-support returns whose **joint range** has length at most $D>0$. Let $T=\log(1+\epsilon_+)$ and define
$$
 F_0(h)=0,\qquad F_{r+1}(h)=F_r(h)+h\exp(F_r(h)).
$$
For $1\le r<K$ let $t_r$ be the unique positive solution to $F_r(t_r)=T$. For $K\ge2$ put
$$
 b_*=\min\{t_r:1\le r<K,\quad t_r>T/K\}.
 \tag{4}
$$
The set contains $t_1=T$. Use $b_*=\infty$ for one epoch.

**Theorem 2.** The almost sure **liminf** guarantee in the question, $\liminf_n(V^*-V^{\pi_n})=0$, holds for **every** member of this family, from every finite initialization, if and only if
$$
 \frac{2\eta_a m D}{BH}\le b_* .
$$
When this fails some member converges to a strictly worse action almost surely. For $K=2$ the threshold is simply $\log(1+\epsilon_+)$. The lower clip and the root critic step can affect the instance test, but drop out of this worst-case threshold. No finite widths and positive constant step give a scale-free guarantee across all bounded reward scales for $K\ge2$.

**Proof.** For negative $h$ every limiting move is at least $h$, even if it is suppressed. For positive $h$ the limiting jump follows $F_r$ until it first lies at or above $T$. If the limit equals $T$, some subsequent passes may or may not move. Once another limiting move occurs, the limit is strictly above $T$. Thus a jump below $Kh$ requires a stop after $r<K$ positive moves with $F_r(h)\ge T$ and $F_r(h)<Kh$. The functions $F_r$ increase strictly from zero to infinity and $F_r(h)/h$ is nondecreasing on $h>0$, by the recurrence. It follows that $t_r>T/K$ and $h\ge t_r$.

Under $cD\le b_*$ this could only happen at $h=t_r=cD=b_*$. Then the rare return must attain the top of the range and $w$ the bottom. All common advantages are nonnegative, so their actor contributions are nonpositive. For sufficiently small positive $p$, at any bounded $u\ge0$ the multiplier in (1) is less than $e^u$. The active positive update map is increasing in $u$ throughout the bounded path for small $p$, by differentiation. Equivalently one can bound each positive increment by $h e^{\max(0,u)}$ with strict inequality. Thus through $r$ passes the rare ratio before each new use is strictly below $e^{F_r(h)}$ after $r$ positive moves, with the corresponding bound at all earlier passes. Even at equality with the limiting threshold the next update is active. This rules out the early stop. Consequently $G_i\ge Kh$ throughout the stated range and $M_i\ge Kc(\mathbb E Y_i-\mathbb E Y_j)$. A strictly better action cannot go extinct.

By Theorem 1 the better action either wins or is visited arbitrarily near probability one. If the means tie all policies are optimal. This proves sufficiency for the liminf guarantee.

Conversely let $cD>b_*$. Choose a minimizer $r$ in (4) and $h$ just above $t_r$ with $h<cD$,
$$
 F_{r-1}(h)<T<F_r(h)<Kh .
$$
The common $j$ return is zero. In scaled units $cY_i$ takes values $h$ and $-z$ with probabilities $q$ and $1-q$. Choose small $z>0$ with $h+z\le cD$. With $i$ rare, the common critic is exactly zero and $M_i=q F_r(h)+(1-q)F_K(-z)$ for sufficiently small $z$. At $q_0=z/(h+z)$ the true means tie yet $M_i<0$, since $F_K(-z)/z\to-K$. With $j$ rare there is a strictly positive margin at $q_0$. In fact $|cW_i|\le\max(h,z)$ and the negative-argument bound strengthens to
$$
 G_j\ge -K c W_i + (cW_i)_+\big(1-e^{-(cW_i)_+}\big).
 \tag{5}
$$
For $W_i>0$ use the first two passes, the second either suppressed or scaled by $e^{-cW_i}$. The others are each bounded below by $-cW_i$. For $W_i\le0$ the positive argument is at most $z$, so no stop occurs. The expectation of the added term is positive. For example, the latest common batch contains a specified high observation with probability $q$, which forces $cW_i\ge\beta h/B-z\ge\beta h/(2B)$ on choosing $z$ still smaller. Now increase $q$ slightly beyond $q_0$. The strict lower bound in (5) persists in expectation, despite any branch changes, and the negative sign of $M_i$ persists too. Theorem 1 gives almost sure selection of the wrong action. This proves necessity.

**Last iterates have a different threshold.** For every $K\ge2$ and positive constant step, however small, take two equally likely scaled $i$ returns $\pm z$ and constant $j$ return zero. Choose $z>0$ so small that the interval of scaled differences $[-2z,2z]$ never reaches either threshold on any pass in the limit, and $2z\le cD$. Then $F_K(v)>Kv$ for every nonzero $v$ in this interval. The strict inequality follows already at the second pass, with the later corrections nonnegative. Each of the two random arguments has mean zero, neither is identically zero, and both $M$'s are positive. Perturb the probability slightly to give a strict true gap. Strict positivity persists by continuity, for example by coupling the infinite common histories using uniforms and dominated convergence. Thus there is no positive uniform constant step for last-iterate optimality. Here **reuse itself** creates the obstruction, even without clipping. Theorem 2 distinguishes this failure from convergence to a strictly wrong corner.

## 4. A sharp schedule test for global convergence

Return to the finite layered MDP of Section 1. Use deterministic positive steps indexed by batch with
$$
 \sum_n\alpha_n=\sum_n\beta_n=\infty,\qquad
 \sum_n(\alpha_n^2+\beta_n^2)<\infty.
$$
The per-batch sizes and epoch counts are fixed. Write
$$
 A_n=\sum_{k<n}\alpha_k,\qquad
 f_0(t)=t,\qquad f_{h+1}(t)=\log(1+f_h(t)),\qquad
 r_n=\beta_n/\alpha_n.
$$
For both protocols of Section 1 define the test
$$
 \sum_n r_n\big(f_{H-1}(A_{n+1})-f_{H-1}(A_n)\big)=\infty .
 \tag{6}
$$

**Theorem 3.** Suppose $r_n$ is eventually nonincreasing or is bounded away from zero eventually. When (6) holds, from every finite initialization, almost surely at every reachable state
$$
 V_s^{\pi_n}\to V_s^*,\qquad w_{n,s}\to V_s^*,\qquad
 \sum_{a:Q^*_{sa}<V_s^*}p_{n,sa}\to0 .
$$
This holds for all traces. For $H\ge2$ and $\lambda,\nu<1$, (6) is also necessary for a universal guarantee even just of zero liminf start gap. In particular this necessity includes TD(0) with any $\lambda<1$. For actor trace one the actor conclusions always hold. Condition (6) is still necessary for universal critic convergence, for any critic trace. The sufficiency and the Monte Carlo actor conclusion need only that ratios eventually remain inside the clip, a property proved below. The same is true for the counterexamples.

For $\alpha_n\asymp(n+1)^{-a}$ and $\beta_n\asymp(n+1)^{-b}$ with $1/2<a,b\le1$ and $H\ge2$, the universal policy threshold for $\lambda,\nu<1$ is **$b\le a$**. Indeed if $b>a$, $f'_{H-1}(A_n)\le1/(1+A_n)$ and the test fails by comparison with $\sum n^{a-b-1}$. The proof of necessity can use a constant multiple of $(n+1)^{a-b}$ as a decreasing majorant, with the same finite test, so the power comparison needs no monotonicity beyond the indicated two-sided orders. If $H=1$, (6) is simply divergence of the critic steps.

For an example at a slower separation, take $\alpha_n=1/(n+2)$ and $r_n=1/\log(2+A_n)$. Then (6) holds for two layers and fails for three, by the integral test. The chain below explains the loss of one logarithm per rare decision. Outside the schedule class, a positive decreasing minorant satisfying (6) suffices and a decreasing majorant with finite series gives the negative results.

### One-batch expansion

In what follows $C$ denotes a finite constant, possibly changing between inequalities. Condition on the pre-batch history. Write $t_s$ for the layer of $s$, $a_s=\gamma^{t_s}/H$. Let $q^l_{si}$ be the conditional expected target $w_s+D^l_{t_s}(w)$ given $s$ and action $i$, using the old policy and the initial critic. Thus
$$
 q^l_{si}=\mathbb E[R+\gamma((1-l)w_y+l\bar q^l_y)\mid s,i],
 \qquad \bar q^l_s=\sum_i p_{si}q^l_{si},
$$
with zero continuation at termination. The following estimates hold uniformly for all sufficiently small steps. Set $\zeta=\alpha+\beta$, or $\zeta=\alpha$ in the actor estimate for frozen advantages:
$$
\begin{aligned}
 \mathbb E\Delta\theta_{si}
 &=\alpha a_s d_s p_{si}(q^\lambda_{si}-\bar q^\lambda_s+O(\zeta)),\\
 \mathbb E\Delta w_s
 &=\beta d_s(\bar q^\nu_s-w_s+O(\alpha+\beta)).
\end{aligned} \tag{7}
$$
The actor increments in a row sum to zero, before and after taking expectations. For two actions the actor remainder after removing $\alpha a_s d_s$ is $O(\zeta p_{s1}p_{s2})$ since the same estimate applies to either coordinate. The critic error in (7) is zero in the frozen protocol.

Here are details controlling the probabilities in the remainder. A log softmax coordinate has gradient of norm at most two. As long as total actor motion is at most one, every ratio is at most $e^2$. Each gradient is then bounded by a deterministic constant including the advantage bound, even if clipped. Stopping at a first crossing of one proves total motion at most $C\alpha$ for sufficiently small $\alpha$. In particular the ratios stay within $[\exp(-C'\alpha),\exp(C'\alpha)]$. Eventually no clip is encountered. This is a consequence of the steps, without a trust-region hypothesis. Shrinking thresholds work too if both widths divided by $\alpha_n$ diverge. Critic motion is bounded by $C\beta$. Each sample's trace changes by $O(\beta)$ at most.

At the old parameters the expectation follows by the score identity and equal expected sample multiplicities. In row $s$, coordinate $i$, a sample of action $k$ at this row has absolute score at most $\mathbf1_{k=i}+p_{si}$ initially. The change of $p_{si}$ is at most $C\alpha p_{si}$ by the log bound. Thus the per-sample error relative to the initial ratio gradient with initial advantage is at most $C\zeta(\mathbf1_{k=i}+p_{si})$ on this row, zero on other rows. Its average in expectation is at most $2C\zeta d_s p_{si}$. The same visited-row argument gives the critic remainder. This proves (7) despite reuse. The centered increments have conditional second moments bounded by $C\alpha^2$ and $C\beta^2$ respectively, so their cumulative sums converge almost surely. We use only the usual square-integrable martingale convergence theorem.

## 5. Why the actor keeps exploring

At one row suppress $s$. Use time $T_n=\sum_{k<n}\alpha_k d_{k,s}$. We prove a pathwise bound for each action $i$:
$$
 \sum_{k<n}\alpha_k d_{k,s} p_{k,i}\ \ge\ c_1\log(1+T_n)-C_1 .
 \tag{8}
$$
The constants may be random, with $c_1>0$ almost surely. They do not require convergence of any critic.

Subtract the centered cumulative actor increments in this row from $\theta$ to obtain $y$. The shift is bounded, $\sum_i y_i$ is constant, and by (7), $|\Delta y_i|\le C\Delta T\,p_i$ after a finite prefix. Start the following sums after that prefix, absorbing finite constants. Set $Z=\sum_i e^{\theta_i}$ and $\Delta U=\Delta T/Z$. By the bounded shift and the elementary exponential difference bound,
$$
 \Delta(e^{-y_i})\le C e^{-y_i}\Delta T\,p_i\le C'\Delta U.
$$
Thus $e^{-y_i}\le C(1+U)$. If there are $k$ actions, conservation of the sum of $y$ gives $Z\le C(1+U)^{k-1}$ by multiplying the bounds for all other coordinates. Consequently $1+T\le C(1+U)^k$ by summing $\Delta T=Z\Delta U$. On the other hand
$$
 \sum p_i\Delta T=\sum e^{\theta_i}\Delta U
 \ge c\sum\frac{\Delta U}{1+U}\ge c\log(1+U),
$$
which proves (8).

For a positive-probability edge $(s,i)\to y$, $d_y\ge P(y\mid s,i)d_s p_{si}$. Starting with the initial state masses and following any path of length $h$ now gives
$$
 T_{s,n}\ge c_s f_h(A_n)-C_s
 \tag{9}
$$
at every reachable state of layer $h$, by induction. Constants inside the logarithms change the outside constants only. Every action has infinite actor time and, by conditional Borel–Cantelli on even the first trajectory per batch, infinitely many samples.

The critic time is $\sum r_n\Delta T_s$. If $r_n$ is eventually bounded below, divergence follows. Otherwise use summation by parts with eventually decreasing positive $r_n$: a lower bound $T_n\ge c F_n-C$ on partial sums implies $\sum r_n\Delta T_n\ge c\sum r_n\Delta F_n-C'$ on every prefix. The same holds with both inequalities reversed for an upper bound. Indeed the coefficients of interior partial sums are $r_{n-1}-r_n$, with a nonnegative endpoint coefficient and bounded total mass. Since $f_h\ge f_{H-1}$ for $h\le H-1$, (6) and (9) give infinite critic time on every reachable row.

### Identification of the limit

Work backwards over layers. Suppose successor values and critics converge to their optimal values. Then $q^\lambda_{si}\to q_i=Q^*_{si}$ and likewise for $\nu$ by the recursion. For the actor with $\lambda=1$ we only need successor policy values. At the last layer neither premise is needed.

Let $v_n=p_n\cdot q$ on this row, $g_i=p_i(q_i-v)$. As a function of logits $v$ has gradient $g$ and bounded Hessian. Taylor's formula, (7) and the convergent martingale give
$$
 \Delta v_n=a_s\Delta T_n(\|g_n\|^2+o(1))+\Delta E_n,
 \tag{10}
$$
where $E_n$ converges almost surely. Indeed the predictable gradient times the centered increment is still square summable in conditional variance, and the second-order errors are summable. The $o(1)$ inside the clock does not need to be summable.

On any closed interval disjoint from the finite set of $q_i$, the squared gradient is bounded below by a positive constant whenever $v$ is in the interval, by compactness of the simplex. Its zeros require the support to be in a single value level. There can be no late downcrossing of a positive-width interval of this kind. Between last entry from above and first exit below, the predictable term is nonnegative, the tail oscillation of $E$ tends to zero, and individual steps vanish. Thus $\liminf v=\limsup v$, since distinct limits would enclose such an interval. A limit outside the finite set would force unbounded increase by infinite $T$.

If a better action $i$ remained, (7) gives $\Delta y_i\ge c\Delta T\,p_i$ eventually. Since these increments tend to zero,
$$
 \Delta(e^{-y_i})\le -c' e^{-y_i}p_i\Delta T\le -c''\Delta U .
$$
But $U$ is infinite by the power bound on $T$. This contradicts positivity. Hence only optimal actions can retain mass in the limit and $V_s^{\pi_n}\to V_s^*$ by convergence of successors.

For the critic (7) is now scalar averaging toward $V_s^*+o(1)$ with weights $b_n=\beta_n d_{n,s}$ tending to zero with infinite sum, and a convergent cumulative centered noise $M_n$. Replacing $w_n$ by $w_n+M_\infty-M_n$ removes the noise and changes the target by $o(1)$. Products of $1-b_n$ tend to zero, so the corrected and original iterates both converge to $V_s^*$. This closes the induction and proves the positive assertions.

## 6. Why the schedule test is necessary

Suppose (6) is finite, with $r_n$ eventually nonincreasing, or with an eventually nonincreasing positive majorant whose test is finite. Consider a chain with a state at each layer. Before the final state, stop yields zero forever in separate absorbing rows, and continue incurs a deterministic cost $k_h>0$ and goes to the next chain state. The final state pays one. Initialize every critic and logit to zero. Absorbing critic rows stay zero.

First suppose $\lambda,\nu<1$. Fix $0<\delta<1$ and put $l_*=\max(\lambda,\nu)$. Choose
$$
 \gamma(l_*+(1-l_*)\delta)<k_{H-2}<\gamma,
 \qquad \sum_{h=0}^{H-2}\gamma^h k_h<\gamma^{H-1}
$$
by taking the other costs sufficiently small. Following the entire chain is strictly optimal. Run an auxiliary process clipping the last **critic** from above at $\delta$ after every update. On every sampled path, the two penultimate continue targets are bounded above by a strictly negative constant, even on a visit revealing the final reward. All earlier continue targets are also strictly negative and all earlier critic values nonpositive by backwards induction and convex interpolation. Stop targets are zero. These assertions concern targets, before subtracting the current row baseline. The auxiliary process has the same uniform bounds, including $O(\beta)$ critic motion, so the actor part of (7) still applies.

Let $p_h$ be the continue probability, $x_h$ its log odds, $d_h$ the chance to reach this row. For all sufficiently late batches,
$$
 \mathbb E\Delta x_h\le-c\alpha d_h p_h(1-p_h)
 \tag{11}
$$
by the two-action remainder. The positive constant is uniform in the past. Choose a late deterministic index $N$. Condition on the event of always sampling stop at the first row for the first $N$ batches. It has positive probability and leaves all parameters at their initial values. Uniformly in this conditioning, with probability tending to one as $N$ increases, the centered actor partial sums from $N$ onwards are all bounded in absolute value by one for the log odds at every row. This follows from the martingale maximal inequality and the square-summable tails.

On this event, put $y_h$ equal to $x_h$ minus that cumulative centered sum. Then $y_h$ is nonincreasing from zero, $x_h\le1$ and $p_h$ stays bounded away from one. By (11),
$$
 \Delta e^{-y_h}\ge c e^{-y_h} p_h(1-p_h)\alpha d_h\ge c'\alpha d_h.
$$
The constants are independent of $N$. Starting the row clocks $T_h$ anew at $N$, we obtain
$$
 p_h\le C/(1+T_h),\qquad
 T_{h+1}=\sum p_h\Delta T_h\le C'\log(1+T_h).
$$
For the last inequality use $\Delta T_h\le1$ in the late tail, so the left sum of the decreasing integrand costs at most twice the integral. Iteration gives
$$
 T_{H-1,n}\le C f_{H-1}(A_n-A_N),\qquad n\ge N ,
 \tag{12}
$$
using $\log(1+Cx)\le\max(1,C)\log(1+x)$. In particular $p_0\to0$.

By summation by parts the last row's total expected-exposure clock $\sum_{n\ge N}\beta_n d_{H-1,n}$ on this event is bounded by
$$
 C\sum_{n\ge N} r_n
 \left[f_{H-1}(A_{n+1}-A_N)-f_{H-1}(A_n-A_N)\right].
$$
Use the majorant here and below if appropriate. This upper bound tends to zero. To see why the shift causes no problem, make $r(t)=r_n$ on $[A_n,A_{n+1})$. The sum is $\int_0^\infty r(A_N+u) f_{H-1}'(u)\,du$. Eventual monotonicity and finiteness of (6) imply $r(t)\to0$, since the iterated logarithm tends to infinity. For domination fix a first late $N_0$. The function $r(A_{N_0}+u)$ is bounded near zero and at most $r(u)$ for $u\ge A_{N_0}$. This gives integrable domination.

Finally the **actual** total critic step weights used at the final row equal the sum of its expected-exposure increments plus a martingale with conditional variance per batch at most $C\beta_n^2$. This holds also with resampling and joint updates because weight counts depend only on sampled occurrences. The maximal inequality makes all the latter martingale partial sums smaller than $\delta/3$ in absolute value with high conditional probability, jointly with the actor bounds by a union bound. Take $N$ so late that the deterministic bound is also below $\delta/3$. Each final-row increment is nonnegative and no larger than its step weight, from zero. The clamp never acts, including within any batch. On this positive probability event the true process goes to the wrong start action. Yet (8)–(9) still give infinite sampling.

For necessity of universal **critic** convergence alone, at any traces, choose instead $k_{H-2}>\gamma$ and all earlier costs positive. Now the same strict negativity holds with no clamp, because the final critic stays at most one. Repeat (11)–(12) and the weight argument to get positive probability of final value always below $\delta$ despite its true value one. This proves the negative assertions of Theorem 3.

## 7. Finite time with one learned TD critic

Write $g_s=(p_{si}(Q_{si}-V_s))_i$ for the row gradient and $e_s=w_s-V_s$. Define
$$
 Z=\sum_s d_s(\|g_s\|^2+e_s^2).
$$
Here $Z$ has a different role from the softmax normalizer in Section 5. It controls both the on-policy tracking error and $\|\nabla J\|^2$, since $\nabla_{\theta_s}J=\gamma^{t_s}d_s g_s$. All state sums are finite.

**Theorem 4.** Fix any $R>0$. For constant effective steps $0<\alpha\le R\beta$, $0<\beta\le\beta_0$, both protocols of Section 1 satisfy
$$
 \frac1N\sum_{n<N}\mathbb E Z_n
 \le C\left(\frac1{N\alpha}+\frac{\alpha+\beta}{B}\right).
 \tag{13}
$$
Here $\beta_0>0,C<\infty$ can depend on the finite dimensions, horizon, discount, reward and initial critic bounds, $R$ and clip widths. They are independent of $N,B,K,m$, the initial logits and minimum visitation or action probabilities. Take the effective steps comparable to a sufficiently small constant times $\min(1,\sqrt{B/N})$ at any fixed positive ratio. This gives $O(1/N+1/\sqrt{NB})$. With $T=NKm$ actual actor updates and fixed $K,m,B$ it gives $O(T^{-1/2})$. The mean squared policy gradient over **all** actor steps has the same bound. It is the number of fresh trajectories that enters the statistical term. The small-step constant ensures the clip does not fire, without assuming any population constraint or modifying the algorithm. Theorem 1 illustrates why such a qualification matters.

### Triangular drift

Use $P_{sy}$ for the probability, starting at $s$, of subsequently visiting $y$ under the current policy, with $P_{ss}=1$ and zero for unrelated rows. Then $d_sP_{sy}\le d_y$ and
$$
 \nabla_{\theta_y}V_s=\gamma^{t_y-t_s}P_{sy}g_y
$$
when $y$ is in the same or a later layer, with derivative zero at earlier layers. This follows by conditioning at $y$. All these values have uniformly bounded first and second derivatives by finite horizon and softmax.

The population directions corresponding to old-parameter minibatches, **per effective step**, are
$$
 F_s=a_s d_s(g_s+b_s),\qquad C_s=d_s(-e_s+u_s).
$$
The errors satisfy
$$
 \|b_s\|^2+|u_s|^2\le C\sum_{t_y>t_s} P_{sy} e_y^2 .
 \tag{14}
$$
Indeed, expanding the expected trace target as a mixture of multi-step targets, its difference from the true value target is an average of discounted future $e_y$'s. For the actor there is also the bounded score. Conditional Jensen gives (14) in either case. No error of the current row enters $b_s$ because that baseline cancels. The directions have squared norm at most $CZ$.

Use the potential
$$
 \Phi(\theta,w)=\sum_s U_s\big(V_s-\rho e_s^2\big),\qquad
 U_s=L^{t_s},\qquad \rho=\tau\alpha/\beta.
$$
Choose $\tau>0$ so small, using $R$ and boundedness, that $1/2\le1+2\rho e_s\le3/2$ everywhere on the critic box. Take $L\ge1$. Differentiating gives
$$
 \nabla_{\theta_y}\Phi=D_y g_y,\quad
 D_y=\sum_{s:t_s\le t_y} U_s(1+2\rho e_s)
              \gamma^{t_y-t_s} P_{sy},\qquad
 \partial_{w_y}\Phi=-2\rho U_y e_y .
$$
In particular $U_y/2\le D_y\le C U_y$ with $C$ independent of $L$. This alignment is why the sum uses values starting from every state, with no visitation factor in the potential.

By $2ab\le a^2+b^2$, (14), and $\min_s a_s>0$,
$$
\begin{aligned}
 \alpha\langle\nabla_\theta\Phi,F\rangle+
 \beta\langle\nabla_w\Phi,C\rangle
 &\ge c\alpha\sum_s U_s d_s(\|g_s\|^2+e_s^2)\\
 &\quad - C'\alpha\sum_s U_s d_s\sum_{t_y>t_s}P_{sy} e_y^2.
\end{aligned}
$$
Here $c>0$ may depend on $\tau$, and both constants are independent of $L$. Each cross term has $U_s d_sP_{sy}\le U_y d_y/L$, so choose $L$ sufficiently large once. The resulting lower bound is $c'\alpha Z$. The potentially large dependence on the horizon is explicit in this choice. No limiting time-scale separation is needed.

### Reusing the same data

We detail this part since a pathwise $O(\alpha)$ bound on the gradient discrepancy alone would lose the large-batch conclusion. Condition on the start of a batch. Put $\ell=Km$. Write $F_k^0,C_k^0$ for the empirical directions on minibatch $k$ evaluated at the original parameters, including ratio one. In the frozen protocol spread the single critic update uniformly for purposes of this notation, using the same full empirical critic vector each time. The actor never uses this interpolated value. Denote the actual directions by $F_k',C_k'$, with the same artificial interpolation for the frozen critic.

Uniformly over prefix lengths $0\le j\le\ell$,
$$
 \mathbb E\left\|\ell^{-1}\sum_{k<j}(F_k^0,C_k^0)\right\|^2
 \le C(Z+1/B).
 \tag{15}
$$
First the full-batch direction has mean $(F,C)$ and variance $O(1/B)$ by independence of trajectories, without any independence inside a trajectory. Given the buffer, each complete reshuffled epoch is its mean after normalization by the epoch size. The centered sum over a last incomplete epoch of at most $BH$ bounded vectors has conditional second moment $O(BH)$ before sample normalization, by sampling without replacement. For example, distinct draws have cross moment equal to minus the population centered second moment divided by $BH-1$, with population size one trivial. The normalization of that sum in (15) is $1/(KBH)$. With replacement, at most $KBH$ independent centered terms give the same bound. These arguments apply componentwise for each protocol.

Write $\chi_k$ for total Euclidean displacement of actor and critic from the initial values before step $k$, using the indicated interpolation. If $I_{k,s}\in[0,1]$ is the fraction of the minibatch visiting row $s$ (sum the two fractions for separate draws, so at most two), then
$$
 \|(F_k'-F_k^0)_s\|+|(C_k'-C_k^0)_s|
 \le C I_{k,s}\chi_k .
$$
This follows from bounded local derivatives, since $\beta_0$ ensures the clip stays inactive as proved before (7). The log ratio denominator causes no singularity by the same path estimate. The frozen critic difference is zero. Taking conditional $L^2$ norms, Minkowski and (15) give
$$
 \|\chi_j\|_{L^2}
 \le C(\alpha+\beta)\sqrt{Z+1/B}
 +\frac{C(\alpha+\beta)}{\ell}\sum_{k<j}\|\chi_k\|_{L^2}.
$$
By induction or the finite geometric bound the second term costs at most a constant factor. Substitution gives the separate estimates
$$
 \|\theta_j-\theta\|_{L^2}\le C\alpha\sqrt{Z+1/B},\qquad
 \|w_j-w\|_{L^2}\le C\beta\sqrt{Z+1/B}
 \tag{16}
$$
for all prefixes, including the final update. As $\mathbb E I_{k,s}^2\le C d_s$, Cauchy–Schwarz also gives
$$
 \|\mathbb E\Delta\theta_s/\alpha-F_s\|+
 |\mathbb E\Delta w_s/\beta-C_s|
 \le C\sqrt{d_s}(\alpha+\beta)\sqrt{Z+1/B}.
 \tag{17}
$$
This step allows arbitrary correlation between the movement and the reused samples.

In the linear term of Taylor's formula for $\Phi$, the price of (17) is at most
$$
 C\alpha(\alpha+\beta)\sqrt Z\sqrt{Z+1/B}
 \le C\alpha(\alpha+\beta)(Z+1/B)
$$
by the gradient identities. The Hessian blocks involving the critic have norm at most $C\rho$ and the actor block is uniformly bounded. By (16) the expected Taylor remainder costs at most $C(\alpha^2+\rho\beta^2+\rho\alpha\beta)(Z+1/B)$, also bounded by the last display. After decreasing $\beta_0$ if necessary we obtain
$$
 \mathbb E[\Delta\Phi\mid\text{past}]\ge
 c''\alpha Z-C\alpha(\alpha+\beta)/B.
$$
The potential is uniformly bounded. Summation gives (13), and (16) with smoothness of $J$ gives the extension over the inner actor iterates. This proves Theorem 4.

## 8. Speed in fresh batches

Here is an actual hitting-time comparison, followed by two limitations. Count complete rollouts, with no charge for the repeated gradient computation.

**Theorem 5.** Let $B=m=1$, $H=2$, $\gamma=1$ with two initial actions leading to deterministic final payments one and zero, no first reward, all logits and values initially zero. Use frozen TD(0) for both traces, fixed $0<\beta\le1$ and fixed positive clip widths. Let $\tau_K$ be the first batch index with log odds $x$ of the better action at least a prescribed $z>0$. For small $\alpha=K\eta_a$,
$$
 \mathbb E\tau_K=\frac{e^z-e^{-z}+2z}{K\eta_a}+O(1+1/\beta).
 \tag{18}
$$
This is also the first hitting time of a fixed performance level and of a fixed small squared-gradient threshold. Indeed $J=p$ and $\|\nabla J\|^2=2p^2(1-p)^2$ with $p\ge1/2$ throughout.

**Proof.** Write $v$ for the learned value of the paying state. It starts at zero and increases by $\beta(1-v)$ on its visits. The root estimate stays between zero and $v$ by convexity. Thus all actor increments favor the paying action weakly, $x\ge0$ and $\mathbb E\sum_n(1-v_n)\le2/\beta$ by conditional contraction. The small-step expansion gives $\mathbb E\Delta x=\alpha p(1-p)v+O(\alpha^2)$ conditionally and $0\le\Delta x\le C\alpha$. For $U(x)=e^x-e^{-x}+2x$, $U'(x)=1/(p(1-p))$. Before hitting, Taylor expansion on the bounded interval up to the possible overshoot gives $\mathbb E\Delta U=\alpha v+O(\alpha^2)$. Summing to $\tau_K\wedge n$ first gives
$$
 (\alpha-C\alpha^2)\mathbb E(\tau_K\wedge n)
 \le U(z)+C'\alpha+2\alpha/\beta.
$$
This proves integrability and the desired upper bound. Passing to the limit in the other direction yields $U(z)\le(\alpha+C\alpha^2)\mathbb E\tau_K$, proving (18).

Thus relative to the corresponding single-step advantage actor–critic (A2C) update at the **same** small per-update actor step, the ratio of expected rollout counts tends to $1/K$. The compute count has no corresponding leading gain. If A2C uses $K\eta_a$ instead, the leading rollout cost agrees. The Section 3 failure even reverses the performance ordering at the original fixed common step.

More generally at matched $\alpha$ and matched $\beta=r\alpha$ for fixed $r>0$, as $\alpha\downarrow0$ all the Section 1 methods on time $t=n\alpha$ have the same finite-interval limit in probability, uniformly on each such interval:
$$
 \dot\theta=F,\qquad \dot w=rC.
$$
This includes one full-batch A2C update when the same advantage and critic rules are used. To verify this, the directions are uniformly Lipschitz on the bounded critic box by the finite softmax recursions. The flow remains there by inward-pointing convex targets. At most $t/\alpha$ steps accumulate $O(t\alpha)$ conditional-mean discrepancy by (7), and the supremum of the centered partial sums is $O_{L^2}(\sqrt{t\alpha})$ by the martingale maximal inequality. Comparing to the Euler expansion of the flow and iterating the Lipschitz bound proves the assertion. This comparison does not require large $B$.

Finally no number of epochs buys more independent information about the rewards. Even any adaptive learning method needs order $\Delta^{-2}$ fresh episodes for a uniform expected value gap below $\Delta/8$ on the following two problems, $0<\Delta\le1/4$. The first arm pays Bernoulli with mean $1/2\pm\Delta$ and the second has mean $1/2$. A smaller gap in both problems forces the expected final probabilities of the first arm to differ by more than $3/4$. But by the KL chain rule the history divergence is at most $N B$ times the binary divergence, which is at most $16\Delta^2$ by $\log(1+x)\le x$. Identical conditional computations on the data add no divergence. Pinsker bounds the difference of these expectations by $\sqrt{8NB}\,\Delta$. This is a value lower bound. A small softmax gradient alone need not identify a good policy.

## 9. Boundaries of the result

The exact constant-step test uses one binary decision, finite return support, ordinary reshuffling, and the specified learned critic. It is an obstruction already inside tabular TD control. More decisions, recomputation inside the epoch or approximation error can change the constant-step dynamics. The schedule theorem concerns global behavior under the stated step classes, not every irregular schedule. The finite-time result is for stationarity and tracking. Its constants can deteriorate badly with horizon. None of these theorems requires selecting a unique optimal policy or bounds the time to discover a long rare path uniformly over MDPs.

The signed clip, detached trace and strictly on-policy sampling matter. The results leave open a full stability classification for general constant steps, fully shared parameterizations, Adam, batch standardization or an infinite-horizon chain without time labels. Regularized stochastic analyses such as [Dai, Liu and Wen](https://arxiv.org/abs/2612.14570) treat different objectives. An explicit penalty, coverage floor or replacement of the clipped objective would change the question.
