# Imitating state trajectories by cutting the space of action probabilities

## 1. Which information can suffice?

An expert selects an unobserved action. Its visible consequence is a sample from a mixture of unknown distributions. We give a tabular method for recreating those consequences. It uses ordinary episodes, without resets to intermediate states, reward queries, expert action labels, forward planning or a model fitting oracle. Its output matches the distribution of entire state trajectories when the expert is Markov.

A restriction on the reward is essential. The question says the reward is unknown and the return is normalized. If that permits an arbitrary hidden **action** reward, the answer is negative, even with unlimited data. Let two actions have identical transitions. In one world the expert chooses the first action at the initial state and that choice alone pays one. In the other world interchange the actions. All observed data have the same law. A successful output with error below $1/2$ in the first world must put more than half its initial probability on the first choice. The opposite is necessary in the second world. One of the failure probabilities is at least $1/2$.

Here we solve the version with **state** rewards studied in [Kidambi, Chang and Sun, §2](https://arxiv.org/pdf/2102.10769v1#page=3). We distinguish two common conventions concerning time. A single transition kernel and a single expert map appear in that section. In the more general finite-horizon convention both can change at each step. The two conventions give different horizon exponents even when both use normalized returns.

### Proposed rates

Let there be $S$ states, $A\ge2$ actions and $H\ge2$ observed states per episode. There are $N\ge1$ independent demonstration episodes and $K\ge1$ fresh learner episodes with the same initial law. Neither the law nor the dynamics need be given. The environment is a finite Markov decision process. For $h<H$ the action precedes observation of $s_{h+1}$. There is no need to reproduce an action after the last observed state. We index the $H$ states in the question. The original paper includes an initial state and $H$ successors. Using $H+1$ observed states for that convention leaves the exponents unchanged. We use rewards whose sum is in $[0,1]$ on every feasible trajectory, allowing time dependence. The guarantees also apply to costs, by reversing the sign of the value comparison.

**Theorem 1 (upper bound).** Suppose the expert is Markov. Partition the pairs $(h,s)$ for $h<H$ into $B$ known cells. Require the action-conditioned next-state laws and the expert's induced next-state law to be constant within each cell. The learner needs only the partition. It does not need to know those laws. With probability at least $1-\delta$ the output has state-path total variation distance from the expert at most
$$
 \widetilde O\left(
       \sqrt{\frac{BS}{N}}+\sqrt{\frac{BS A^3}{K}}
             \right).                                           \tag{1}
$$
The hidden factors are logarithmic in $2SABHNK/\delta$. For one available action use it. The output is an episode-level mixture of Markov policies. Its value guarantee holds simultaneously for **all** unknown bounded functions of the observed state path, including normalized time-dependent sums. The learner stores a matrix on action weights per cell. Its arithmetic and bit costs are polynomial. No transition class or inverse uniqueness assumption enters the algorithm.

Using the separate cells $(h,s)$ also handles an arbitrary history-dependent expert for additive state rewards. At each positive-probability pair take the expert's conditional distribution of the action given just this pair. The resulting Markov policy has the same one-time and consecutive-state marginals by induction. Independent demonstrations give samples from the requisite conditionals across episodes. In this extension (1) compares with that Markov policy. A history-dependent expert's full path law need not be its Markov policy's law.

**Theorem 2 (lower bounds).** Fix a sufficiently small constant failure probability. Already at constant $S$, for $0<\varepsilon\le 1/64$ and $1\le m\le H-2$, examples with $O(m)$ cells force
$$
 N=\Omega(m/\varepsilon^2),\qquad K=\Omega(mA/\varepsilon^2).   \tag{2}
$$
These are separate necessities. Each permits unlimited samples of the other kind. They hold for the one-sided value requirement with one fixed hidden reward per instance, including deterministic experts, stochastic transitions and no access to expert actions. For the single-kernel, stationary-expert setting the same necessities hold with $m=1$, even for a repeated state reward averaged over time.

Thus the **horizon exponents for demonstrations and interactions** are both zero with a stationary expert and stationary dynamics ($B=S$ suffices), and both one for general stage-dependent processes with pathwise normalized additive state rewards ($B\le (H-1)S$). These statements are up to logarithms. They do not assert optimal dependence on $S,A$. The demonstration lower bound with $m$ growing allows one reward of size one on a trajectory. Requiring every individual reward to be at most $1/H$ is a stronger restriction. We give an interaction lower bound under that restriction too.

**Theorem 3 (small per-step rewards with replay).** Suppose the unknown state rewards obey
$$
 \sum_{h=1}^H\left(\max_s r_h(s)-\min_s r_h(s)\right)\le1 .
$$
For example each $r_h$ can be in $[0,1/H]$. With separate time-dependent dynamics and even a history-dependent expert, the horizon exponents become **zero for expert episodes and one for learner episodes**. For this extension we allow fitted Q updates on a replay buffer of the learner's trajectories. No forward model class is used. Sections 10–12 prove sufficiency of
$$
 N=\widetilde O(S/\varepsilon^2),\qquad
 K=\widetilde O(H S^2 A/\varepsilon^2).
$$
One obtains a policy matching the state marginals at every stage in total variation, simultaneously. The stationary demonstration lower bound and the dense interaction lower bound in §9 give necessity for the exponents. This is a separate algorithm that retains raw transitions. It does not establish the same rates under a streaming-only definition of model-free learning.

### How the algorithm uses observations

The learner maintains a region of plausible **action mixtures** in each cell. It tests the center by comparing its successor histogram with the demonstrations, in square-root coordinates. When a successor state distinguishes them, a fresh batch estimates a single separating linear functional. The update discards the samples and retains a smaller ellipsoid. The cost of a test in visits depends on its resolution. An accurate center can absorb many visits cheaply in squared distance.

Two problems with accumulating local errors are important. A cell may be common for the expert but nearly absent under a learner, or vice versa. A single episode may also revisit one cell an arbitrarily large number of times. We use two separate error budgets and cap each at one **before** averaging over paths. This allows visits of very different lengths and probabilities to contribute on the right scales.

## 2. A comparison on the tree of state paths

Write $P,Q$ for two laws on the same finite tree of histories, with transition laws given even at unreachable nodes. Use the squared Hellinger convention
$$
 D(P,Q)=\sum_\omega(\sqrt{P(\omega)}-\sqrt{Q(\omega)})^2.
$$
Let $p_x,q_x$ denote the probabilities of reaching node $x$ and let $h_x$ be the squared Hellinger distance of the next-step laws there. The initial draw can be included as a step. For nonnegative charges $a_x$ write
$$
 C_P(a)=\mathbb E_P\min\{1,\sum_{x\ {\rm visited}} a_x\},
$$
summing on internal nodes. Define $C_Q$ in the same way.

**Lemma 3 (two path budgets).** If $h_x\le a_x+b_x$ everywhere, then
$$
 D(P,Q)\le 14\{C_P(a)+C_Q(b)\}.                                  \tag{3}
$$
Conversely $C_P(h)$ and $C_Q(h)$ are each at most $6D(P,Q)$. Thus one can even minimize the right-hand budget over all splits and still recover the order of the path divergence.

Here is a proof. The identity
$$
 D(P,Q)=\sum_{x\ {\rm internal}}\sqrt{p_x q_x}\,h_x                 \tag{4}
$$
follows by telescoping the products of square roots from parent to children. It also holds on any tree obtained by turning some internal nodes into leaves, and the omitted divergence below a new leaf is at most $2\sqrt{p_xq_x}$. In particular the stopped divergence is at most the full divergence.

Call a node balanced when $p_x/4\le q_x\le4p_x$. At an unbalanced node,
$$
 2\sqrt{p_xq_x}\le4(\sqrt{p_x}-\sqrt{q_x})^2,\qquad
 \max(p_x,q_x)\le4(\sqrt{p_x}-\sqrt{q_x})^2.
$$
For instance if $\sqrt{p_x}>2\sqrt{q_x}$, use $\sqrt{p_x}-\sqrt{q_x}\ge\sqrt{p_x}/2$. The other case interchanges the two laws.

Stop at the first unbalanced node. Also stop at a balanced node **before** taking its outgoing step if including that node would make either charge sum exceed one. Put $C=C_P(a)+C_Q(b)$. Every retained step has $\sqrt{p_xq_x}\le2p_x$ and $\sqrt{p_xq_x}\le2q_x$. On each path the retained sum for either charge is bounded by its capped full sum. Equation (4) gives stopped divergence at most $2C$. The loss at unbalanced leaves is at most four times that divergence. For each other early stop, assign it to an overflowing budget. The omitted amount there is at most four times the corresponding prefix probability. These prefixes are disjoint and that budget is saturated on all their continuations. Their total loss is at most $4C$, giving (3).

For the converse stop only at the first imbalance. Under $P$ the expected retained sum of $h_x$ is at most twice the full divergence, by (4). The probability of an imbalance is at most four times the full divergence by the second leaf inequality. Together they give $C_P(h)\le6D(P,Q)$. The same proof applies to $Q$.

The constant-factor sequential Hellinger chain rule is prior work. See [Wu's exposition following Jayram](https://www.stat.yale.edu/~yw562/teaching/SDS677/chainrule-H2.pdf) for a stronger constant in the usual single-law, uncapped upper bound. We give (3) explicitly to handle two different sampling laws and truncation. By Cauchy–Schwarz the total variation distance is at most $\sqrt{D(P,Q)}$. For a uniform mixture of learner policies we may first bound the average squared distance and then apply this inequality and concavity of the square root.

## 3. Confidence and demonstration visits

The action count is denoted $d=A$ below. Set $M=KH$, choose $0<\delta<1/2$, and use the integer
$$
 L=\left\lceil\log_2\left(\frac{200 S B d (N+K+1)(H+1)}{\delta}\right)\right\rceil.
$$
For a cell $z$, denote the unknown next-state probabilities for each action by $P_a$ and the expert's by $p$. These letters refer to a single cell in §§3–5. Write $P_v=\sum_a v_a P_a$ for an action mixture $v$. There is a mixture $v^*$ with $P_{v^*}=p$. No particular inverse has to be selected by the algorithm. The laws here serve only in the proof.

**Square-root confidence.** If $m$ independent variables in $[0,D_0]$ have mean $\theta$ and average $\widehat\theta$, then except with probability $2e^{-L}$,
$$
 |\sqrt{\widehat\theta}-\sqrt\theta|\le4\sqrt{D_0 L/m}.             \tag{5}
$$
Indeed Bernstein's inequality and the variance bound $D_0\theta$ give absolute error at most $\sqrt{2\theta}u+2u^2/3$ with $u=\sqrt{D_0 L/m}$. When $\theta\ge u^2$, divide by the sum of square roots, which is at least $\sqrt\theta$. Otherwise both square roots are at most $2u$.

In each cell let $n_z$ count all visits with an observed successor in the demonstrations. Form the histogram $\hat p$ of the successors, using any probability vector for zero visits. For every coordinate use the radius
$$
 r_z=4\sqrt{L/(n_z\vee1)}.
$$
Except on a set of probability at most $\delta/8$ we have $|\sqrt{\hat p_j}-\sqrt{p_j}|\le r_z$ simultaneously. Indeed, for a Markov expert use a fresh stream of independent samples from $p$ on successive visits to the cell. Apply (5) for all possible positive prefix lengths through $NH$ and all cells and coordinates. We do not condition on the total number of visits. For a history-dependent expert using the separate time-state cells, membership at a fixed pair is determined before that transition. Across independent episodes its conditional next-state samples have the specified law given the membership indicators for that pair. Apply (5) separately in each cell and use a union bound.

We will charge
$$
 a_z=8S r_z^2=\frac{128SL}{n_z\vee1}
$$
on every visit under the expert path law. The following argument controls its capped cost without a factor for the maximum number of repeated visits.

**Lemma 4 (repeated visits).** For $N$ independent copies of a nonnegative integer $X$ with sum $n$ and an independent test copy $X'$, write
$$
 f(n)=\mathbb E_{X'}\min\{1,X'/(n\vee1)\}.
$$
For $g=\lceil\log_2(8B/\delta)\rceil$, we have $f(n)\le 8g/N$ except with probability at most $2^{-g}$.

To see this, on a block of $b$ training copies with total $n_b$, the expectation of $f(n_b)$ is at most $2/(b+1)$. For $x\ge0$,
$$
 \min\{1,x/(n_b\vee1)\}\le 2x/(n_b+x)
$$
with $0/0=0$ here. In the sum over the $b+1$ possible choices of test copy the fractions without the factor two add to at most one. By exchangeability and Markov's inequality the bound $4/(b+1)$ holds with probability at least half. Use $g$ disjoint blocks of size $\lfloor N/g\rfloor$ and monotonicity of $f$. The claim is automatic if $N<g$.

Apply this lemma to the number of visits in an episode. The cap of a sum is at most the sum of the caps. With probability at least $1-\delta/8$,
$$
 C_{\rm expert}(a)\le 1024\,BS Lg/N .                            \tag{6}
$$
For the Markov replacement of a history-dependent expert each count per path is an indicator, so the visitation distribution in a single cell is preserved exactly. The lemma imposes no independence across cells.

## 4. Local cuts on a policy

Here is the geometry in one cell. We work in $d$ coordinates to keep a full-dimensional region even if the expert uses a pure action. Put
$$
 \eta=\frac1{100d M},\quad \rho=\eta^2,\quad
 F=\{u\in\mathbb R^d:u_a\ge\eta,\quad 1/2\le\textstyle\sum_a u_a\le2\},
 \qquad v(u)=u/\textstyle\sum_a u_a.
$$
Initialize a ball of radius two around zero and maintain an enclosing ellipsoid $E$ of center $c$ and shape $Q\succ0$, defined by $(u-c)^\top Q^{-1}(u-c)\le1$. The region to preserve is the unknown ball of radius $\rho$ about
$$
 u^*=(1-2d\eta)v^*+2\eta\mathbf1 .
$$
This ball lies in $F$ and in the initial ellipsoid. Its center sums to one and has each coordinate at least $2\eta$. We will only use $u^*$ in the analysis.

**Preparing a center.** If $c$ violates an inequality of $F$, take the parallel cut through the center keeping the side containing $F$. Otherwise, if $\sqrt{Q_{aa}}>4d c_a$ for some coordinate, cut at $u_a\ge0$. After either cut replace $E$ as below and repeat. The second cut leaves the center on the retained side, at distance less than $1/(4d)$ of the radius after transforming the ellipsoid to the unit ball. When these tests finish, play
$$
 w=v(c).
$$
For all $u\in E\cap F$ we have $u_a\le c_a+\sqrt{Q_{aa}}\le(1+4d)c_a$. Consequently
$$
 w_a\ge\eta/2,\qquad v(u)_a/w_a\le 4(1+4d)\le D_0,\qquad D_0=20d.  \tag{7}
$$
This check is why a batch collected entirely from the current policy can test a different policy, even one using almost only a single action.

**Enclosure after a cut.** Use the shallow-cut ellipsoid construction. We include the formula to specify precision and the number of updates. After mapping $E$ to the unit ball and rotating the discarded direction to the first axis, every retained point satisfies $t\le\alpha=1/(4d)$ in that coordinate. Use center $-\gamma$ on this axis, parallel radius $a$ and orthogonal radius $b$, where
$$
 \gamma=\frac{1-d\alpha}{d+1},\qquad
 a=\frac{d(1+\alpha)}{d+1}=1-\gamma,\qquad
 b^2=\frac{d^2(1-\alpha^2)}{d^2-1}.
$$
For $-1\le t\le\alpha$,
$$
 (t+\gamma)^2/a^2+(1-t^2)/b^2\le1.                              \tag{8}
$$
Indeed the left side is convex in $t$ and equals one at both endpoints. The log volume ratio obeys
$$
 \log(ab^{d-1})\le-\frac{3}{4(d+1)}+\frac{d-1}{2(d^2-1)}
              =-\frac1{4(d+1)}.
$$
We allow outward rounding that leaves a decrease of at least $1/(8(d+1))$ in log volume. See §7 for details.

It follows that preserving the indicated ball permits at most
$$
 J=\left\lceil 8d(d+1)\log_2(2/\rho)\right\rceil                 \tag{9}
$$
cuts per cell. One can round the logarithm up before multiplying. If the budget would be exceeded, or a requested separating direction is zero, the algorithm falls back to any fixed policy in that cell for the rest of training. This makes the running time unconditional. Neither event occurs on the good sample event proved below.

Only the separation tests in §5 require data. The preparatory cuts, including those on coordinate widths, require no visits.

## 5. Testing a center and finding a cut

For each cell prepare a center, then test it at batch sizes $m=1,2,4,\ldots$. At a new center restart at $m=1$. Use
$$
 R_m=4\sqrt{D_0 L/m}.
$$

1. **Test the current mixture.** Record only the successor histogram $\hat q$ from $m$ visits using $w$. If every coordinate satisfies
$$
 |\sqrt{\hat q_j}-\sqrt{\hat p_j}|\le r_z+8R_m,                 \tag{10}
$$
keep the center and double $m$. Otherwise choose one violating $j$ and put $\xi=\operatorname{sign}(\hat q_j-\hat p_j)$.
2. **Estimate a separating direction.** Keep the same $w$. In a fresh batch of $m$ visits count just the occurrences of successor $j$ by action. Set
$$
 g_a=\frac{\#\{t:a_t=a,\ s_{t+1}=j\}}{m w_a}.
$$
Here $t$ indexes the sampled transitions. Discard the side violating
$$
 \xi\{g\cdot u-(g\cdot w)\,\mathbf1^\top u\}\le0.               \tag{11}
$$
This is a central cut, since $c$ is a multiple of $w$. Apply §4, discard $g$ and the counters, and test the new center.

All cells run in parallel from ordinary environment visits. Policies are fixed for a whole episode. In one cell finish at most one batch during that episode, ignoring further visits to the same cell for estimation. Update between episodes. Other cells still use their data. A batch may span many episodes. We impose no lower bound on its chance of completion. At the end, return the uniform mixture over the $K$ policies **as played**, sampling one policy once at the beginning of a new episode.

### Validity of the cuts

Assume the demonstration event of §3. In each completed first batch, (5) gives, simultaneously for all successors,
$$
 |\sqrt{\hat q_j}-\sqrt{P_w(j)}|\le R_m .
$$
In each completed second batch the usual indicator has average $g\cdot w$ and mean $P_w(j)$. Its version multiplied by $u^*_{a_t}/w_{a_t}$ has average $g\cdot u^*$ and mean $P_{u^*}(j)$. As long as $u^*$ is still retained, (7) gives a range of $[0,D_0]$. Thus the square-root errors in these two estimates are at most $R_m$ too.

For clarity, samples from an adaptively reached cell can be analyzed by attaching an independent list of action and successor draws to the batch at its start. Conditional on the past they use the frozen $w$ and the true kernel. Unused tail entries can be supplied privately for the proof. The next accepted visit is chosen before its draw. A batch that completes and has an inaccurate estimate is contained in the event that the full list is inaccurate. The second list is fresh even given the selected successor and sign. These statements permit a union bound over started batches, with unused empty batches ignored. There are at most $M$ batches taking any data. Conditional error probabilities at starts with $u^*$ retained suffice, by considering the first failure. Equation (5) costs at most $2M(S+2)e^{-L}\le\delta/8$ overall.

Suppose (10) fails. For any $u$ in the protected ball,
$$
 \begin{aligned}
 \|u^*-v^*\|_1&\le4d\eta, &
 \|v(u)-u^*\|_1&\le 2d\rho,\\
 |P_{u^*}(j)-p_j|&\le4d\eta, &
 |g\cdot v(u)-g\cdot u^*|&\le4d\rho/\eta=4d\eta.
 \end{aligned}
$$
The second bound follows from $|\mathbf1^\top u-1|\le\|u-u^*\|_1$ and $\|v(u)-u\|_1=|\mathbf1^\top u-1|$. The last uses $0\le g_a\le2/\eta$. Each $4d\eta$ difference costs at most $\sqrt{4d\eta}\le R_m$ after square roots, since $m\le M$. Hence
$$
 |\sqrt{g\cdot v(u)}-\sqrt{\hat p_j}|\le r_z+3R_m,\qquad
 |\sqrt{g\cdot w}-\sqrt{\hat q_j}|\le 2R_m.
$$
The two values inside the estimated comparison remain strictly ordered in the direction designated by $\xi$. It follows that (11) is strict for all these $u$. In particular its normal cannot vanish. This proves by induction that the ball survives and that the cut budget is never exhausted on the stated events.

### Cost of holding the center

During any batch at scale $m$, including a second batch, the following bound holds for each successor:
$$
 |\sqrt{P_w(j)}-\sqrt{p_j}|\le 2r_z+9\sqrt 2\, R_m .
$$
For $m=1$ the right side exceeds one. At $m>1$ the same center passed (10) at $m/2$. The bound follows by adding the three errors from that test. Thus the local squared Hellinger error is at most
$$
 a_z+b_{k,z},\qquad b_{k,z}=\frac{5184 S D_0 L}{m},               \tag{12}
$$
where $k$ indexes the episode. The quantities $b_{k,z}$ are fixed before episode $k$. Define them at scale one in a fallback cell. The proof only needs the error bound on the simultaneous good event.

Equation (12) does not require a valid test to have already been completed at every cell. An unvisited cell can still have a very large charge. Its importance is controlled by the probability of a visit.

## 6. Combining all visits

For the state path actually seen in training episode $k$, put
$$
 Y_k=\min\{1,\sum_{h<H}b_{k,z(h,s_h)}\}.
$$
Here $z(h,s)$ is the given cell map. At a single batch size in one cell, a batch receives at most $m$ counted visits. A completing episode may contribute additional visits, which cost at most one in the capped sum for that episode. By subadditivity of the cap the total charge attributable to that batch is at most $5184 S D_0 L+1$. This holds even if the batch never completes. At most two batches occur per size, each center starts over at size one, and a size reached after completing the previous size is at most $2M$. On the good event,
$$
 \sum_{k=1}^K Y_k
 \le U:=2 B(J+1)(2+\lceil\log_2 M\rceil)(5184 S D_0 L+1).       \tag{13}
$$

Let $Q_k$ be the state-path law of the policy chosen at the start of episode $k$. The conditional expectation given all prior data is $\bar Y_k=C_{Q_k}(b_k)$. This follows from freezing the policy for the episode. The process
$$
 \exp\left(\sum_{k\le t}\{(1-e^{-1})\bar Y_k-Y_k\}\right)
$$
is a nonnegative supermartingale from one, since $e^{-y}\le1-(1-e^{-1})y$ on $[0,1]$. Apply Markov's inequality **without** conditioning on the earlier good events. Except with probability $\delta/8$,
$$
 \sum_{k=1}^K\bar Y_k\le 2\{\sum_{k=1}^K Y_k+\log(8/\delta)\}.
$$
On intersecting all events, (3), (6), (12) and (13) give the explicit guarantee
$$
 \operatorname{TV}\left(P^{\rm expert},\frac1K\sum_{k=1}^K Q_k\right)^2
 \le14\left\{\frac{1024 BS Lg}{N}
       +\frac{2[U+\log(8/\delta)]}{K}\right\}.                    \tag{14}
$$
For the history-dependent extension use the replacement law in this display. Taking square roots proves (1). One may choose $N,K$ proportional to $BS/\varepsilon^2$ and $BSd^3/\varepsilon^2$ with a sufficiently large common polylogarithmic multiplier. For example one can double that common multiplier, checking the bound at each candidate pair before collecting any data.

A first-order total variation bound summed over all transitions would charge every small statistical error separately. Squared distances change its dependence on the number of visits. Capping before averaging is equally important when almost all the visits come from a few long paths.

## 7. Computation and the sense in which the method is model-free

The sampling policy uses a histogram under its current action mixture, a demonstration histogram, and one test of a single successor at a time. During the second batch the only recorded statistic for an action is how often that one indicator fired. The learner never estimates a transition distribution for each action and stores no feasible set of transition kernels. Its separation direction is a sampled linear functional on policies. After use this direction is discarded. The matrix retained for localization is $d$ by $d$ regardless of the number of successor states. The same successor process could be produced by several different action mixtures. The argument needs only one of them to survive in the region.

In tabular problems no computational oracle is needed. In particular no optimistic planning over candidate dynamics occurs. We use “model-free” here to specify the stored objects and operations, allowing scalar tests of the observed consequences of an action. The term does not exclude all information about the consequences of past actions, which is needed for learning. Counting stored scores and centers, the working space in numbers is $O(B(S+d^2))$ besides the output mixture, which can be stored with $O(KBd)$ further numbers. All formulas can be evaluated a polynomial number of times with ordinary tabular operations.

### A bit bound

For completeness we give rounding details. They also avoid treating an exact optimizer over real-valued ellipsoids as an oracle. Assume rational accuracy and confidence parameters. Use an integer upper bound in (9) obtained by rounding $\log_2(2/\rho)$ up first. For a cut with nonzero discarded normal $n$ (points with high inner product are removed), the exact new center and shape before rounding are
$$
 y=c-\gamma Qn/\sqrt{n^\top Qn},\qquad
 W=b^2Q+(a^2-b^2)\frac{Qnn^\top Q}{n^\top Qn}.
$$
These formulas are the affine image of (8). For either type of cut the retained subset is covered even if the cap is smaller than the one used in (8). One has $Q/4\preceq W\preceq2Q$.

Let $\tau=1/[100(d+1)^2]$ and $\lambda=4^{-J}$. At every update through $J$ the minimum eigenvalue of $W$ is at least $\lambda$ by the lower bound and the outward rounding below. Approximate $y$ by a dyadic vector $y'$ to Euclidean error at most $\tau\sqrt\lambda$. Compute a symmetric dyadic approximation to $W$ to entrywise error at most $e_0$, a dyadic number at most $\tau\lambda/(2d)$ and greater than $\tau\lambda/(4d)$. Add $d e_0 I$ to it to obtain $W'$ with
$$
 W\preceq W'\preceq W+2d e_0 I\preceq(1+\tau)W .
$$
Use $y'$ and $(1+\tau)^2 W'$ for the next ellipsoid. In the norm of $(W')^{-1}$ the center moves by at most $\tau$, so the new ellipsoid contains the exact one. Inflation costs at most $(3d/2)\log(1+\tau)<1/[8(d+1)]$ in log volume. This proves the claimed rounded decrease. At a putative next cut after $J$ one can use the exact volume estimate to see that a further retained ball would contradict the budget.

The shape eigenvalues are bounded above by $4^{J+1}$, by induction using $2(1+\tau)^3\le4$. Each exact center shift has Euclidean norm at most $\sqrt{\lambda_{\max}(Q)}$, so the centers also use $O(J+\log(d+1))$ integer bits. Each rounded shape and center can be stored with $O(J+\log(d+1))$ fractional precision bits, taking a dyadic grid fine enough for the stated error limits. The single rational factor $(1+\tau)^2$ is inserted anew after rounding. Each normal is obtained from the current center and integer counts or from the defining linear inequalities. Thus the rational operations between roundings have polynomial bit lengths. The center involving a square root can be rounded by bisection with polynomial precision since any nonzero rational radicand so obtained is bounded below by two to a negative polynomial power. Squared comparisons or a constant number of exact sign checks after squaring suffice for (10), which contains a fixed number of square roots of rational numbers. One may compare sides only after checking signs to avoid extraneous roots. Coordinate width tests use one square.

To draw a rational action distribution, sample a uniform integer below a common denominator by rejection from the next power of two. Each attempt succeeds with probability at least half. This has polynomial expected bit cost, and imposing a cap of $\lceil\log_2(8(M+1)/\delta)\rceil$ attempts per training draw changes the success probability by at most $\delta/8$ in a coupling with exact draws. At deployment the output policies specify rational probabilities exactly. These counts include the potentially large number of arithmetic operations implied by the explicit constants. We make no practical speed claim.

## 8. Two independent information requirements

We prove (2) with failure probability $1/8$ and $0<\varepsilon\le1/64$. Set $\Delta=16\varepsilon\le1/4$. First consider an experiment in which exactly one of $m$ sites, chosen uniformly, occurs per episode. The learner knows its index when choosing an action. The next observation is binary. All data before the choice are independent of the hidden parameters conditional on the site. All later data in the episode are generated by a common kernel given the site and outcome. Training never reveals payoffs.

This experiment uses five physical states. Start in a waiting state. At step $i=1,\ldots,m$, if still waiting, move to the decision state with probability $1/(m-i+1)$, independently of the action. Otherwise remain waiting. The probability of first moving at each $i$ is $1/m$. At step $i+1$ the decision produces one of two outcome states at $i+2$. Then the chain enters a cemetery state. Fill unused rows by action-independent transitions. Waiting, decision, outcome and cemetery transitions use $O(m)$ cells even for a much longer padded horizon. A single time-dependent state reward on seeing the outcome can pay one. Hence every path has normalized total reward. The demonstrations include the decision time and outcome but omit the action.

**Demonstration bound.** At site $i$ there are two types of action, labeled $+$ and $-$. Extra actions are copies. The probabilities of outcome one are $1/2+\Delta/2$ and $1/2-\Delta/2$, respectively. These transition probabilities are the same in every world. Choose independent uniform hidden signs $\sigma_i$. At site $i$ the rewarding outcome is one if $\sigma_i=+$ and zero if $\sigma_i=-$. Give reward one on the rewarding outcome and zero otherwise. The expert selects the matching type. It is deterministic and optimal.

For a returned policy write $e_i$ for its conditional probability of playing the wrong type at site $i$, including any fresh policy randomization. The value gap is
$$
 \Delta\,\frac1m\sum_i e_i .                                    \tag{15}
$$
Changing a single sign changes the demonstration law only at that site. For Bernoulli variables we use $\mathrm{kl}(p,q)\le(p-q)^2/[q(1-q)]$, from $\log x\le x-1$. Hence the KL divergence of the training transcripts at two neighboring sign vectors is at most $8N\Delta^2/m$. Interactive data add zero conditional divergence because the environment is unchanged given the learner's actions. This remains true with arbitrary adaptive stopping, by viewing training as a randomized function of the demonstrations and common environment randomness.

If $N\le m/(64\Delta^2)$, Pinsker's inequality gives total variation at most $1/4$. The average probability of a wrong sign is at least $(1-1/4)/2=3/8$ in the two worlds. This binary testing bound applies to the policy's **randomized** site decision, with the same predecision environment for deployment. Average over all sites and the other signs. If the value guarantee held with failure probability at most $1/8$ for every world, the expected average error in (15) would be at most $1/16+1/8$, a contradiction. This proves the first necessity.

**Interaction bound.** Independently at each site hide a uniform preferred action $j_i\in[d]$. Its probability of outcome one is $1/2+\Delta$, while all others have probability $1/2$. Always reward outcome one. The expert plays the preferred action, so even arbitrarily many state-only demonstrations have a law independent of the hidden indices. In this family one may even tell the learner which outcome pays. Equation (15) holds with $e_i$ the probability of missing the preferred action.

Fix all preferences except at one site $i$. For comparison use a null experiment in which every arm at that site gives mean $1/2$ during learner training and the demonstration law is kept fixed. The null is used only for change of measure. Let $N_{ij}$ count learner training choices of arm $j$ at that site, and let $f_j$ be the output probability of playing that arm there. The learner can condition on its preceding actions during deployment. Their distribution up to the site is common given its output, so $f_j$ is still a common $[0,1]$-valued function of the training transcript. With subscript 0 for the null and $j$ for preference $j$, the adaptive chain rule and Pinsker give
$$
 \mathbb E_j f_j
 \le\mathbb E_0 f_j+
       2\Delta\sqrt{\mathbb E_0 N_{ij}}.
$$
Here the step divergence in the null-to-alternative direction is at most $8\Delta^2$. Summing, using $\sum_j\mathbb E_0 N_{ij}=K/m$ and concavity, yields
$$
 \frac1d\sum_j\mathbb E_j f_j
 \le \frac1d+2\Delta\sqrt{\frac{K}{md}}.                        \tag{16}
$$
For $K\le md/(256\Delta^2)$ this is at most $5/8$. Once again the expected error is at least $3/8$, proving the second necessity.

**Stationary version.** For one site, start in the decision state and make both outcomes absorbing. At each step give the rewarding state value $1/H$. Expert and transition laws are stationary. The value gap is (15) multiplied by $(H-1)/H\ge1/2$. The two testing bounds are unchanged. Even $1/8+1/8<3/8$ gives a contradiction. This proves the stationary claim, and the repeated transitions between the same outcome states add no evidence.

## 9. Further regimes and checks on the distinction

**A reward of at most $1/H$ per step.** The interaction bound extends with order $HA/\varepsilon^2$. For $H\ge6$ use $m=\lfloor H/2\rfloor-1$ sites and keep both outcomes absorbing, as in the stationary example. Reward state one at rate $1/H$ regardless of time. Each decision affects at least half the horizon, even at the last site. The null comparisons in (16) are unchanged because the rest of each trajectory is determined by the observed outcome. The expected miss fraction bound and factor of at least $1/2$ yield the claim. The two-sign demonstration proof uses different rewarding outcomes at different sites. Keeping an outcome absorbing would in general lose this dependence when visits to it overlap in time. This is the reason for specifying the reward convention in Theorem 2.

**Expert data and interaction data cannot substitute for each other.** Giving the learner the true dynamics in the demonstration examples leaves the sign ambiguity. Giving it the exact expert state law in the interaction examples leaves the hidden best action. In those examples the revealed outcome distributions have overlapping support for every action. If one requires two distinct actions with exactly equal kernels too, duplicate an action of each type in the demonstration construction, or give the interaction learner at least three actions. With two actions and strictly positive noise, knowledge of the preceding and following states still cannot recover the expert action without policy information.

**Action counts.** There is a gap between the linear dependence in the interaction lower bound and the cubic one in (1). The upper estimate multiplies an order $d^2$ ellipsoid budget by an order $d$ likelihood-ratio bound. No lower bound here shows either factor is necessary separately for policy cuts. The reward convention and the dependence on the number of actions are different questions.

**Access to valid starting states.** The algorithm samples only along the learner's own paths. A center deep in the horizon may receive its first visit quite late. Equation (13) charges that visit to its actual episode and limits the damage from further visits in the same episode. There is no requirement to collect a fixed number of observations before moving to later times.

## 10. Matching every one-time marginal with replay

We now prove Theorem 3. Let $d_h^E$ be the distribution of the expert's state at time $h$ and $\hat d_h$ its demonstration frequency vector. If the output marginals are $d_h$, then
$$
 |V^E-V|\le\sum_h\operatorname{osc}(r_h)\operatorname{TV}(d_h^E,d_h),
 \qquad \operatorname{osc}(r_h)=\max_s r_h(s)-\min_s r_h(s).
$$
It therefore suffices to put a uniform bound on the **largest** marginal discrepancy. This is weaker than matching the full trajectory, but it applies to all rewards in the specified class. A reward paying only once at a fixed time with values in $[0,1]$ is included. The demonstrations are used just for $\hat d_h$.

Use the family of tests indexed by $(h,U)$ for all times $h$ and subsets $U$ of states. A test tracks how much the learner under-visits $U$ at $h$. At the start of episode $k$ let
$$
 z_{h,s}=\sum_{i<k}\left[N\hat d_h(s)-N\,{\bf1}\{s_h^i=s\}\right]
$$
where $s_h^i$ is the learner's state in episode $i$. Put $u=S+\lceil\log_2(2H)\rceil$, $l=\lceil\sqrt{K/u}\rceil$ and $b=1+1/(Nl)$. Weight a test proportionally to $b^{\sum_{s\in U}z_{h,s}}$. Use its mixture as a synthetic reward in a learner update. These rewards can be computed exactly without enumerating subsets:
$$
 G_h=\prod_s(1+b^{z_{h,s}}),\qquad
 \omega_h=G_h/\sum_g G_g,\qquad
 f^k_h(s)=\omega_h\,\frac{b^{z_{h,s}}}{1+b^{z_{h,s}}}.              \tag{17}
$$
Indeed conditional on the time index, the distribution over subsets is a product of independent inclusion decisions. Thus $f^k$ is nonnegative with $\sum_h\|f^k_h\|_\infty\le1$. The environment supplies **no** rewards. The learner computes (17) from observations already made.

Write $\widehat V(f)=\sum_h\hat d_h\cdot f_h$. An expert in the exponential weighting calculation means a test. Its episode score is $\hat d_h(U)-{\bf1}\{s_h^k\in U\}\in[-1,1]$. The effective learning rate is $\eta'=N\log b\in[1/(2l),1/l]$. The standard exponential-weights inequality gives, pathwise,
$$
 \max_{h,U}\left\{\hat d_h(U)-\frac1K\sum_{k\le K}{\bf1}\{s_h^k\in U\}\right\}
 \le\frac1K\sum_{k\le K}\left\{\widehat V(f^k)-\sum_h f_h^k(s_h^k)\right\}
       +\frac{\log(H2^S)}{K\eta'}+\frac{\eta'}2 .                \tag{18}
$$
For the inequality, upper bound each increase in the log sum of weights by $\eta'$ times the mixture score plus $(\eta')^2/2$ using Hoeffding's lemma. Lower bound the final log sum by the best test's log weight. The last two terms in (18) are $O(\sqrt{u/K}+u/K)$.

We will use a learner whose policy $\pi^k$ satisfies
$$
 \sum_{k\le K}\big\{V^*(f^k)-V^{\pi^k}(f^k)\big\}
 \le \widetilde O\left(\sqrt{K H S^2 A}+H S^2 A\right)           \tag{19}
$$
with high probability, even for adaptively announced rewards such as (17). Values always use the true environment. The learner does not need the initial distribution to compute its actions.

Here is the conversion. By the finite union bound over $H2^S$ tests, with probability at least $1-\delta/8$,
$$
 \max_h\operatorname{TV}(\hat d_h,d_h^E)
 \le e_N,\qquad e_m=\sqrt{\frac{\log(16H2^S/\delta)}{2m}} .
$$
Conditional Hoeffding bounds give the corresponding $e_K$ for the learner's empirical marginals against the average of its policies' true marginals. Each policy is fixed before the episode. The average observed total synthetic reward differs from its predictable average by at most $e_K$ with another failure probability at most $\delta/8$. Both applications use the exponential moment bound for a variable in an interval of length one and iterate conditional expectations. Since $\widehat V(f^k)\le V^E(f^k)+e_N\le V^*(f^k)+e_N$, (18) and (19) give
$$
 \max_h\operatorname{TV}(d_h^E,d_h)
 \le 2e_N+2e_K+O(\sqrt{u/K}+u/K)+
    \widetilde O\left(\sqrt{H S^2 A/K}+H S^2 A/K\right).         \tag{20}
$$
Here $d_h$ denotes the marginals of the episode-level uniform mixture. This proves the asserted rates once (19) is established.

## 11. Fitted Q updates using pairs in a replay buffer

We detail a tabular implementation of (19). It uses the historical state and action sequences to obtain scalar regression targets. It does not fit transition probabilities, use a realizability assumption on a learner-provided dynamics class, or optimize over possible dynamics. It does use backward value updates over all state-action pairs. A definition of model-free learning that precludes raw replay or its reuse for new continuation values would exclude this variant. In particular the raw buffer contains enough data to construct empirical transition tables. The streaming algorithm of §§3–7 avoids that storage.

Let $G=HK$ and choose an integer
$$
 L'=\left\lceil\log_2(100 H S A K (G+1)^S/\delta)\right\rceil .
$$
At the start of each episode compute a backwards sweep. Set $V_{H+1}=0$ and at time $H$ take $V_H$ to be $f_H^k$ rounded up on the grid $\{0,1/G,\ldots,1\}$. There is no consequential action at time $H$. For $h=H-1,\ldots,1$ and a pair $s,a$, form the list $Y_i=V_{h+1}(s'_{i})$ of past successor values at this row $(h,s,a)$, in encounter order. For $n$ past visits let $m=\lfloor n/2\rfloor$. If $m=0$ take the score one. Otherwise use the scalar regression estimate and the paired estimate
$$
 \hat y=\frac1m\sum_{i=1}^m Y_{2i-1},\qquad
 \hat v=\frac1{2m}\sum_{i=1}^m (Y_{2i-1}-Y_{2i})^2 .
$$
Leave out any unmatched final entry. Assign the score
$$
 Q_h(s,a)=
 \min\left\{1,\left\lceil f_h^k(s)+\hat y+
             2\sqrt{\hat v L'/m}+8L'/m\right\rceil_G\right\},     \tag{21}
$$
where $\lceil x\rceil_G=\lceil Gx\rceil/G$. Choose a maximizing action at each state, with fixed ties, and set $V_h(s)=\max_a Q_h(s,a)$. Execute this policy for one episode and append the new data only afterwards.

For fixed grid function $V$, one can use independent row streams and take the first $2m$ successors. If $y$ and $v$ denote the true mean and variance of $V(s')$, the paired summands $(Y_{2i-1}-Y_{2i})^2/2$ have mean $v$ and are in $[0,1]$. Bernstein and (5) imply
$$
 |\hat y-y|\le\sqrt{2v L'/m}+2L'/(3m),\qquad
 |\sqrt{\hat v}-\sqrt v|\le4\sqrt{L'/m}.
$$
A union bound over rows, possible positive $m$ and the $(G+1)^S$ grid vectors costs at most $\delta/8$. Thus one may substitute the adaptively fitted continuation vectors, including at random visit counts. The two estimates within a row need not be independent of each other.

Write $w(n)=\min\{1,L'/(n\vee1)\}$. On this event the bonus in (21) covers the regression error, since $4\sqrt 2+2/3<8$. For the upper estimate substitute $\sqrt{\hat v}\le\sqrt v+4\sqrt{L'/m}$ and $L'/m\le3L'/n$ when $n\ge2$. The lower and upper comparisons at the greedy action give
$$
 \begin{aligned}
 V_h(s)&\ge y,\\
 V_h(s)-f_h^k(s)-y
     &\le 100\{\sqrt{v w(n)}+w(n)\}+1/G .                      \tag{22}
 \end{aligned}
$$
The case $w(n)=1$ follows from boundedness. Clipping at one preserves the first line because $f_h^k\ge0$ and $y\le1$. It also preserves optimism for the **true optimal** continuation since the true total synthetic reward from any stage is bounded by one. More precisely, induct from time $H$, using the lower confidence comparison for every action, to get $V_h\ge V^*_h(f^k)$ pointwise. At the last time (22) holds with rounding error alone for its second line.

## 12. Charging scalar estimation errors

In this section expectations within episode $k$ are conditional on its starting history, for the fixed policy as computed. Let $Z_h=V_h(s_h)$ and $y_h=\mathbb E[Z_{h+1}\mid s_h]$ with $Z_{H+1}=0$. The first line of (22) gives a bounded nonnegative supermartingale at the chosen actions. Thus
$$
 \begin{aligned}
 \sum_{h=1}^H\mathbb E\operatorname{Var}(Z_{h+1}\mid s_h)
   &=\sum_h\mathbb E[Z_{h+1}^2-Z_h^2+Z_h^2-y_h^2]\\
   &\le 2\sum_h\mathbb E[Z_h-y_h]\le2 .                        \tag{23}
 \end{aligned}
$$
The conditional expectations are computed for all possible fresh paths, without conditioning on future estimation success. For each history at which the fitted bounds hold, (23) is an inequality of ordinary real numbers.

Let $W_k$ be the realized sum of $w(n)$ over the visited rows through time $H-1$ in episode $k$, and $\bar W_k$ its predictable expectation. The count $n$ precedes the episode. A row has a time index, hence it occurs at most once in any episode. Summing its possible charges by visit number gives the pathwise bound
$$
 \sum_k W_k\le H S A\,L'(2+\log K).
$$
Apply the exponential argument in §6 to $W_k/H\in[0,1]$ before any conditioning on the confidence event. With failure probability at most $\delta/8$ we have
$$
 \sum_k\bar W_k\le W:=2H\{S A\,L'(2+\log K)+\log(8/\delta)\}.
$$
In a fixed episode the optimistic initial value, averaged over the initial state, dominates the optimal value. Subtract the policy's true reward and telescope the fitted values along its path. Using (22), then Cauchy–Schwarz across histories, stages and episodes with (23), we get
$$
 \sum_k[V^*(f^k)-V^{\pi^k}(f^k)]
 \le 100\sqrt{2KW}+100W+KH/G .
$$
This is (19). All five failure probabilities in §§10–12 sum to less than $\delta$. In particular there is no burn-in term of order $H^2$ in this normalized estimate.

The replay algorithm is polynomial. Each sweep can scan the stored trajectories separately at each stage. The weights in (17) use integer powers of a rational with exponents at most $KN$ in absolute value. Products, sums and ratios of the indicated numbers have polynomial bit lengths in the sample and input sizes. Scores on the grid in (21) can be compared to rationals by a sign check and squaring. The returned mixture is specified by a finite list of policies. A simultaneous fit of $H2^S$ test expectations did not require that many optimization calls.

This variant is included to separate a change in the **statistical objective** from a change in algorithmic access. The policy cuts match a path law and hence handle arbitrary bounded trajectory payoffs of a Markov expert. The replay method matches each one-time marginal. No claim of path matching follows from (20).

## 13. Relation to prior work

The existence of a polynomial model-free route in finite problems has an important precedent. [Sun, Vemula, Boots and Bagnell, Algorithm 2 and Theorem 3.3](https://arxiv.org/pdf/1905.10948v1#page=5) give FAIL, a forward adversarial procedure with no resets to intermediate states. In a finite table one can use a sufficiently rich discriminator and a policy class covering the expert. Their finite-class theorem assumes exact inclusion. Discretizing an arbitrary randomized expert requires an approximation argument. Finite-dimensional distribution matching itself is accessible by linear optimization. Their displayed performance error has a quadratic horizon factor before return normalization and they collect samples for successive layers. Our proposal uses a single stream for all layers and aims for the sharper horizon law in (1).

[Kidambi, Chang and Sun](https://arxiv.org/pdf/2102.10769v1#page=7) obtain a guarantee for MobILE using a calibrated model learner. Their [Theorem 7](https://arxiv.org/pdf/2102.10769v1#page=8) already isolates the obstacle of a bandit with a known best mean and unknown best arm. Equation (16) uses this principle in a finite-outcome policy-output experiment, distributing the information across sites. The other experiment hides preferences from the learner's own interactions. Section 7 of the paper invites alternatives for model learning and policy optimization. The precise minimax comparison here follows the catalogue's question.

[Rajaraman et al., Theorems 2 and 5](https://proceedings.neurips.cc/paper/2021/file/09dbc1177211571ef3e1ca961cc39363-Paper.pdf#page=6) give benchmarks in an action-labeled setting with recoverability or a linear expert. [Foster, Block and Misra, pp. 7–10](https://arxiv.org/pdf/2407.15007v1#page=7) use path Hellinger distance and distinguish shared from separate parameters in behavior cloning. The action sequence used by an action-labeled learner is absent here. In particular a deterministic action rule can produce noisy demonstrations at every decision.

The dense-reward variant draws on adversarial imitation and optimistic value backups. [Xu, Li, Yu and Luo](https://arxiv.org/pdf/2306.06563v1#page=1) connect adversarial imitation to reward-free exploration. [Li, Zhou and Zhang, Algorithm 1](https://arxiv.org/pdf/2510.09487v2#page=8) analyze an approach with a transition model class and second-order guarantees. [Xu et al.](https://arxiv.org/pdf/2605.01778v1#page=3) include a model-free version based on Bellman error. Our synthetic rewards in (17) can be evaluated on demonstrations containing only states. The paired scalar update in (21) is related to the Bernstein bonus and variance telescoping used in optimistic tabular RL, including [Zhang et al.](https://proceedings.mlr.press/v247/zhang24a.html). We do not claim a new general minimax regret rate. The result of interest in this variant is the simultaneous state-marginal comparison for the indicated observation and replay protocol.

We use classical [shallow-cut ellipsoid geometry](https://www.mpi-inf.mpg.de/fileadmin/inf/d1/ellipsoid-lovasz.pdf#page=36), sequential Hellinger comparison, concentration and testing. The specific construction to assess is the combination of a coordinate-width test on policies, a fresh scalar separation batch and two capped path budgets. The comparison concerns tabular dynamics. It does not claim a result for unrestricted linear function approximation or establish priority.
