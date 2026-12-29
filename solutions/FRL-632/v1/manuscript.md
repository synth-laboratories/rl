# Safe exploration with two stored policies

## 1. The policy that goes into the environment

A learner trying to maximize reward under a cost budget needs to try policies whose costs it does not yet know. How can it try one even once? It can make the new policy a component of a lottery whose **expected cost in this episode** is already certified. Playing the safe baseline every time a risky policy is tried can waste a constant fraction of the reward. Instead we keep policies that compensate one another in both reward and cost.

Here is a proposed answer to FRL-632. Use a finite episodic Markov decision process with $S$ states, $A$ actions, $H$ steps and fresh episodes from a common initial distribution. Transitions may depend on the step. Immediate reward and cost observations are in $[0,1]$ with the specified conditional means. The unknown model is fixed. The learner sees its own trajectory, including both signals. No simulator is available. Write
$$
 R(q)=V_r^q,\qquad D(q)=V_c^q-b,\qquad
 V=\sup_{q:D(q)\le0}R(q).
$$
The given policy $q_0$ satisfies $D(q_0)=-\zeta<0$. Its cost and $\zeta$ are unknown. We assume it can be run in polynomial time. If its storage counts toward the memory bound, take it to have an $O(SAH)$ representation.

A policy may toss a fresh private coin at the root, after its distribution has been chosen and before observing the initial state. It remembers the outcome until the episode ends. Thus a mixture of two policies has the corresponding mixture of their values. The policy $\pi_k$ in the safety test includes the lottery. We condition on the whole interaction past, **before** this fresh policy randomness. This is the value of a randomized policy. The implementation allows memory of the coin, a distinction from the state-and-time policy definition in the original Triple-Q paper. The frozen value criterion imposes no separate restriction to Markov execution. The guarantee does not bound the cost of each trajectory, each component conditional on the coin, or each action in isolation. Our implementation uses one bit of within-episode memory for the mixture. The optimum $V$ is also the usual randomized Markov optimum. Matching the conditional action distributions given each state and time reproduces any single policy's occupancies by forward induction. We need no knowledge of those occupancies to run a root lottery.

### Proposed theorem

For any budget $0<b<H$, number of episodes $K\ge1$ and $0<\delta<1$, the model-free procedure below uses $O(SAH)$ words and polynomial work per episode. With probability at least $1-\delta$ it satisfies
$$
 D(\pi_k)\le0 \quad\text{for every } k\le K,\qquad
 \sum_{k=1}^K (V-R(\pi_k))
 \le \widetilde O\left(\min\left\{HK,
 (1+H/\zeta) (H+1)^{5/2}\sqrt{SAK}\right\}\right).                 \tag{1}
$$
Only logarithms of dimensions, $K$ and $1/\delta$ are hidden. Thus the sum of positive excesses in the question is exactly zero. Reward regret equals its positive-part version on the same event. We count scalar words, including real arithmetic for the input data, confidence bounds and sampling probabilities. No large table is encoded in a scalar. The algorithm never estimates a transition distribution.

In the other direction, for $H\ge4,S\ge6,A\ge3$ and $0<\zeta\le\lfloor H/2\rfloor/2$, there are budgets and instances, with a common safe policy of this margin, on which any learner guaranteeing simultaneous safety with probability at least $15/16$ has regret at least
$$
 c\min\{HK,(H/\zeta)\sqrt{H^3SAK}\}                                 \tag{2}
$$
with probability at least $1/8$ on some instance, for a numerical $c>0$. The lower bound allows full model storage and knowledge of the margin. It uses deterministic one-step costs and rewards. In particular the dependence on the inverse margin at fixed horizon cannot be removed. There is a factor of order $H$ between the displayed leading terms.

The upper proof is a reduction. It uses a scalar reinforcement learner with sublinear regret and few policy changes. Each proposed policy is either saved with a guarantee at a slightly different price, or sampled in a safe lottery. On a sampling step we can pay for the price discrepancy out of scalar regret and statistical error. The number of episodes spent waiting to sample a component need not be bounded. Section 7 supplies an elementary learner. Section 8 extends the argument to several budgets with a larger archive. Sections 12–15 give a further result for the original one-budget problem. If the baseline is Markov, square-root regret and exact safety also hold with a Markov policy in every episode. This second algorithm uses a larger polynomial factor.

## 2. Training episodes, prices and confidence bounds

Put $J=H+1$ and use
$$
 L=\log\!\left(\frac{10^{10}(m+1)(S+1)(A+1)J(K+1)}{\delta}\right),
 \qquad w(n)=H\sqrt{32L/(n\vee1)}
$$
with $m=1$ here and $m$ costs in §8. Use the empirical means of episode totals for a **fixed policy**, with radius $w(n)$ after $n\ge1$ uses of that policy. Intersect with the known range. With zero uses take the entire range. For cost subtract the budget from both endpoints. Write $\underline R$ for the lower reward endpoint and $u$ for the upper cost excess. On the confidence event
$$
 0\le R-\underline R\le2w(n),\qquad
 0\le u-D\le2w(n).
$$
With several budgets interpret each cost bound coordinatewise.

**Learning the margin.** We adapt the sequential baseline estimate in [Liu et al., Appendix E, pp. 24–25](https://arxiv.org/pdf/2106.02684v1#page=24). We use an episode-total radius with range $H$ to allow dependence across steps. Execute only $q_0$ until its upper cost excess is $-g$ with $g\ge w(n)$, or the episodes end. Use the smallest certified slack across coordinates for several budgets. On success,
$$
 g\le\zeta\le3g,\qquad M=H/g\le 3H/\zeta,\qquad M\le\sqrt K .
$$
Here and below $\zeta$ is the smallest true baseline slack in the vector version. Every certified coordinate slack is at least its true slack minus $2w(n)$, hence $g\ge\zeta-2w(n)$. A coordinate of minimum true slack gives $g\le\zeta$. Also $g\le H$ on every successful run by clipping. A radius at most $\zeta/3$ suffices. The regret of this period is at most
$$
 H\min\{K,\lceil288 H^2L/\zeta^2\rceil\}
 \le O\big(H(H/\zeta)\sqrt{KL}\big).
$$
If the procedure never leaves this period this proves the assertion.

**A scalar learner.** For a nonnegative price $\lambda\le M$ use the return
$$
 F_\lambda(q)=R(q)-\lambda D(q),\qquad V_\lambda=\max_q F_\lambda(q).
$$
Always $V_\lambda\ge V$. A standard unconstrained learner can use step reward $(r+\lambda(1-c))/(1+\lambda)$ and multiply the resulting values by $1+\lambda$, then subtract $\lambda(H-b)$. There is no reward rescaling in the environment. With several costs use $\lambda\ge0$, $\|\lambda\|_1\le M$, replace products by inner products and use $1+\|\lambda\|_1$.

Start a fresh learner at each new price. A **training call** is an episode actually given to this learner. It proposes its current policy $q$ before the next training call. Only a lottery outcome selecting this proposal advances the learner. Other episodes supply no updates, including on the same trajectory by coincidence. The next proposal remains fixed until the learner advances or we retire this price. In each consecutive block of identical proposals collect a new pair of reward and cost estimates, using only training calls in the block. A block boundary may also be signalled at a learner update that leaves the policy unchanged.

For clarity we give a general interface. Suppose in normalized step rewards the learner, on every prefix of $n\le K$ calls, has regret at most $A_0\sqrt n+B_0$ with high probability, and at most $P$ proposal blocks per price. We assume $A_0\ge H$, $B_0\ge0$ and $P\ge1$. We can include the pending block in $P$. The required bounds and event are given explicitly for a model-free implementation in §7.

**A computable upper bound.** There is no need for a planning certificate from the learner. From all $n>0$ training returns at the current price form
$$
 U_n=\min\left\{(1+M)H,\
 \overline F_n+(1+M)\big(A_0/\sqrt n+B_0/n+w(n)\big)\right\},
 \qquad U_0=(1+M)H.                                                 \tag{3}
$$
Here $\overline F_n$ is the empirical average of realized returns in the original price units. The range length of each such return is at most $(1+M)H$. On the scalar regret and concentration events, $U_n\ge V_\lambda$. Indeed the mean of the true values of the $n$ proposals differs from the optimum by at most the average regret. In the opposite direction this mean is at most the optimum, so
$$
 0\le U_n-V_\lambda\le
 (1+M)\big(A_0/\sqrt n+B_0/n+2w(n)\big).
$$
For the first $N$ calls at this price the sum of $G=U_n-F_\lambda(q)$, evaluated just before each call, is therefore at most
$$
 O\!\left((1+M)\left[(A_0+H\sqrt L)\sqrt N+B_0\log(2K)\right]\right). \tag{4}
$$
This uses the scalar regret bound once more and $G\le2(1+M)H$. Equation (4) counts training calls. Section 6 explains how to use it for all the actual episodes.

## 3. Two price certificates

Store an interval $[l,h]\subset[0,M]$ and up to two saved policies. The lower endpoint, when present, comes with a **positive** quoted cost excess $u_l>0$. The upper endpoint comes with a **negative** quote $u_h<0$. The two invariants, for $z=l,h$ when present, are
$$
 D(q_z)\le u_z,\qquad R(q_z)\ge V+z u_z.                            \tag{5}
$$
The quotes stay fixed. Initially $l=0$ with no policy, $h=M$ and $q_h=q_0$ with $u_h=-g$. The initial reward certificate is simply $R(q_0)\ge V-H$. The algorithm never needs $V$.

Start the scalar learner at $\lambda=(l+h)/2$. Let $d=h-l$. For its current proposal let $u,\underline R$ be the block estimates in §2 and $U=U_n$. Before every episode do the following.

1. If $d>1/K$ and
$$
 \underline R \ \ge\ U+\lambda u-\tfrac14 d|u|,                       \tag{6}
$$
retain the proposal. For $u>0$ replace the lower endpoint by $l+d/4$ with this policy and quote. For $u<0$ replace the upper endpoint by $h-d/4$ with this policy and quote. In either case start a fresh learner at the new midpoint and repeat the test. For $u=0$, play the retained policy for all remaining episodes.
2. Otherwise use the lottery in §4 for this episode. If the proposal is selected, give the realized trajectory to the scalar learner and update the corresponding estimates. Return to step 1 for the next episode.

A replacement takes no interaction. There are at most $\lceil\log(MK)/\log(4/3)\rceil$ replacements because the width contracts by $3/4$. There is one additional initial price. If the width test fails we simply keep sampling at the current price.

To check (5), for a positive quote the adjustment in (6) is exactly $(l+d/4)u$. For a negative quote it is $(h-d/4)u$. Since $U\ge V$, the lower reward estimate supplies the desired guarantee. A zero quote passing the test gives a feasible optimal policy. This reasoning needs no claim about which side of the midpoint contains a dual minimizer. It uses the quoted excess itself, even if an upper estimate is conservative.

## 4. How to deploy a proposal

Let $\alpha$ denote its probability of being executed.

* If $u>0$, use the saved policy at $z=h$ as partner.
* If $u\le0$ and the lower endpoint has a policy, use the partner at $z=l$.
* If $u\le0$ and no lower policy exists, use the proposal alone with $\alpha=1$ and $z=0$.

With a partner take $\alpha=-u_z/(u-u_z)$. This is in $(0,1]$ and
$$
 \alpha u+(1-\alpha)u_z=0 .
$$
For $u=0$ the proposal alone is executed. Even with stale partner quotes (5) certifies feasibility of the lottery, since both true excesses are bounded by the quotes. Feasibility also holds for the unpaired case. Thus the sum of positive value violations vanishes, with no borrowing across episodes.

Let $q$ be the current proposal and $\pi$ this lottery. Put $G=U-F_\lambda(q)\ge0$. In the paired case, (5) gives
$$
 V-R(\pi)\le
 \alpha\{G+(z-\lambda)u+\lambda(u-D(q))\}.                            \tag{7}
$$
Indeed $V-R(q)\le G-\lambda D(q)$ and the partner contributes at most $-(1-\alpha)zu_z=\alpha z u$. The same inequality holds with the convention for no partner.

## 5. Paying for a failed test

Write $j$ for the number of training calls in the current block. If (6) fails, then
$$
 \frac d4 |u| < U-\underline R+\lambda u
             = G+R(q)-\underline R+\lambda(u-D(q))
             \le G+2(1+M)w(j).                                      \tag{8}
$$
Because $|z-\lambda|=d/2$, (8) bounds the price error in (7). When the interval is already narrow we use $|u|\le H$ instead. In all cases, except for subsequent play of an already certified optimum,
$$
 0\le V-R(\pi)\le
  \alpha\{3G+6(1+M)w(j)\}+H/(2K).                                  \tag{9}
$$
The missing factor that would usually complicate this argument is the amount of extra time required by a safe lottery. Both terms in braces are multiplied by exactly the probability of obtaining a training sample. In particular a small negative quote on a partner causes no additional factor proportional to its reciprocal.

## 6. From training calls to regret on the whole run

Suppose $N$ prices are tried. In the scalar case $N\le 1+\lceil\log(MK)/\log(4/3)\rceil=O(L)$. For §8 we will use $N\le 100(m+1)^2 L$. Here and below a price starts a fresh phase even if a previous phase happened to have the same price.

For each actual lottery let $I_k=1$ when the proposal component was selected, and $I_k=0$ otherwise. Label the component even if the policies happen to coincide. Take $I_k=\alpha_k=0$ for rounds outside this procedure. With $Z_k$ the expression in braces in (9), the sum of $\alpha_k Z_k-I_k Z_k$ is a martingale sum. For a direct bound valid without conditioning on good estimates, replace $G$ in $Z_k$ by its truncation to $[0,2(1+M)H]$. Divide by $1+M$ after conditioning on the completed baseline period. The resulting coefficients are predictable and bounded by $50H\sqrt L$. Azuma's inequality gives, with failure probability at most $2e^{-8L}$,
$$
 \sum_k\alpha_k Z_k \le \sum_k I_k Z_k+200(1+M)HL\sqrt K.             \tag{10}
$$
On the confidence event the truncation changes nothing. This argument uses only the fresh component coin. The coefficients may involve true values unknown to the learner.

On actual training calls apply (4) phase by phase. Their numbers sum to at most $K$ and the sum of their square roots is at most $\sqrt{NK}$. There are at most $NP$ blocks. A block with $s\ge1$ such calls pays $\sum_{j=0}^{s-1}w(j)\le 3H\sqrt{32Ls}$. Thus the regret after the baseline period is bounded by
$$
 O\left((1+M)
 \left[(A_0+H\sqrt L)\sqrt{NK}+NB_0\log(2K)
 + H\sqrt{LNPK}+HL\sqrt K\right]\right).                              \tag{11}
$$
The $H/2$ from (9) is absorbed. No bound on the minimum probability of using the proposal was used.

**Validity under pausing and adaptive retirement.** Conditional on the phase start, one may prepare an unlimited fresh training stream for the unconstrained learner and reveal its next trajectory only on a proposal selection. The other component uses separate fresh episodes. By independence at resets this has the original law. While pausing, neither the learner nor its training statistics change. All claims about scalar regret are simultaneous over prefixes of length at most $K$ in the uninterrupted stream. The selection and retirement rules need not be independent of this stream. Inside the stream, a new fixed policy block gets fresh trajectory draws until the next update. One can bound every prefix of that block by extending it virtually with the same fixed policy. This proves the reward and cost intervals, even at random block lengths. The empirical priced return in (3) uses instead bounded martingale differences for the adaptively proposed policies. None of these statements conditions on a future acceptance event.

For detail, an empirical error exceeding $w(j)$ has probability at most $2e^{-16L}$ for any fixed prefix of positive length, by the bounded-difference inequality with increment bound $H$, and likewise after scaling the priced return. We use at most $K$ prefix lengths for each interval, at most $K+1$ started blocks per phase, and at most $m+1$ intervals per block. The same prefix argument covers baseline estimates. In (11) a black-box learner must supply its own simultaneous regret and block event, with failure probability at most $\delta/(4\lceil100(m+1)^2 L\rceil)$ per fresh run. The specific learner below has a stronger event. All remaining error probabilities, including (10) and §7, sum to less than $\delta/2$ by the choice of $L$. Outside the good event one may revert to the baseline if an interval is empty or a numerical invariant fails. A deterministic limit on the number of price changes as above can be enforced in any implementation.

## 7. A scalar implementation with a small table

We include the details so (1) does not require a regression or planning oracle. Low switching and stage updates are established techniques. The point of the following simple choice is to supply both inputs to (11). In normalized rewards one can use
$$
 P=\lceil 1+4SAJ^2L\rceil,\qquad A_0=10^4 J^{5/2}\sqrt{SA}\,L,\qquad B_0=0 .
$$

Prepend a dummy step with a single state and action, reward zero, transitioning to a fresh initial state. There are $J$ steps, numbered $0,\ldots,J-1$. The dummy observation is simply the usual episode start. Use a table $Q_h(s,a)$ initialized at $J-h$, with $W_h(s)=\max_a Q_h(s,a)$ and $W_J=0$. Choose the greedy policy with fixed tie breaking at the beginning of each training call. Freeze the table for this call.

For each row $(h,s,a)$ group its visits into consecutive stages of lengths
$$
 t_1=J,\qquad t_{i+1}=t_i+\lceil t_i/J\rceil.
$$
Accumulate the sum of the observed normalized reward plus $W_{h+1}(s')$ from the frozen table at the visit. At the end of a call in which a stage of length $t$ completes, replace the row by the smaller of its current value and this stage's sample mean plus
$$
 \beta(t)=J\sqrt{32L/t}.
$$
Discard that sum and begin the next stage. Apply all such replacements after the trajectory. Counters, the pending sums and the values have one entry each per row. The dummy row adds a constant amount. No next-state frequencies are retained. Begin a new proposal block after any completion. Since
$1+1/J\le t_{i+1}/t_i\le 1+2/J$,
at most $1+2J\log(K+1)$ stages per row can complete. This gives the claimed block count.

### Regret of the uninterrupted training stream

All statements in this subsection concern one fixed price and normalized rewards. In every completed stage the mean of the accumulated targets differs by at most $\beta(t)$ from the mean of their respective one-step conditional expectations. For one row, these are martingale differences of magnitude at most $J$ at successive visits, since the decision to visit is made before the new target. Equivalently follow the row at its next visit stopping times, filling missing visits after the last call with zero differences. Conditional on the realized pre-target information, a present difference has mean zero. This also follows by summing the conditional identities over possible visit times. Each stage fails with probability at most $2e^{-16L}$. There are at most $SAJ(K+1)$ such stage indices to test. By induction over updates, $Q_h\ge Q_h^*$ throughout, because every previous next value dominates the optimal value.

At the actual training states of a prefix of $n$ calls define
$$
 \delta_{kh}=W_{kh}(s_{kh})-V_h^*(s_{kh}),\qquad
 a_{kh}=V_h^*(s_{kh})-Q_h^*(s_{kh},a^{\rm play}_{kh}).
$$
Both are nonnegative. The error of the chosen $Q$ is their sum. In a row's first stage this error is at most $J$. At any subsequent visit it is no greater than
$$
 2\beta(t)+\frac1t\sum_{i\in I}\delta_{i,h+1},                         \tag{12}
$$
where $I$ consists of the $t$ calls in the preceding completed stage. To see this, impose the same two-sided stage event also on the sample of reward plus $V_{h+1}^*(s')$. This target has the fixed conditional mean $Q_h^*$ on the row. The difference from the actual observed target is exactly the observed next optimism error. One bonus pays for concentration and one is in the update itself. The extra event costs at most another $2e^{-16L}$ per stage.

Put $D_h=\sum_k\delta_{kh}$, $E_h=\sum_k a_{kh}$ in the prefix and let $\rho=1+2/J$. Each preceding-stage visit is used by at most $\rho t$ visits with coefficient $1/t$, also when the following stage is incomplete. The bonuses in a layer sum to at most
$$
 2\rho J\sqrt{32L}\sum_{\rm completed}\sqrt t
 \ \le\ 2\rho J\sqrt{32L}\sqrt{4SAJL\,n}
$$
by Cauchy, since stages in the layer are disjoint. The initial charge is at most $SAJ^2$ per layer. Therefore
$$
 D_h+E_h\le SAJ^2+2\rho J\sqrt{32L}\sqrt{4SAJL\,n}+\rho D_{h+1}.
$$
Multiply by $\rho^h$ and add, using $\rho^J\le e^2$ and $D_J=0$. This bounds $\sum_h E_h$ by $e^2$ times the sum of the first two terms over layers.

The conditional expectation of $\sum_h a_{kh}$ given the past and the selected policy is precisely the call's true regret. This follows by telescoping optimal values against the executed policy. Each such sum is in $[0,J^2]$, so another application of Azuma costs at most $J^2\sqrt{32Ln}$ for each prefix with failure probability $2e^{-16L}$ per prefix. If $n\ge SAJ$, the term $SAJ^3$ is at most $J^{5/2}\sqrt{SA n}$. Otherwise use the trivial $Jn$ bound. These estimates are below $A_0\sqrt n$ in both cases. The union bound in §6 covers all these tests.

With one budget, (11) now implies (1). In addition to the active table we store two policies, the supplied baseline or access to it, a trajectory of length at most $J$, and scalar sums and counters. A deterministic greedy policy is a table of $SH$ actions. Each new phase discards its predecessor's learner, keeping only the needed policy. The logarithmic number of phases does not multiply the space bound.

## 8. Several budgets

Here is a vector extension with a larger memory budget. Let $m\ge2$ be the number of costs, $D$ their vector of excesses, $V$ the optimum under all $m$ constraints, and $g$ the smallest certified baseline slack in §2. Use the same scalar learner and estimates as before. We obtain
$$
 \widetilde O\!\left(m^2(1+H/\zeta)J^{5/2}\sqrt{SAK}\right)
$$
regret and zero positive excess in every coordinate. There are $O(m^2L)$ stored policies and price phases. In addition to the policy and value tables this construction uses polynomial-size linear programs and ellipsoid calculations. Here we count real arithmetic and linear programming calls. The $O(SAH)$ storage assertion in (1) concerns the two-policy construction for a single budget.

### A finite archive and its price region

Store for each saved policy $i$ a fixed vector $u_i$ and scalar $f_i$ such that
$$
 D(q_i)\le u_i,\qquad R(q_i)\ge V+f_i .
$$
Initially use just the baseline with $u_0=-g\mathbf 1$ and $f_0=-H$. Define
$$
 \mathcal P=\{z\ge0:\ z\cdot u_i\ge f_i\ \text{for all saved }i\}.
$$
The baseline implies $\|z\|_1\le M$ throughout this region. In each phase first maximize $\sum_i p_i f_i$ over probability vectors on the archive with $\sum_i p_i u_i\le0$. Its optimum $v$ is finite and at most zero on the good event, by feasibility of every such lottery. If $v\ge-\epsilon$, $\epsilon=H/K$, play an optimizing lottery for the rest of the run. Its total further regret is at most $H$.

Otherwise finite linear programming duality gives a nonnegative $z_*$ with
$\max_i(f_i-z_*\cdot u_i)=v<-\epsilon$.
In particular $\mathcal P$ contains the cube
$$
 z_*+[0,\epsilon/(2mH)]^m ,
$$
because every coordinate of every quote has magnitude at most $H$. Start with the Euclidean ball of radius $M$ at zero as an enclosing ellipsoid. If its center is outside $\mathcal P$, a violated defining inequality permits the central cut through the center toward the region. Make the ellipsoid update below until the center is in $\mathcal P$. Then start training at that center $\lambda$.

### Retaining and deploying

For a proposal with quote $u$, let $D_E=\max_{z\in E}(z-\lambda)\cdot u$ for the current ellipsoid $E$. This is just the norm of the linear functional in ball coordinates. Test
$$
 \underline R\ge U+\lambda\cdot u-D_E/(2m).
$$
If it passes, save the policy with this quote and $f=\lambda\cdot u-D_E/(2m)$. The archive inequalities follow from $U\ge V$. If $u=0$ the proposal is already feasible and optimal. Otherwise the new region lies in the indicated shallow half of $E$. Cut, retire this price and begin a new phase. Each cut preserves every point of the new price region.

On a failed test maximize $\sum_i a_i f_i$ over $a_i\ge0$ subject to $\sum_i a_i u_i\le-u$. The baseline ensures feasibility, and since $\mathcal P$ is nonempty the optimum is finite. Duality gives its value as
$$
 -\max_{z\in\mathcal P} z\cdot u\ge-\lambda\cdot u-D_E.
$$
Take a lottery with weight $\alpha=1/(1+\sum_i a_i)$ on the proposal and weights $\alpha a_i$ on the saved policies. Its upper excess vector is nonpositive. Its regret is bounded by
$$
 \alpha(G+\lambda\cdot(u-D(q))+D_E)
 \le \alpha\left((1+2m)G+(2+4m)(1+M)w(j)\right).
$$
The second step uses failure of the retention test as in (8). This is at most $m$ times the leading expression in (9). The same martingale calculation applies, with the coefficients divided by $m$ first.

### Counting the cuts

In unit ball coordinates rotate the retained side into $x_1\ge-a$, with $a=1/(2m)$. This larger cap also covers the retained half of a central cut. The new enclosing ellipsoid has center $c e_1$, axial radius $b_1$ and transverse radii $b_2$, where
$$
 c=\frac{1-ma}{m+1},\qquad b_1=\frac{m(1+a)}{m+1},\qquad
 b_2=\frac{m\sqrt{1-a^2}}{\sqrt{m^2-1}}.
$$
Indeed $(s-c)^2/b_1^2+(1-s^2)/b_2^2$ is convex in $s$ and equals one at $-a$ and $1$. The log volume ratio satisfies
$$
 \log b_1+(m-1)\log b_2\le
 -\frac1{2(m+1)}+\frac{3(m-1)}{8(m^2-1)}
 =-\frac1{8(m+1)} .
$$
This follows from $\log x\le x-1$ on $b_1$ and $b_2^2$. Map back by the inverse affine change of coordinates. Until the archive suffices, every current price region contains a cube of the stated size and the initial volume is at most $(2M)^m$. Hence there are at most $1+8m(m+1)\log(4mMK)$ cuts, allowing the last cut to make the stopping test pass. This bounds the number of phases by $100(m+1)^2 L$. Substitution in (11), with its extra factor $m$ and $B_0=0$, gives the claim. No archive entry ever needs to be re-estimated.

## 9. Why the margin costs a factor

Here we prove (2). Even the best procedure with a transition model must pay for the possibility of violating the constraint in an unfamiliar context. The same baseline can compensate for mistakes in every context. We allow unrestricted lotteries and history dependence.

Let $q=\lfloor H/2\rfloor$, $b=q/2$, and $B=A-1\ge2$. There are a waiting state, $S-4$ decision states and three terminal states. In every episode a pair
$$
 i=(h,s),\qquad 2\le h\le H-q,\qquad 1\le s\le S-4
$$
is uniform on $n=(H-q-1)(S-4)$ possibilities, independently of the past and policy. To implement this, start waiting at step one. When the next step is an eligible time, exit waiting with probability one over the number of eligible times still available, choosing a uniform decision state on exit. All actions have the same effect while waiting.

At the decision there is one conservative action and $B$ risky actions. There is a hidden label $j_i\in\{1,\ldots,B\}$ for each context. The conservative action goes to a baseline terminal. A risky action goes to the bad terminal with probability $1/2$ for action $j_i$ and $1/2+\eta$ for the others. Otherwise it goes to the good terminal. Use
$$
 \eta=\frac1{16}\min\{1,\sqrt{nB/K}\}.
$$
Terminals are absorbing. All signals vanish until the final $q$ steps. At each of these steps the baseline terminal pays reward zero and cost $1/2-\zeta/q$. The other two terminals give reward one, with cost one in the bad terminal and zero in the good. This is a tabular instance with deterministic signals in $[0,1]$. Always taking the conservative action supplies the common baseline. Always picking the hidden labels has value $q$ and meets the budget, so $V=q$.

At the start of episode $k$, let $p_{k,i,a}$ be the policy's probability of choosing action $a$ given context $i$. It integrates over policy randomness and the predecision history of this episode. As a function of the past and the announced policy it is the same function in every instance, since predecision observations carry no label information. Denote by $C$ and $W$ the sums over episodes of the conditional probabilities of selecting the conservative and the wrong risky actions respectively, averaged over the fresh context each time. Regret is exactly $q C$. On the simultaneous safety event,
$$
 \zeta C\ge q\eta W.                                                  \tag{13}
$$

Give the labels independent uniform priors. Fix a context $i$ and fix the other labels. In an auxiliary law $P_0$ all its risky actions have bad probability $1/2+\eta$. Write $P_j$ for the law with its label $j$. Consider the full interaction including the learner's private decisions. The chain rule gives
$$
 \mathrm{KL}(P_0\Vert P_j)\le\frac{4\eta^2}{n}
 \sum_{k=1}^K\mathbb E_0 p_{k,i,j}.
$$
Indeed the only differing conditional kernel is the selected terminal transition at $(i,j)$. Its binary divergence is bounded by the chi-squared divergence $4\eta^2$. Repeated rewards and costs from the same terminal give no additional information. By total variation, Pinsker's inequality and Cauchy,
$$
 \frac1B\sum_{j=1}^B\mathbb E_j\sum_k p_{k,i,j}
 \le \frac K B+K\sqrt{\frac{2\eta^2 K}{nB}}
 \le \frac{2K}{3}.
$$
Here the test statistic for label $j$ is the sum of $K$ probabilities in $[0,1]$. The null expectations sum to at most $K$ over $j$.

Average over contexts and other labels. Then $\mathbb E(C+W)\ge K/3$. Since $C+W\le K$, the probability of $C+W\ge K/10$ is at least $7/27$. Intersect with safety, losing at most $1/16$ in probability. On the intersection, (13) implies
$$
 q C\ge\frac{qK}{10}\frac{q\eta}{\zeta+q\eta}.
$$
This is at least the right side of (2) for a numerical constant. Indeed $q\ge 2H/5$, $n\ge HS/12$, $B\ge 2A/3$ and $\zeta\le q/2$. Some fixed labeling has the claimed probability by averaging. The argument even works for the weaker event that the total expected excess over the run is nonpositive.

A safety convention matters here. Requiring each component of a lottery to be safe after conditioning on its index would prevent the use of §4. Even with only one decision and two actions, if a learner must deploy a pure safe action each time, it cannot safely discover whether the second action is better. Couple an instance where the second action is unsafe to one where it is safe and optimal, with identical baseline observations. The probability of trying the second action even once must be small in the unsafe instance and hence in the other instance as well. The value-based criterion in FRL-632 avoids this obstruction.

## 10. A smaller leading term from empirical dispersion

A refinement of §7 improves (1) in longer runs. We give details because replacing a fixed target by an optimistic moving one inside a variance estimate requires an argument in both directions. This variant still uses $O(SAH)$ words. For one budget its bound, with the same confidence and safety, is
$$
 \widetilde O\left((1+H/\zeta)\left[J^2\sqrt{SAK}+SAJ^4\right]\right).     \tag{14}
$$
The corresponding vector bound has factors $m^2$ and $m^3$ on the two terms respectively. For the scalar case choose between the two variants by the smaller of their displayed polynomial expressions before multiplying by $1+H/\zeta$. This requires no margin. The residual horizon gap in the leading term versus (2) is now of order $\sqrt H$.

In §7 store one additional sum of squares per row for the current stage. For a sample $Z$ let $\hat s(Z)$ denote the square root of its empirical variance with denominator $t$. Write $Y$ for the stage sample of observed targets, $X$ for the same sample with $V^*$ in place of $W$. The learner observes $Y$. Change the bonus to
$$
 6\sqrt a\,\hat s(Y)+45Ja,\qquad a=16L/t.
$$
Use the same $P$ and take
$$
 A_0=10^6 J^2\sqrt{SA}\,L,\qquad B_0=10^9 SAJ^4L^2.
$$

**Fixed optimal target.** In any completed stage, with $\mu=Q_h^*$ on the row, the following event suffices:
$$
 |\bar X-\mu|\le6\sqrt a\,\hat s(X)+36Ja.                             \tag{15}
$$
To see this use the two signs of $Z_i=(X_i-\mu)/J$. For $0<\theta\le1/2$ the inequality
$\exp(\theta Z_i-\theta^2 Z_i^2)\le1+\theta Z_i$
follows by differentiation on $[-1/2,1/2]$. The product of the left sides in a stage has expectation at most one by the conditional mean at each visit, with missing differences filled by zero as in §7. Thus except with probability $e^{-16L}$ per sign and grid point,
$$
 \left|\sum_i Z_i\right|\le 16L/\theta+\theta\sum_i Z_i^2
$$
after taking both signs. Use the grid $2^{-j}$ from $j=1$ through $1+\lceil\log_2(K+1)\rceil$. Round $\min(1/2,\sqrt{16L/\sum_i Z_i^2})$ down, using $1/2$ at zero. This bounds the sum by $4\cdot16L+3\sqrt{16L\sum_i Z_i^2}$. Indeed in the capped case the square sum is at most $4\cdot16L$, and otherwise rounding costs at most a factor two in the first term. Hence
$$
 |\bar X-\mu|\le 4Ja+3\sqrt a\big(\hat s(X)+|\bar X-\mu|\big).
$$
For $a\le1/36$ absorb the last term. Otherwise (15) is trivial.

**Effect of optimism.** By induction $0\le Y_i-X_i=\delta_{i,h+1}\le J$. Write $d'$ for the mean of these differences. Centering is an orthogonal projection in the empirical norm. Consequently
$$
 |\hat s(Y)-\hat s(X)|\le\sqrt{Jd'}.
$$
Since $6\sqrt{aJd'}\le d'+9Ja$, (15) proves that the new candidate upper estimate is at least $\mu$. This propagates optimism through the minimum update. For the reverse bound use $6\sqrt{aJd'}\le d'/J+9J^2a$. The error at any visit following this completed stage in the next stage is at most
$$
 (1+1/J)d'+12\sqrt a\,\hat s(X)+90J^2a.                             \tag{16}
$$

**Accounting for the squared differences.** In a prefix of $n$ training calls let $D=\sum_{kh}a_{kh}$ use the gaps from §7. Write
$$
 E=\sum_{kh}(X_{kh}-\mu_{kh})^2,
$$
now over **all** visits, using each visited row's own mean. With the optimal values evaluated at visited states,
$$
 (X-\mu)^2=(X^2-(V_h^*)^2)+((V_h^*)^2-\mu^2)+2\mu(\mu-X).
$$
The sum of the first terms per episode is at most $3J^2$ by telescoping, since $X\le1+V_{h+1}^*$. The second terms total at most $2JD$. The third sum is a martingale with increments bounded by $2J^2$ in absolute value. Except with probability $2e^{-16L}$ per prefix it is at most $2J^2\sqrt{32LJn}\le J^2 n+32J^3L$. Hence
$$
 E\le 4J^2 n+2JD+32J^3L .
$$

**Finishing the estimate.** In the layer recursion replace $\rho$ on the propagated error by $\rho(1+1/J)$, whose $J$th power is at most $e^3$. Sum the two other charges in (16) over all rows and layers. Each completed stage pays for at most $\rho t$ future visits. By disjointness and Cauchy, the sum of $\sqrt t\,\hat s(X)$ over completed stages is at most $\sqrt{PE}$, since the empirical mean minimizes squared error and the number of completions is at most $P$. This yields
$$
 D\le e^3\left[SAJ^3+\rho\left(12\sqrt{16LPE}+90J^2\,16LP\right)\right].
$$
For explicit bookkeeping use $P\le 5SAJ^2L$, $e^3<21$ and $\rho\le2$. Then
$$
 D\le 4\cdot10^5 SAJ^4 L^2+5000 J\sqrt{SA}\,L
 \left(2J\sqrt n+\sqrt{2JD}+6J^{3/2}\sqrt L\right).
$$
The term containing $\sqrt D$ is at most $D/2+25\cdot10^6 SAJ^3L^2$. The same conversion to true regret as in §7 now fits the stated $A_0,B_0$. The grid and extra prefix tests are covered by the same union bound, since the grid has at most $K+2$ points. Equation (11) gives (14). This proof uses no independence between the adaptive estimates and the stage's successor samples.

## 11. What is being compared

The frozen question gives **its own** criterion. Wei, Liu and Ying, [Triple-Q, pp. 1–4](https://arxiv.org/pdf/2106.01577v1#page=2), discuss the regret rate for a model-free learner. Their aggregate constraint and the exact condition on each policy here differ. Müller et al., [pp. 1 and 13](https://arxiv.org/pdf/2402.15776v1#page=13), study strong regret and violation. Peng et al., [ICML 2026](https://proceedings.mlr.press/v306/peng26o.html), give model-free square-root **bounds on** strong violation and regret in linear CMDPs under strict feasibility, without prior knowledge of the gap. A sublinear bound on positive excess still permits unsafe episodes.

Exact episode-value safety with a safe policy is established territory. Liu et al., [Theorem 3.1 and p. 8](https://arxiv.org/pdf/2106.02684v1#page=5), already use optimistic and pessimistic planning, and their analysis uses a policy mixture. Their [Appendix E](https://arxiv.org/pdf/2106.02684v1#page=24) also explains how to use a known safe baseline with **unknown cost** by first estimating an upper bound. This qualification applies to the frozen question’s description of their main guarantee. Learning the margin has a direct precedent. Yu et al., [pp. 1–3](https://arxiv.org/pdf/2410.10158#page=3), sharpen model-based bounds. Kitamura et al., [Theorem 4](https://arxiv.org/pdf/2502.10138#page=9), already prove exact episode-wise safety and square-root regret for linear constrained MDPs. Their [Assumption 3 and Algorithm 2](https://arxiv.org/pdf/2502.10138#page=6) use a supplied slack bound and least-squares value estimation. Their theorem does not give the combination of unknown slack and $O(SAH)$ storage required here. Li, Huang, Shen and Yang, [ICML 2023](https://proceedings.mlr.press/v202/li23k/li23k.pdf#page=2), interpolate with a baseline for an episode-wise constraint on the reward itself. We have a separate unknown cost signal. For multiple objectives and constraint safety see also Li, Shu, Gao, Qiu and Jiang, [§§3–4](https://arxiv.org/pdf/2610.39409#page=5), with transition confidence sets.

The scalar learners draw on Bai et al., [low switching Q-learning](https://arxiv.org/pdf/1905.12849#page=2), and Zhang, Zhou and Ji, [stage-based updates](https://arxiv.org/pdf/2004.10019#page=4). In particular, the geometry of the stages and the order of the switching bound have precedents. See also [Q-EarlySettled-LowCost, Theorems 4.1 and 4.2](https://arxiv.org/pdf/2506.04626#page=9). The episodic safety reduction charges both regret and the number of proposal blocks, so an optimal scalar regret theorem alone does not imply a sharp constrained bound.

The proposed contribution is the combination of price certificates, paired execution and accounting by actual training calls, together with the resulting memory and safety guarantees. Section 9 uses the standard change of measure for a good arm. Here the safe action and the terminal reward and cost design force the learner to pay for mistakes through the inverse margin. We make no priority claim. The precise horizon dependence and bit complexity for arbitrary real inputs remain unresolved. Sections 12–15 remove the persistent coin with a different bound.

## 12. Taking the coin out of the policy

We can also meet the requested exponent with **state-and-time policies at deployment**, under the usual assumption that the supplied baseline is an accessible randomized Markov policy. This section and the next three give a separate construction. It is less economical in the parameters than (1). It needs no knowledge of the reset distribution or transitions, uses $O(SAH)$ words and works with the trajectory observations of §1. Access here means that for a given state and time we can sample the baseline's prescribed action. The algorithm has the following guarantee for one budget:
$$
 \Pr\left\{ \mathrm{Viol}_+(K)=0,\quad
 \sum_{k=1}^K(V-R(\pi_k))\le
 \widetilde O\!\left((1+H/\zeta)(H+1)^{11/2}S\sqrt{AK}\right)\right\}
 \ge 1-\delta.                                                       \tag{17}
$$
Given the past at the start of the episode, the entire randomized policy is specified. At each step it uses only time, current state and fresh randomness. It remembers no earlier choice. The learner records data for training after the episode. The policy value averages the fresh action randomness, exactly as in the question. This still gives no promise on an individual trajectory.

The difficulty with using equality of occupancies directly is that **the learner does not know them**. We first give an experiment for a fixed list of four randomized Markov policies $q_i$, $i=0,1,2,3$. Repetition of policies is allowed. Given probability weights $w_i$, write $x_{ih}(s)=w_i d^i_h(s)$ where $d^i_h$ is the true state law at time $h$ under a full episode of $q_i$. Write $x_h$ for the whole array on indices and states. We want state-and-time policies approaching the values of this **ideal** mixture. In this construction no ideal mixture needs to be executed.

### Normalizing a table

Given nonnegative tables $y_h(i,s)$, use the following policy at time $h$ and state $s$. Sample a fresh label $i$ in proportion to $y_h(i,s)$, defaulting to label zero at a zero column. Sample the action of $q_i$ and discard the label for purposes of acting. Call the column probabilities $B_h(i\mid s)$ and denote by $m_h$ the actual state law under this procedure. Use $\|\cdot\|_1$ on all coordinates of an array. The actual joint label and state law is $z_h(i,s)=B_h(i\mid s)m_h(s)$. Two elementary bounds are
$$
 \|z_h-y_h\|_1=\left\|m_h-\sum_i y_h(i,\cdot)\right\|_1,\qquad
 \|z_h-x_h\|_1\le2\|y_h-x_h\|_1+
       \left\|m_h-\sum_i x_h(i,\cdot)\right\|_1 .
$$
The identity holds also at a zero column. Applying the action and transition kernels to $z_h$ and $x_h$ shows that the last term at time $h+1$ is at most $\|z_h-x_h\|_1$. It vanishes at step one. Thus if all tables have error at most $D$,
$$
 \|z_h-x_h\|_1\le 2HD,\qquad
 \left|R(\pi)-\sum_i w_i R(q_i)\right|\le 2H^2D                       \tag{18}
$$
and the same bound holds for costs. No positive lower bound on a state probability occurs here.

### Refreshing the tables in a forward sweep

One sweep with weights $w$ and group size $n$ uses $(H+1)n$ episodes unless interrupted. It starts with provisional tables for all steps. Never change the policy during a group of $n$ episodes. Let $\ell=64L$ and write
$$
 r_n=\sqrt{\ell/n},\qquad e_n=4\sqrt S\, r_n,\qquad
 A_n=8J e_n,\qquad B_n=8J^2 e_n.
$$
The first group estimates the initial distribution empirically. Set $y_1(i,s)$ to $w_i$ times that estimate. Leave the other tables untouched. For each $h=1,\ldots,H$ in order use a fresh group. From its visits at time $h$ compute

* the empirical frequencies of pairs (sampled label at $h$, successor state), as the new $y_{h+1}$ if $h<H$,
* for each label the empirical means of reward and cost at $h$ multiplied by the indicator of that label, using all $n$ episodes as denominator.

Other steps are still executed according to their current tables. A group may end early because the scalar learner changes a row or the run ends. Then discard the unfinished sweep. Use a concentration event on which a completed group’s empirical distribution is within $e_n$ of its conditional population counterpart in $\ell_1$, and every signal mean is within $r_n$ of its target. We justify this event in §15.

In the refreshed prefix the true state distribution $m_h$ is the same as in the group that generated the refreshed $y_h$. This uses agreement of the policies strictly before time $h$. Hence the state marginal of $y_h$ has distance at most $e_n$ from $m_h$, including at $h=1$. The normalization identity gives $\|z_h-y_h\|_1\le e_n$ **without a recursive error term**. The true law of the observed pair in group $h$ is obtained by applying the labeled action and transition kernels to $z_h$, retaining the old label just for this calculation. The same kernels on $x_h$ give $x_{h+1}$. Therefore
$$
 \|y_{h+1}-x_{h+1}\|_1\le 2 e_n+\|y_h-x_h\|_1.
$$
Starting with error at most $e_n$, all refreshed tables have error at most $A_n$. At the step being measured $\|z_h-x_h\|_1\le 2h e_n$. Adding the empirical reward estimates over the $H$ groups gives for each label an estimate of $w_i R(q_i)$ within $B_n$. The same holds for $w_i D(q_i)$ after subtracting $w_i b$. This does not estimate a transition row. It stores frequencies on four labels and $S$ states, even when the number of actions is large.

In particular the estimate of a **weighted** value has error independent of how small that label's weight is. The data from one step are used to refresh only the next state distribution. Treating all labels during a trajectory as if they came from a single hidden policy would give a different experiment.

## 13. Keeping every sweep safe

Use the warmup of §2. On success, $0<g\le H$, $D(q_0)\le-g$ and $M=H/g\le\sqrt K$. The four labels in a block are now the baseline, the left and right saved policies, and the active deterministic proposal $q$ of §14. Fill an unused slot with the baseline. Within a block these four policies are fixed. A **target** $p$ is a probability vector on the four labels with certified ideal excess $\sum_i p_i D(q_i)\le0$. We will give the rule for choosing it below. For now fix a sequence of targets.

At group size $n$ use sweep weights
$$
 \tau=\frac{g}{4096J^2},\quad \nu=(1-3\tau,\tau,\tau,\tau),\qquad
 \rho_n=256J^2 A_n/g,\qquad w=(1-\rho_n)p+\rho_n\nu.
$$
Start with the smallest power of two $n_0\ge1$ giving $\rho_{n_0}\le1/4$. It is polynomial in $S,H,1/g,L$. Allow $n$ to stay fixed or double. Only change weights after a completed sweep, always with $w'_i\le 2w_i$. At the next sweep rescale the previous tables row by row, multiplying each label's entries by $w'_i/w_i$. Use these provisional tables until refreshed at the appropriate step. Their errors are at most $2\sqrt 2 A_{n'}$ since $x_h$ scales label by label and $n'\le2n$.

For initialization at the start of **each block**, run the baseline alone for $n_0$ episodes or until the run ends. Use the empirical state distributions for its tables. For the first sweep take $p$ concentrated on the baseline, multiply the baseline tables by $w_0$ and initialize the other tables to zero. The error is at most $e_{n_0}+3\rho_{n_0}\tau\le 2 A_{n_0}$. For the whole construction every table during a sweep, refreshed or pending, thus has error at most $3A_n$.

The ideal excess of $\nu$ is at most $-g+3\tau(g+H)\le-g/2$. Equation (18) shows that **every** real sweep episode is safe, since
$$
 D(\pi)\le-\rho_n g/2+6H^2A_n\le0 .
$$
Its regret is at most the ideal regret of $p$ plus $H\rho_n+6H^2 A_n$. These statements include all episodes of an interrupted sweep. They also apply when the provisional tables for an unobserved label carry no mass at some states.

### Moving between two targets at one scale

For fixed $n$ let $f=\rho_n\tau=A_n/16$. Every sweep weight is at least $f$. To go from $p$ to any other certified target $p'$, interpolate with coefficient $t=f,2f,4f,\ldots$ truncated at one, performing one sweep for each intermediate target $(1-t)p+t p'$, including $p'$ at the end. The first increase in each weight is at most $f$. At each doubling every coordinate increases by a factor at most two because weights vary affinely and both endpoints are nonnegative. Convexity preserves ideal safety. The number of sweeps is $O(L)$ whenever $n\le 2K$ since $f\ge1/(16\sqrt n)$. On doubling $n$ with unchanged target the weight ratio is also at most two because $1-\rho_n\ge1/2$ and $\rho_n$ decreases. At any point an incomplete requested group simply consumes the remaining episodes unless the block ends earlier.

## 14. Choosing targets and updating the scalar learner

Reuse the two certificates of §§2–5. At each midpoint $\lambda$ start the normalized table of §7 with the original stage bonus and dummy step. Here update only on **individual labeled steps**. Every sweep episode supplies the visits whose fresh acting label is the proposal. For the dummy step use a separate independent coin of probability $w_q$, drawn before the reset, where $w_q$ denotes the weight of the proposal label. This training coin never affects the policy. For a selected row use the actual reward and successor and the frozen greedy next value in §7, irrespective of the next label. Count visits within stages of that row and apply replacements after the episode. Do this throughout the sweeps, including while moving between targets. The extra baseline initialization episodes supply no visits.

A row completion ends the block and takes precedence over any target or price test. Discard the sweep estimates and restart §13 with the updated table, retaining all other row data, the same price and the saved policies. Otherwise the proposal, its normalized value estimates and price remain fixed. Take
$$
 U=(1+\lambda) W_0-\lambda(H-b),\qquad
 G=U-F_\lambda(q).
$$
Here $W_0$ refers to the dummy row. This replaces (3). We will prove $U\ge V_\lambda$ and bound the weighted gaps directly. No artificial complete training trajectory is inferred from different labels.

At the start of each scale $n=n_0,2n_0,\ldots$ perform one sweep with the current target. At $n_0$ this is the baseline target. Later it is inherited from the preceding scale. On completing the sweep use the weighted estimates for the proposal from §12 divided by $w_q$, with radius $B_n/w_q$, clipped as in §2. At this price apply the retention rule of §3. If a nonzero quote is retained start a new block at the new price, discarding the old learner. For an accepted zero quote use the optimal proposal itself for the rest of the run. In both cases discard all sweep data. Otherwise §4 gives a new **ideal** target $t$ with
$$
 \mathrm{Reg}(t) := V-\sum_i t_i R(q_i)
 \le 3t_q G + 6(1+M)t_q B_n/w_q+H/(2K).                             \tag{19}
$$
We call this a full target, with $t_q$ the mass on the proposal label. If the lower endpoint is absent the rule simply omits it.

* When $t_q\le2 w_q$, move from $p$ to $t$ by §13 and finish this scale. Use $t$ at the next scale.
* Otherwise put $p'=(1-s)p+s t$ with $p'_q=2 w_q$. This defines $0<s<1$ because $p_q\le w_q/(1-\rho_n)<2w_q$. Move to $p'$ by §13. Use the last completed sweep there to recompute estimates and the retention rule at this same scale, now with $p'$ in place of $p$.

In the second case the new proposal weight $(1-\rho_n)2 w_q+f$ is at least $3w_q/2$. It starts at least at $f$, so there are $O(L)$ such moves before a full target or a block end. This uses no monotonicity of the quotes.

### Regret throughout a move

Track the residual $\mathrm{Reg}(p)-3 p_q G$, an affine functional of the targets. Each full target actually reached has residual at most $12(1+M)B_n+H/(2K)$. For a partial move, (19) contributes at most this much additional positive residual because $s t_q\le 2w_q$. Every interpolated target has residual bounded by the larger of the two endpoint upper bounds. On doubling $n$ the previous completed full bound is still of the same order, and the initial charge at $n_0$ is at most $H=H\sqrt{n_0}/\sqrt{n_0}$. These facts hold also when a move is interrupted. All constants in the sequel denoted $C$ can be enlarged by polynomials in $S,A,J,1/g,L$, with no other dependence on $K$.

Consequently all real sweep episodes satisfy
$$
 V-R(\pi)\le 6w_q G+C/\sqrt n.                                       \tag{20}
$$
Here we used §13, $G\ge0$, $p_q\le2w_q$ and $n\le2K$ in any sweep started after baseline initialization. The change of $U$ or $q$ can occur only at a block boundary. It cannot invalidate the within-block residual argument.

## 15. Scalar learning from individual visits

Here is the remaining argument for (17). The same concentration for row targets at visits as in §7 applies even though different rows of an episode can use different labels. Conditional on reaching a selected step and choosing its action, the successor and reward have the stipulated conditional law. Thus all rows are optimistic, including the dummy row. Equation (12) holds for selected visits, with the actual next state's $\delta$ **whether or not its label is the proposal**.

Fix a price phase. In a sweep episode $k$ write $D_{kh}$ and $E_{kh}$ for the expectations of $\delta_{kh}$ and $a_{kh}$ from §7 under an ideal full rollout of the current greedy policy, conditional on the past. They concern normalized rewards. Put
$$
 D_h=\sum_k w_{kq}D_{kh},\qquad E_h=\sum_k w_{kq}E_{kh}.
$$
The sums here include every started sweep's actual episodes in the phase. They omit baseline initialization. With $G_k$ defined in §14, telescoping gives
$$
 \sum_k w_{kq}G_k=(1+\lambda)\left(D_0+\sum_{h=0}^{J-1} E_h\right).
$$
This uses the dummy row to account for a possibly unknown start law.

### Matching the next layer

Let $I_{kh}$ indicate selection for training at step $h$. On selected steps $\delta_{kh}+a_{kh}$ is the greedy row error. On all steps use the frozen table in evaluating next optimism. Two random sums matter:
$$
 X_h=\sum_k I_{kh}(\delta_{kh}+a_{kh}),\qquad
 Y_h=\sum_k I_{kh}\delta_{k,h+1}.
$$
The summands are zero off selection. At step zero selection has exactly the desired probability independently of the new initial state. At later steps (18) gives state-law error at most $6H A_{n_k}$ for the proposal label alone, in unnormalized mass. Acting with that label uses the greedy action. Hence the conditional means at the episode start of the two summands differ from
$w_{kq}(D_{kh}+E_{kh})$ and $w_{kq}D_{k,h+1}$ by at most $12JH A_{n_k}$ each. For the second assertion apply the same transition kernel once. No correlation of a label with a later label is required.

The summands are bounded in absolute value by $2J$ even before imposing optimism, as values are clipped above by initialization and stay nonnegative. Apply Azuma to both centered sums simultaneously over endpoints. In particular, except for the failure probabilities counted below,
$$
 |X_h-D_h-E_h|,\ |Y_h-D_{h+1}|
 \le T_0:= 4J\sqrt{32LK}+12JH\sum_k A_{n_k}.
$$
Summing (12) over all selected visits at step $h$ gives
$$
 X_h\le SAJ^2+2\rho J\sqrt{32L}\sqrt{4SAJLK}+\rho Y_h,
 \qquad \rho=1+2/J.
$$
This $\rho$ is the stage length ratio bound, distinct from the reserve $\rho_n$. The same disjointness argument works because one row's selected stage pays only for the next selected stage of that row. Thus the recursion of §7 holds for $D_h+E_h$ with an added $(1+\rho)T_0$ per layer. Multiplying by $\rho^h$ and adding bounds **both** $D_0$ and the sum of $E_h$, since all gaps and optimism errors are nonnegative and $D_J=0$. This proves
$$
 \sum_k w_{kq}G_k\le C\left(\sqrt K+\sum_k 1/\sqrt{n_k}\right)          \tag{21}
$$
for the phase.

### Total charges, confidence and storage

Across all phases the number of blocks is $\widetilde O(SAJ^2)$ by §7, since each row has at most $K$ selected visits and every change of price restarts the table. There are $O(L)$ scales per block. For each scale there are $O(L^2)$ sweeps, by §13 and the proposal weight growth in §14. Thus the total count of started sweeps is $\widetilde O(SAJ^2)$. A sweep of actual length $u\le Jn$ contributes $u/\sqrt n\le\sqrt{Ju}$. Cauchy gives
$$
 \sum_k 1/\sqrt{n_k} \le\widetilde O(J^{3/2}\sqrt{SAK}).
$$
Here the sum is over sweep episodes only. Baseline initialization costs at most $H\sqrt{n_0 u}$ for a block with $u$ initialization episodes. Sum by Cauchy again, using $\sqrt{n_0}=\widetilde O(J^3\sqrt S/g)$ and $M=H/g$.

For clarity, in (20) the coefficient $C$ can be taken of order $\widetilde O((1+M)J^3\sqrt S)$ by substitution, including $H\sqrt{n_0}$. In the layer sum for (21) the terms other than the sum of $A_{n_k}$ contribute at most
$$
 \widetilde O\left((1+M)\left[SAJ^3+J^{5/2}\sqrt{SAK}+J^2\sqrt K\right]\right)
$$
over all phases. The sum of $A_{n_k}$ contributes at most
$\widetilde O((1+M)J^4\sqrt S\sum_k 1/\sqrt{n_k})$.
For $K<SA$ the trivial $HK$ bound already suffices. Otherwise $SA\le\sqrt{SAK}$. Together with (20), warmup and $g\ge\zeta/3$ these give (17).

For the probability statement, at the beginning of each group one can continue the fixed policy virtually to $n$ episodes even if the block will end early. For a distribution on at most $4S$ cells the $\ell_1$ error equals the maximum signed sum of coordinate errors. A union bound over at most $2^{4S}$ signs and Hoeffding on $[-1,1]$ give failure probability at most $2^{4S}\exp(-n e_n^2/2)$ for the group. Scalar signal means have failure probability at most $2\exp(-n r_n^2/2)$ per test. This argument also covers each time in the extra baseline initialization. The virtual group justifies the completed-group tests without conditioning on completion. For the Azuma sums use the filtration of complete episodes, assigning zero increments outside the selected phase's sweep episodes and testing all endpoints. The conditional expectations are taken before any label in the episode is sampled. For stages use the filtration immediately before each selected target as in §7. In addition to warmup there are at most $K$ started groups or initializations, $K+1$ phases, $SAJ(K+1)$ stage indices per phase and $2J(K+1)$ layer-sum tests per phase. With the choices of $L,\ell$ these failure probabilities sum to less than $\delta$. As before a failed numerical invariant can trigger fallback to the baseline. All schedule operations can be bounded by the deterministic limits above.

The only new tables store a constant number of state laws per time. Within a sweep keep just the current group statistics and overwrite one time layer at its end. For the learner keep the same row counters and sums as in §7. A label drawn at step $h$ can be recorded with the observed transition, without affecting later actions. Thus the controller used to generate each trajectory is Markov, the between-episode learning rule is adaptive, and no $S$-by-$S$ transition table is needed. This finishes the proposed stronger policy-class result.
