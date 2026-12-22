# The cost of a slow duplicate test in nested UCB

**No.** With three hidden arm types the algorithm in [FRL-319](../../../questions/FRL-319/v1/) can have expected regret growing faster than every fixed power $n^p$ with $p<1$. The same phenomenon occurs for each larger fixed number of types. The variances of the inferior types predict which stationary instances exhibit this behavior. A change to the choice of arm after an inconclusive test restores logarithmic regret.

## 1. The experiment and the results

An experimenter can request fresh arms indefinitely. Each has an independent type in $\{1,\ldots,K\}$ with probabilities $\alpha_i>0$. There are $K\ge3$ types with means $1\ge\mu_1>\cdots>\mu_K\ge0$. Given the types, observations are independent, lie in $[0,1]$ and have the mean of their type. The laws may vary by arm and pull. Fresh arms and future observations obey these assumptions conditional on the past. Only $K$ is known. Throughout, the instance is fixed while the number $n$ of observations grows. Logs are natural.

We study [Kalvit and Zeevi, Algorithm 4](https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=18). In each epoch draw $K$ new arms and sample each once. For each unordered pair $a<b$ draw a single independent standard normal $Z_{ab}$, independent also of types and observations. Retain it for the whole epoch. After $s$ completed local pulls, let $N_a(s)$ be the count of arm $a$, $m=\min_a N_a(s)$, and $X_{aj}$ its potential reward on pull $j$ of that arm. Write

$$
 Y_{ab}(m)=Z_{ab}+\sum_{j=1}^m(X_{aj}-X_{bj}),
 \qquad b(m)=4\sqrt{m\log m}.
$$

If some $|Y_{ab}(m)|<b(m)$, discard the group and start a new epoch. Otherwise sample an arm with largest index

$$
 \widehat\mu_{a,N_a(s)}+\sqrt{\frac{2\log s}{N_a(s)}},
$$

where $\widehat\mu_{a,k}$ is the mean of its first $k$ observations. Fix initialization and tie orders. The next pull has local index $s+1$, so the logarithm has precisely the clock in the source. The stored minimum starts at one and increases at most once per pull. A reset costs no pull.

Write $R_n$ for $n\mu_1$ minus expected total reward. Equivalently it is the expectation of the sum of gaps $\mu_1-\mu_{i}$ for the types chosen. The next observation has its prescribed conditional mean given the choice, types and past. This equality lets us lower-bound the sum of gaps on an event involving future observations without treating the observed rewards as conditionally unbiased on that event.

**Theorem 1.** For every fixed instance, as $n$ tends to infinity,

$$
 R_n \le n\exp\{-2(\log\log n)^2+O_I(\log\log n)\}.
 \tag{1}
$$

Suppose now each type $i$ has its own fixed reward law $\nu_i$ across all arms and pulls. Set $v=2\max_{2\le i\le K}\operatorname{Var}(\nu_i)$. If $v=0$, then $R_n=\Theta_I(\log n)$. For $v>0$,

$$
 \lim_{n\to\infty}\frac{\log(n/R_n)}{(\log\log n)^2}=\frac1v.
 \tag{2}
$$

Thus the coefficient two in (1) is attained for each $K$ by making the last type a fair coin and giving the other types distinct deterministic rewards above $1/2$. An arbitrarily small fixed positive variance of a single inferior type suffices for regret to grow faster than every sublinear power. Noise confined to the best type has a different effect. All asymptotic thresholds can depend on the instance. In particular (2) gives no estimate of the time needed to see the effect of a tiny variance.

**Theorem 2.** Keep the same discard test. After passing it, use the ordinary index only when every pair also satisfies

$$
 |Y_{ab}(m)|\ge4\sqrt{m\log s}.
 \tag{3}
$$

Otherwise sample a least-sampled arm. This horizon-free modification has $R_n=\Theta_I(\log n)$ in the full model of the first paragraph.

Section 2 gives a separate finite argument that suffices to disprove the proposed logarithmic bound. The [Lean certificate](lean/Solution.lean) covers that argument through a first-epoch lower bound. Theorems 1 and 2 are written results. The [prior-work review](review/literature.md) discusses the earlier sublinear bound, the original example and other ways of obtaining a logarithmic rate.

## 2. A finite obstruction

Use three equally likely types. Their rewards are $1$, $3/4$, and a fair bit multiplied by $1/4$, respectively. Suppose the first group in label order has types $(2,3,3)$, an event of probability $1/27$. The best available reward in that group is $3/4$. Every pull costs at least $1/4$ even in realized loss against reward one.

Fix an integer $j\ge1$ and let $n=2^{32j}$. Consider the ordinary UCB continuation on these tapes, ignoring the test. Whenever a low arm is selected after initialization its index must be at least $3/4$. Its empirical mean is at most $1/4$, so its previous count is at most $8\log n\le256j$. Neither low arm can pass $257j$ pulls. We only need both bit streams through that many positions.

Divide each stream into $j$ blocks of length 257. Within each block require precisely 128 ones among the first 256 bits of each stream. Require the final bits of the two streams to be one and zero in label order. For each single block in one stream the probability is at least $2^{-10}$, since

$$
 2^{256}\le257\binom{256}{128}.
$$

The joint event therefore has probability at least $2^{-20j}$. Every complete block raises the difference of the two low arms’ cumulative rewards by $1/4$. In a partial block it can dip by at most $256/4$. At every prefix $m\le257j$ the difference is at least $m/1028-65$. Each high versus low difference is at least $m/2$.

For $m\ge1$, $\log m\le m/(17\cdot10^6)+31$ by the tangent bound for the logarithm. Squaring the two nonnegative sides then gives

$$
 b(m)\le m/1028+10^6.
$$

Require all three offsets to exceed $1{,}000{,}065$. Their probability is $p^3$ for a fixed $p=\Pr(G>1{,}000{,}065)>0$ with $G$ standard normal. Every pair now passes at every possible minimum count. Up to a first failure the actual run agrees with its uninterrupted continuation, so no such failure can occur before $n$. By independence and nonnegative loss elsewhere,

$$
 R_{2^{32j}}\ge\frac{p^3}{108}\,2^{12j}.
 \tag{4}
$$

Even giving reward one on all pulls after the first reset preserves this bound. Its tiny constant serves only to refute an asymptotic guarantee. It would be misleading to use (4) to predict observed regret at ordinary budgets. We next derive the asymptotic law using the probability of an entire sequence of successful tests.

## 3. Counts, index decisions and restarts

The following facts apply to both algorithms. Condition on the history at the start of an epoch, then on its group of types. Pre-generate independent reward sequences, including observations of arms that may later be dropped. The following bounds on paths and fixed prefixes avoid conditioning on future survival.

**Minimum count.** On any path reaching $t$ local pulls, for all sufficiently large $t$ depending only on $K$,

$$
 \min_a N_a(t)\ge (\log t)/16.
 \tag{5}
$$

Otherwise, throughout the decision clocks $\lceil t/2\rceil\le s<t$, some arm has count below $(\log t)/16$. Its index is at least four since $\log s\ge(\log t)/2$. Each ordinary index choice must then have previous count at most $2\log t/9$, as the sample mean is at most one. A forced minimum-count choice also meets this count bound. Each arm can supply at most $1+\lfloor 2\log t/9\rfloor$ such choices, too few in total.

**Ordinary choices.** When a group contains a best type, fix one such label. Write $d=\min_{i\ne j}|\mu_i-\mu_j|>0$. An inferior arm chosen by the index at local clock $s\le n$ with previous count exceeding $8\log n/d^2$ requires at least one of two deviations. Either its empirical mean exceeds its true mean by more than its own bonus, or the chosen reference best arm falls short of its mean by more than its bonus. Indeed without either deviation the inferior index is strictly below $\mu_1$ and the reference index is at least $\mu_1$. At any fixed prefix length up to $s$ the one-sided probability is at most $s^{-4}$ by Hoeffding. A union over the possible prefix lengths and both arms gives $2s^{-3}$ for each inferior arm. Adding the small-count selections and initialization shows that the expected cost of ordinary actions is $O_I(1+\log n)$, even when there are intervening forced actions or a reset.

**A group that lasts.** At the beginning of each epoch the probability of drawing each type exactly once is $K!\prod_i\alpha_i>0$. On any such group orient the pairs so the mean differences are positive, reversing the sign of their offsets if necessary. For a single difference $D$ of two independent unit-interval rewards, the two separate Hoeffding bounds give

$$
 \mathbb E\exp(\lambda(D-\mathbb ED))\le\exp(\lambda^2/4).
 \tag{6}
$$

Fix $m_*$ large enough that $b(m)\le dm/2$ for all $m\ge m_*$ and $\binom K2\sum_{m\ge m_*}e^{-d^2m/4}\le1/2$. By (6) and a union bound, with probability at least one half all oriented reward differences summed to $m$ are at least $dm/2$ at all such counts. For earlier counts every sum is at least $-m$. If all oriented offsets exceed $m_*+b(m_*)$, every discard test passes on this event. Forcing or ordinary sampling makes no difference to this implication.

The probability of drawing a distinct group and keeping it forever is therefore at least some $q_I>0$ at each fresh start, uniformly in the past. Consequently the probability of starting epoch $r$ at all is at most $(1-q_I)^{r-1}$ by successive conditioning. Given an upper bound $H(n)$ for expected cost in an epoch up to $n$ pulls, conditional only on its start and past history, the total is at most $H(n)/q_I$. No conditioning on the future fate of the epoch is needed.

Conversely the event just constructed for the first epoch has probability at least $q_I$. On it (5) requires logarithmically many pulls of each inferior arm. Both procedures thus have expected regret at least a positive instance-dependent constant times $\log n$.

## 4. Survival requires an entire path

We return to the original policy. The only remaining groups lack type one. Select a pair of duplicate types as a deterministic function of the group labels and types. Such a pair exists because $K$ arms share at most $K-1$ types. Let $Z$ denote its offset, $D_j$ its successive reward differences, $Y_m=Z+\sum_{j\le m}D_j$ and $\tau$ the number of pulls in the epoch before discard, possibly infinite. For $\tau\ge t$ the group must have passed the checks before local pull $t$. Since the common minimum starts at one and rises in steps of at most one, (5) shows that for large $t$ the pair must satisfy

$$
 |Y_m|\ge b(m)\quad (2\le m\le M),\qquad
 M=\lfloor\log(t-1)/16\rfloor.
$$

The test after pull $t$ is unnecessary. The sign on these counts is fixed because $|D_j|\le1$ and $b(2)>1$. We bound the positive path. The negative path follows by reversing signs.

Put $u_j=b(j)-b(j-1)$ for $j\ge2$. These numbers are positive and decreasing, since for $x>1$,

$$
 b'(x)=\frac{2(\log x+1)}{\sqrt{x\log x}},
 \qquad b''(x)=-\frac{(\log x)^2+1}{(x\log x)^{3/2}}.
$$

For $j\ge3$, the derivative at the two ends of $[j-1,j]$ brackets $u_j$. As the squared derivative is decreasing, the difference between the corresponding upper and lower sums stays bounded. Therefore

$$
 E_M=\sum_{j=2}^M u_j^2
 =\int_2^M\frac4x\left(\log x+2+\frac1{\log x}\right)dx+O(1)
 =2(\log M)^2+O(\log M).
 \tag{7}
$$

The same bounds imply $\sum_{j\ge2}u_j^3<\infty$.

Consider the weighted sum

$$
 W=u_2Y_2+\sum_{j=3}^M u_jD_j
   =u_M Y_M+\sum_{j=2}^{M-1}(u_j-u_{j+1})Y_j.
$$

The last coefficients are nonnegative. Replacing every $Y_j$ by its lower boundary $b(j)$ and summing by parts back gives $W\ge E_M$, using $u_2=b(2)$. This inequality is where all intermediate tests enter.

In the full model, (6), independence and the Gaussian moment formula yield $\log\mathbb E e^{2W}\le E_M+3u_2^2$. Here the Gaussian contributes $2u_2^2$ and the two initial differences together contribute one extra $u_2^2$ beyond the sum in (7). Markov's inequality bounds the probability of the positive path by $\exp(-E_M+3u_2^2)$.

In the stationary model with $v>0$, each $D_j$ has variance at most $v$. Its log moment generating function $\psi$ satisfies $\psi(\lambda)\le v\lambda^2/2+O_I(|\lambda|^3)$ on the compact range $|\lambda|\le u_2/v$, by boundedness and centering. Applying this to the independent increments of $W$ at parameter $1/v$ gives

$$
 \log\mathbb E e^{W/v}\le E_M/(2v)+O_I(1).
$$

The initial terms and the sum of cubic errors are bounded uniformly in $M$. The positive path costs at most $\exp(-E_M/(2v)+O_I(1))$. The same bounds hold for the negative path. Thus with $A=2$ in general and $A=1/v$ in the stationary positive-variance case,

$$
 \Pr(\tau\ge t\mid\text{types and prior history})
 \le \exp\{-A(\log\log t)^2+O_I(\log\log t)\}.
$$

When $v=0$ the difference of duplicate inferior rewards is identically zero. Then the probability is at most $\Pr(|Z|\ge b(M))\le 2e^{-8M\log M}$, summable in $t$.

Each pull costs at most one. Sum the lifetime probabilities through $n$ to bound the expected cost of this epoch. For $t\le\sqrt n$ use one. Otherwise $\log\log t=\log\log n+O(1)$ uniformly, giving an upper bound of

$$
 \sqrt n+1+n\exp\{-A(\log\log n)^2+O_I(\log\log n)\}
$$

when $A$ is finite. The geometric summation in Section 3 absorbs the other epochs, including the logarithmic cost when a best arm is present. The square root and logarithm are negligible on this scale. This proves (1), the lower limit bound on $\log(n/R_n)$ in (2), and both bounds for $v=0$.

## 5. A matching path in every noisy instance

Assume fixed laws by type and $v>0$. Give the first group one copy of each inferior type and a second copy of a type of largest inferior variance. Take the labels in descending order of mean. This particular assignment has probability bounded below by a positive constant independent of $n$. It contains at least two distinct means. The duplicated type may even be the best within this group.

As before, let $D_i$ be the reward difference of the duplicate pair in label order. Its variance is exactly $v$. Fix $0<\varepsilon<1$ and put $M=\lceil C\log n\rceil$ for $C>32/d^2$. We construct an event on which the group lasts all $n$ pulls. Let $m_0\ge2$ be a sufficiently large constant and suppose $M>m_0$. Require the following.

- For every arm all prefix averages from $m_0$ through $n$ lie within $d/4$ of their means.
- The duplicate pair satisfies $Y_m\ge b(m)$ at every count $1\le m\le M$.
- Every pair offset exceeds a fixed $B$ larger than $m_0+(1+\varepsilon)b(m_0)$ and $\sup_{m\ge1}(b(m)-dm/2)$. The supremum is finite.

All unequal pairs now pass through $M$. Below $m_0$ the offset covers the largest possible deficit, and thereafter their cumulative reward differences are at least $dm/2$.

An arm of the lowest local mean cannot be selected again once it reaches $M$ observations. Its index would be strictly below its mean plus $d/2$. An arm of highest local mean with at least $m_0$ observations has index at least its own mean minus $d/4$. With fewer observations its bonus alone exceeds one for all sufficiently large $n$, since $s\ge M$ at such a decision. Hence the lowest arm never passes $M$. This caps the common minimum even if the two duplicates are themselves sampled much more often. A first discard before $n$ is impossible.

**Probability of the path.** Write $P$ for the conditional law of the rewards in this group. Use a new law $Q$ only for counting paths. Change the duplicate pair at the indices $m_0<i\le M$ by independent likelihood factors

$$
 \exp(\theta_iD_i-\psi(\theta_i)),\qquad
 \theta_i=(1+\varepsilon)u_i/v,\qquad
 \psi(z)=\log\mathbb E_P e^{zD_i}.
$$

The likelihood is strictly positive and factors between the two rewards of each pair. The other observations retain their laws. This construction permits continuous distributions, atoms and mixtures.

Since $\psi'(z)=vz+O(z^2)$ near zero and $u_i\downarrow0$, take $m_0$ large enough that $\mathbb E_Q D_i\ge(1+\varepsilon/2)u_i$ on the changed indices. By continuity each individual tilted reward mean is within $d/8$ of its original mean. The first requirement fails with $Q$-probability at most $2K\sum_{k\ge m_0}\exp(-kd^2/32)$ by Hoeffding, which can be made below $1/8$.

Put $S_m=\sum_{i=m_0+1}^m(D_i-\mathbb E_QD_i)$. On the offset event, the initial deficit of at most $m_0$ and the sum of the new drifts give

$$
 Y_m \ge (1+\varepsilon/2)b(m)+S_m,\qquad m_0<m\le M.
$$

For $L=2^h m_0$, $h\ge0$, let $z=\varepsilon b(L)/2$. A violation somewhere in $[L,2L]$ up to $M$ requires $S_m<-z$. By (6) the process $\exp\{-\lambda S_m-(m-m_0)\lambda^2/4\}$ is a nonnegative supermartingale starting at one. Stopping at the first violation or the end of the interval truncated at $M$ gives an upper probability bound $\exp(-\lambda z+L\lambda^2/2)$. With $\lambda=z/L$ this is $L^{-2\varepsilon^2}$. Summing over $h$ makes the failure probability below $1/8$ by increasing $m_0$. All smaller counts pass by the offset choice. Thus a reward event $F$ of $Q$-probability at least $3/4$ suffices whenever the offset condition holds independently.

**Returning to the actual reward law.** The log likelihood $\Lambda=\log(dQ/dP)$ has

$$
 \begin{aligned}
 \mathbb E_Q\Lambda
 &=\sum_{i=m_0+1}^M(\theta_i\psi'(\theta_i)-\psi(\theta_i))\\
 &=\frac{(1+\varepsilon)^2}{2v}E_M+O_{I,\varepsilon}(1),\\
 \operatorname{Var}_Q\Lambda
 &=\sum_{i=m_0+1}^M\theta_i^2\psi''(\theta_i)=O_{I,\varepsilon}(E_M).
 \end{aligned}
$$

These follow by independence, Taylor expansion through second order and summability of $u_i^3$. For any $\eta>0$, Chebyshev gives $Q(\Lambda>\mathbb E_Q\Lambda+\eta(\log M)^2)=o(1)$. Intersecting the complementary event with $F$ leaves probability at least one half for sufficiently large $n$. Therefore

$$
 P(F)\ge \tfrac12\exp(-\mathbb E_Q\Lambda-\eta(\log M)^2).
$$

The assigned types and Gaussian offsets have fixed positive probabilities. All $n$ actions in the retained group cost at least $\mu_1-\mu_2$ in gaps. Multiplication by these factors and use of (7) and $\log M=\log\log n+O_I(1)$ give

$$
 \limsup_{n\to\infty}
 \frac{\log(n/R_n)}{(\log\log n)^2}
 \le (1+\varepsilon)^2/v+\eta.
$$

Let $\varepsilon$ and $\eta$ decrease to zero. The underlying instance was the same throughout. This proves (2).

## 6. A second test for choosing the next arm

Recall the modification (3). The original threshold with $\log m$ still decides whether to discard. Only the higher threshold with $\log s$ decides whether to trust the index. We prove Theorem 2 by counting the two kinds of decisions separately.

**Groups with a duplicate.** Choose one duplicate pair using only the group types. For every fixed $m$ its statistic has moment generating function bounded by $\exp((m+2)\lambda^2/4)$ by (6) and the common Gaussian offset for that pair. For $s\ge1$,

$$
 \Pr\big(|Y_m|\ge4\sqrt{m\log s}\big)
 \le 2s^{-16m/(m+2)}\le2s^{-16/3}.
$$

An ordinary step at clock $s$ requires this event for some $m\le s$. Summing $2s^{-13/3}$ over $s$ bounds the expected total number of ordinary steps by a constant. This union over fixed lengths allows the count to depend on the data.

At any minimum $m$, at most $K$ forced pulls are possible. Each removes a label from the set currently at that minimum, and counts never decrease. Such pulls require survival of the original test at $m$. The same probability estimate with $s=m$ bounds their expected total by $2K\sum_{m\ge1}m^{-16/3}$. Including initialization, the expected lifetime of any duplicate group is finite.

**Groups with all types distinct.** Section 3 bounds the expected cost of index steps by $O_I(1+\log n)$. Forced steps with $m<64\log n/d^2$ cost at most $K\lceil64\log n/d^2\rceil$. At a larger $m$, a forced step before pull $n$ requires some oriented statistic to fall below $4\sqrt{m\log n}\le dm/2$. Its mean is at least $dm$. At fixed $m$ the centered moment bound above gives probability at most $\exp(-d^2m^2/(4(m+2)))\le\exp(-d^2m/12)$ per pair. Multiply by $\binom K2$ and $K$ possible forced pulls per minimum, then sum over $m$. The expected additional cost is bounded independently of $n$.

The geometric argument and the logarithmic lower bound of Section 3 complete the proof.

## 7. What the distinction predicts

Take uniform type probabilities and distinct means $(1,3/4,1/2)$. With deterministic rewards the original rule has logarithmic regret. Give the last type rewards $1/2-h$ and $1/2+h$ with equal probabilities, for $0<h\le1/2$. The same means and gaps now give coefficient $1/(2h^2)$ in (2). The modified policy keeps its logarithmic order. Altering a single reward variance while keeping all means fixed thus distinguishes the algorithms.

The claim concerns expected regret, which can depend on very rare long epochs. It gives no convergence rate for a sample median or a finite collection of training runs. The model also assumes independent arms, fresh draws with fixed proportions, observed rewards for the selected arm and known type count. Learning the type count or a shared representation would add a separate inference problem.
