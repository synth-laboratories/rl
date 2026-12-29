# Heavy-tailed bandits across moment orders and scales

## 1. Which regret frontier?

Consider $K\ge2$ independent stochastic arms, a horizon $T$, real rewards and expected pseudo-regret
\[
 R=\mathbb E\sum_{s=1}^T\Delta_{I_s},\qquad
 \Delta_i=\mu_*-\mu_i,\qquad \mu_*=\max_i\mu_i.
\]
Each pull uses a fresh draw. Write $p=1+e$, $0<e\le1$, $t=e/p$ and $U=u^{1/p}\ge1$. The moment assumption is $\mathbb E|X_i|^p\le U^p$ for every arm. No information about $e$ or $U$ is supplied. A number denoted by $C$ or $c$ may change from one occurrence to the next. The finite-time bounds use absolute constants, even as $e$ tends to zero.

[Genalti and Metelli, COLT 2025, p. 2](https://raw.githubusercontent.com/mlresearch/v291/main/assets/genalti25a/genalti25a.pdf#page=2) ask for the rate and an algorithm under joint ignorance. **The main polynomial tradeoff is already known.** [Their subsequent paper, Theorems 4–10](https://arxiv.org/pdf/2607.29460#page=4), gives the unknown-scale frontier up to logarithms, a tradeoff between orders, a fixed-instance analysis and the failure of uniform sublinearity. We use their normalization and rare-event idea. The questions here are whether one can remove all logarithms with constants uniform in the order, what happens on every initial interval of scales and how either requirement affects an individual instance.

For a fixed policy, define its profile at scale cap $B\in[1,\infty]$ by
\[
 F_e(B)=\sup_{1\le U\le B}\;\sup_{\nu:\,\max_i\mathbb E_\nu|X_i|^{1+e}\le U^{1+e}}\frac{R(\nu)}{U}.
\]
The cap is a way of scoring a policy. It need never be provided to the policy. The floor at one is the one in the catalogue. The uncapped profile also has a scale-equivariant solution for all $U>0$ in §7.

Assume $X=T/K\ge1$. For $1\le m\le X$ set
\[
 Q_e(B,m)= K m + T\min\{m^{-t}, (B/m)^e\}
\]
with the first branch used at infinity. All choices of $m$ below are design choices. For instance $m=\lfloor X^{2/3}\rfloor$ gives a single rule specified by $K,T$ alone.

**Theorem 1 (simultaneous profile).** For each $m$ there is one policy with $F_e(B)\le C Q_e(B,m)$ simultaneously for every $e,B$. Conversely, **for each policy and cap** there is one $m$, independent of $e$, for which $F_e(B)\ge c Q_e(B,m)$ simultaneously for every $e$. The lower-bound choice of $m$ can depend on the cap. Thus at each cap separately the displayed family describes all achievable upper profiles up to universal factors. No claim is made that arbitrary choices of $m$ at different caps are jointly achievable. For $T<K$ the answer is $\Theta(T)$ for all coordinates.

**Theorem 2 (cost on fixed instances).** Take $m=\lfloor X^q\rfloor$ for any fixed $1/2\le q<1$. A version of the upper policy achieves, on each fixed instance with some finite moment of order above one,
\[
 \limsup_{T\to\infty} R/m\le C\sum_{\Delta_i>0}(1+\Delta_i).
\]
For every policy with the simultaneous upper bound of Theorem 1 at this $m$ and all caps, each such instance satisfies the reverse bound for the liminf with a positive constant that may depend on $q$, the order available on the instance and the upper-bound constant. In particular the constant need not depend on the positive gaps or moment sizes. If one requires the upper guarantee only at infinity, the matching fixed-instance cost is instead proportional to $\sum_i\Delta_i$. This distinction is caused by the scale requirement. The learner sees no lower bound on a gap or moment order.

The proofs use an elimination tournament, a separate index for its winner and one comparison at a later sample size. All statements concern expected regret. The last comparison is needed only for the fixed-instance refinement.

## 2. A lower bound from one family of deterministic histories

Let $N_i$ be the total number of pulls of arm $i$. If an arm's law is changed by replacing a draw with a special reward independently with probability $z$, couple both runs up to the first replacement. Given a full path on the old instance, the chance of no replacement along it is $(1-z)^{N_i}$. If arm $i$ is now best with gap at least $a$ to all others, regret on the new law is at least
\[
 a\,\mathbb E[(T-N_i)(1-z)^{N_i}]
 \ \ge\ a(T-\mathbb E N_i-Tz\mathbb E N_i).                 \tag{1}
\]
The counts on the right are from the old instance. This follows by using the same random seed, old reward tapes and independent replacement coins. Conditional on all old randomness the no-replacement paths agree even for adaptive policies.

On the all-zero history pick an arm with expected count at most $T/K$. Use $z=\min(1,1/(4X))$, special reward $z^{-1/p}$ and $a=z^t$. This has unit moment and (1) gives at least $Tz^t/4$. It proves the short-horizon assertion by the trivial upper bound $2UT$, and gives $F_e(B)\ge cK$ for $X\ge1$.

On the deterministic instance $(a,0,\ldots,0)$, let $S(a)$ denote the expected total count of arms other than the first. Use
\[
 m=\min\left\{X,\ \max\left\{1,\sup_{0<a\le B}
              \frac{a S(a)}{(K-1)\max(1,a)}\right\}\right\}.
\]
Each such instance is eligible at root $\max(1,a)$. Together with the zero-history argument this yields $F_e(B)\ge cKm$ for every order. If $m=X$ we are done.

Fix a finite $U\in[1,B]$, and put
\[
 A=U m^{-t},\qquad D=U^p m^{-e}=A^p,\qquad h=\min(A,D).
\]
Take $a=h/64\le U$. Some arm other than the first has $\mathbb E N_i\le m/\min(1,a)$. If $m/\min(1,a)>T/4$, then $T h/U\le 256m$ for $a\le1$, and $T h/U\le4m$ for $a>1$. Otherwise take $z=\min(1,a)/(8m)$ and special reward $2a/z$. Its mean is $2a$, its moment root is $2a z^{-t}$. For $a\ge1$ this is at most $2\sqrt8\,U/64$. For $a<1$ it is at most $2\sqrt8\,U/64^{1-t}$ since $a\le D/64$. Both fit the cap. Equation (1) now gives at least $aT/2$. Taking the supremum over $U$ proves the lower half of Theorem 1. This proof needs no optimizer in the supremum defining $m$.

## 3. A simple-regret tournament uniform in the moment order

In the upper bounds take integer $m$. Rounding down changes the rates by at most a factor of two. A raw mean $Y_b$ of $b$ independent samples obeys
\[
 \mathbb E|Y_b-\mu|^p\le 2^p U^p b^{-e}.                   \tag{2}
\]
Indeed Jensen allows subtraction of an independent copy in place of the mean. Symmetrize each difference with an independent random sign. The $p$-moment over signs is at most the second moment to power $p/2$, bounded by the sum of the absolute $p$-powers of the differences. Taking expectations proves (2).

For an odd number $k$ of independent blocks let the estimate be the median of their means. With single-block error probability at most $v$, the median tail is at most $2^k v^{(k+1)/2}$ by enumerating majorities. Thus among $J$ candidates, using $k\ge 8\log_2(2J)$, the expected maximum absolute error is at most $C U b^{-t}$. For clarity, at threshold $32 y U b^{-t}$, $y\ge1$, the individual failure probability from (2) and Jensen is at most $1/(16 y)$. The maximum has tail at most $J2^{-k} y^{-k/2}$. Integrating gives the claim. Selecting the largest estimate loses at most twice the maximum error. The arguments also hold conditionally with fresh independent samples given all contestants.

Pad to $N=2^s$, the smallest power of two at least $K$, by copying some arms once. Copies use separate fresh draws. For $r=1,2,4,\ldots$ through the first power at least $s$, skip $r$ if $r^2>m$. Run one tournament per retained $r$. Start with all $N$ leaves. At level $\ell=0,1,\ldots$ group the current contestants in order in groups of $2^r$ or, if fewer remain, one final group. The number of contestants before this level is $N\,2^{-r\ell}$. In each group keep just the arm with largest estimate, breaking ties by a fixed order. Use $16r+1$ fresh blocks per contestant of length
\[
 b_\ell=\left\lfloor (m/r^2)(3/2)^{r\ell}\right\rfloor.
\]
Stop with one winner. Compare the $J$ tournament winners once by the same rule with block length $m$ and the least odd number of blocks at least $8\log_2(2J)$. Call the chosen arm $w$.

At a level the cost is at most $17Nm(3/4)^{r\ell}/r$. Summing levels and then powers of two costs at most $136Nm$. Also $J\le s$, $s^2\le2N$ and the final comparison uses at most $10J^2m$ draws. Total cost is at most $400Km$.

**Claim.** $\mathbb E\Delta_w\le C A$. In the analysis only, take the first power $r\ge1/t$ capped at the largest scheduled power. Then $r\le2/t$. If skipped, $m^t\le (2/t)^{2t}\le4$, so every arm suffices. Otherwise follow an optimal leaf and its successive representatives. At each level charge the difference between the old representative's true mean and that of its group's winner. Its conditional expectation is bounded above by $C U b_\ell^{-t}$. Only one group at this level enters the telescoping sum. Either this is a one-level tournament or $rt\ge1$. As $b_\ell$ is at least half its unrounded value, the sum is at most
\[
 C A r^{2t}\sum_{\ell}(3/2)^{-rt\ell}\le C A.
\]
The final comparison adds at most $C A$. The grid of arities avoids the divergent constant in summing a binary tournament's error estimates as $t\downarrow0$.

On a fixed instance as $m\to\infty$, the expected gap of each node winner tends to the smallest gap in its subtree by (2) and the finite tree. This is bounded in the limit by the average gap of its leaves. At each level the subtrees partition the padded leaves in equal sizes. The same cost sum therefore gives tournament regret at most $C m\sum_i\Delta_i+o(m)$, since a leaf occurs at most twice. Sampling the final nominees adds $o(m)$ for fixed $K$.

## 4. An index with two kinds of estimates

If $T\le 1024Km$, play uniformly. This meets both upper bounds. Otherwise run the tournament. For now protect $w$ alone. Section 6 may add a second protected arm and a test.

For each arm maintain five independent streams, initially $m$ draws each, fresh after nomination. At a decision time for an arm the length per stream is $n=m2^j$. Compute the following statistics on its own samples.

* $P_n$ is the median of the five raw stream means.
* $C_n$ is the median of the five stream means after clipping each observation to $[-m,m]$.
* $H_n$ is a median of the $5n/m$ raw block means obtained by cutting each stream into blocks of length $m$. Take the lower middle order statistic for an even count.

Use the index
\[
 I(n)=m/n+
 \begin{cases}
 P_n &\text{on protected arms},\\
 \min(C_n,H_n+1)&\text{on the others}.
 \end{cases}                                               \tag{3}
\]
Choose a largest index among the eligible arms, with fixed ties. Draw $5n$ more times there to double all five streams, truncating the last batch at the horizon. Unused statistics in (3) need never be computed. The constant one is in reward units and uses the floor $U\ge1$. Rewards and means themselves have no supplied upper bound.

The following estimates are over the independent full tapes, whether or not an arm is sampled that often. For a reference arm with mean $\mu$, write $Z=\sup_{n}(\mu-I(n))_+$ over this dyadic schedule.

**Raw estimates.** For any integer $b\ge1$,
\[
 \mathbb E\sup_{n\ge b}|P_n-\mu|\le C U b^{-t}.              \tag{4}
\]
Here the supremum may include all integers. On one stream the successive means, read backwards from any finite endpoint, form a martingale for the fields generated by the partial sum at the current length and the individual later observations. This follows by exchangeability. For the absolute centered means the maximal inequality bounds the crossing probability at $x$ by $\mathbb E|Y_b-\mu|/x$. Indeed, summing over first crossings in backwards time bounds $x$ times that probability by the terminal absolute expectation. Pass to increasing endpoints. A median crossing needs crossings on three independent streams. Integrating $\min(1,10(2U b^{-t}/x)^3)$ proves (4).

If $D\ge1$, (4) with $b=m$ suffices for any protected reference, giving $\mathbb E Z\le C A$. Suppose next that $D\le1$. For $n\ge m/D$ use (4) from $\lceil m/D\rceil$, obtaining $C U(m/D)^{-t}=C D$. For earlier $n$, (2) gives
\[
 \Pr(|P_n-\mu|>x)\le C (D(m/n)^e x^{-p})^3.
\]
Integrate from $m/n$ upwards to bound $\mathbb E(\mu-P_n-m/n)_+$ by $C D^3(n/m)^2$. The sum over $n<m/D$ is $O(D)$. This proves $\mathbb E Z\le C D$ for a protected reference.

**Other estimates for $D\le1$.** Clipping has absolute bias at most $D$ and second moment at most $mD$, by comparing with $|X_i|^p$ on either side of the clipping threshold. With $\bar\mu$ the clipped expectation,
\[
 \Pr(|C_n-\bar\mu|>x)\le C(mD/(n x^2))^3.                  \tag{5}
\]
Integrating (5) above $m/n$ gives the same $C D^3(n/m)^2$ for early draws. For $n\ge m/D$, even the sum of the expected absolute errors around $\bar\mu$ is $O(D)$ by the geometric sequence of standard deviations. Pay the bias just once outside the supremum.

For $k=5n/m$, (2) and the majority argument give
\[
 \Pr(|H_n-\mu|>x)\le (16 D/x^p)^{k/2}.                     \tag{6}
\]
To see this also for even $k$, at least $k/2$ bad blocks are necessary and $2^p\le4$. In the integral for $\mathbb E(\sup_n|H_n-\mu|-1)_+$ the interval from $1$ to $\max(1,64D)$ contributes at most $64D$. Above this, sum (6) over the dyadic schedule, bounding it by $C(16D/x)^{5/2}$ since $x\ge1$. Its integral is at most $CD$. Combining the two terms of the minimum in (3) now gives
\[
 \mathbb E Z\le C D\qquad(D\le1)
\]
for **any** reference. No union over the arms is needed.

## 5. Regret accounting

Use a true best arm as reference for $D\le1$ and $w$ for $D>1$. The latter has expected gap at most $C A$. Without the test, whenever an arm $i$ with current stream length $n$ is chosen, it has
\[
 \Delta_i \le Y+I_i(n)-\mu_i,\qquad
 Y=\Delta_{\rm ref}+Z_{\rm ref},\qquad \mathbb E Y\le Ch.    \tag{7}
\]
The estimate follows by conditioning on the nominations before drawing index samples. With the test we will only enlarge $Y$ while preserving its bound.

The initialization and tournament cost at most $C KmU$ as $|\mu_i|\le U$. Charge plays with $\Delta_i\le 2Y$ or $\Delta_i\le c_0 h$ directly, at expected total cost $CTh$, where $c_0$ is a sufficiently large absolute constant, say $1024$. For each arm all batches starting with $n\Delta_i\le4m$ together cost at most $40m$ in regret by the dyadic schedule. In every remaining batch the estimated mean in (3), excluding $m/n$, must exceed $\mu_i+\Delta_i/4$.

For $D>1$ an unprotected arm must have $H_n-\mu_i>\Delta_i/8$, since $\Delta_i>c_0 A$ and $A>1$. By (6) this has probability at most $2^{-5n/m}$. Even charging the entire $5n$ batch and using $\Delta_i\le2U$ costs at most $CmU$ per arm after summing. The arm $w$ itself can always be charged to $T\Delta_w$. For a second protected arm use (4) at $m$ to pay at most $CTA$ for its remaining overestimates, since $\Delta_i\le 4|P_n-\mu_i|$ on these batches.

For $D\le1$ an unprotected arm must have $C_n-\bar\mu_i>\Delta_i/8$. Hence the remaining expected contribution for this arm is bounded by
\[
 C\sum_{n\Delta_i>4m} n\Delta_i
      \left(\frac{mD}{n\Delta_i^2}\right)^3\le C m.
\]
Indeed the summand is at most $Cm(D/\Delta_i)^3(m/(n\Delta_i))^2$. For each protected arm charge the errors when $n<m/D$ by
\[
 C\sum_{n<m/D} n U n^{-t}\le C U(m/D)^{1-t}=Cm
\]
using (2). At later times use (4) once, for cost at most $CTD$. There are at most two protected arms. The argument bounds events on full tapes without conditioning on being selected.

Consequently
\[
 R\le C(KmU+T h).                                          \tag{8}
\]
Dividing by $U$ and taking suprema proves the upper half of Theorem 1.

## 6. Refinement for a fixed instance

The next test keeps (8). It prevents an unlucky early sequence from selecting a bad arm for most of the horizon on a fixed instance. Put $L$ equal to the least odd integer at least $16\log_2(2T)$. Use the refinement only if
\[
 m\ge L,\qquad T\ge 1024 K m L^6.                          \tag{9}
\]
Otherwise keep the preceding algorithm. For fixed $K$ and $q$ as in Theorem 2 the test is eventually used.

Before initializing the indices, select $v$ by a separate comparison of all arms with $L$ fresh blocks per arm of length $\lfloor m/L\rfloor$. Then $\mathbb E\Delta_v\le C A L^t$ by §3. Take $mL^2$ further draws from $v$ and compute $J_v$ as the median of $L$ block means of length $mL$. Protect both $w$ and $v$ in (3), using one copy if they agree. Never remove $v$. For any other arm $i$, **including $w$**, when its stream length first reaches or exceeds $mL^2$, compute $J_i$ in the same way using the first $mL^2$ observations of its first index stream. Before it may be drawn again remove it permanently if
\[
 J_v-J_i>1/L.
\]
No index draws are needed for this test beyond those already made. All preliminary costs fit by (9). Selecting $v$ costs at most $2KmU$ in regret. The extra draws from $v$ cost at most $C mL^{2+t}A$. For $A\ge1$ this is at most $CTh$. For $A\le1$ use $L^{2+t}A\le 1+L^5 A^2\le1+L^5 D$, so this also fits (8).

Here is the precise price of a mistaken removal. For any fixed nominee $i\ne v$ with $d=\mu_i-\mu_v>0$, conditional on the nominations before gathering index and test data,
\[
 d\,\Pr(J_v-J_i>1/L)\le Ch.                                \tag{10}
\]
If $D\ge1$, the sum of expected absolute errors is at most $C A L^{-t}$, which suffices. For $D<1$, each median error has $p$-moment at most $C D L^{-e}$ by (2), since at least half the absolute block errors are as large as the median's absolute error. A wrong removal requires one of these errors to exceed $(d+1/L)/2$. Consequently its cost is bounded by $C dD L^{-e}/(d+1/L)^p\le CD$. This uses a hypothetical full test even if the algorithm never reaches it.

Let $b$ be the original reference in §5. If it is ever removed, use $v$ for subsequent comparisons. In (7) one may take
\[
 Y=\Delta_b+Z_b+Z_v+
       (\mu_b-\mu_v)_+\,\mathbf 1_{\{b\ {\rm removed}\}}.
\]
The bounds for $Z$ and (10) show that $\mathbb E Y\le Ch$. Hence all conclusions of §5 continue to hold.

On a fixed instance with a positive gap, (2) implies that, for any fixed error tolerance, once $T$ is sufficiently large the chance of a single block exceeding the tolerance in either comparison is at most $1/16$. The chance of a median error exceeding it is then at most $2^{-L}$. Take the tolerance to be an eighth of the smallest positive gap. Except on an event of probability at most $(2K+1)2^{-L}$, $v$ is optimal and no suboptimal arm can receive a new batch after reaching $mL^2$. This statement uses a union over full tapes, independent of whether a test is reached. Its exceptional cost is $o(m)$.

For this fixed law choose any available $e$ and fixed $U\ge1$. Eventually $D\le1$. On the good event compare directly with $v$. For each suboptimal arm the batches of starting length $n$ with $n\Delta_i\le4m$ cost at most $40m$. For other batches before the test the selection probability on the good event is at most
\[
 \Pr(Z_v\ge\Delta_i/2)+
 \Pr(I_i(n)-m/n-\mu_i\ge\Delta_i/4)
 \le C(A+\sqrt D)/\Delta_i.
\]
For the second term use (4) or the clipped first absolute error bounded by $D+C\sqrt{mD/n}$. The geometric sum of these batch lengths is at most $10mL^2$. Since $m$ grows as a positive power of $T$, this contributes $o(m)$ per arm. The preliminary comparisons, tournament and initialization contribute at most $C m\sum_i\Delta_i+o(m)$. All-optimal instances have zero regret. This proves the fixed-instance upper bound.

## 7. If only the uncapped profile matters

There is a simpler scale-equivariant policy with regret $C U(Km+T m^{-t})$ for every $U>0$. Run the tournament of §3 and commit to $w$, using uniform play for $T\le1024Km$. To get the sharp fixed-instance coefficient as well, use the following version when (9) holds. Choose $v$ by the separate $L$-block comparison in §6. Compare $w$ and $v$ with fresh data, $L$ blocks of size $m$ per contestant, and commit to the winner.

The last comparison costs in expectation at most $C m L^{1+t}A$ in exploration regret, absorbed by $CTA$ under (9). Its expected loss relative to $w$ is at most $C A$. For a fixed instance the probability of committing to a suboptimal arm is eventually at most $(K+2)2^{-L}$, by the same fixed-tolerance argument as before. The final comparison's exploration cost is $o(m)$ on each fixed instance since $m$ grows polynomially. Hence $\limsup R/m\le C\sum_i\Delta_i$. One can make the last coefficient one by using a fixed smaller multiple of $m$ as the integer budget whenever it is at least one and otherwise taking one, changing only the universal constant in the profile.

## 8. Why the fixed-instance costs differ

[Genalti and Metelli, technical note, Theorem 2.1 and proof](https://gianmarcogenalti.github.io/papers/lowerboundheavytail/technicalnoteHT.pdf#page=2) already state a per-instance lower bound proportional to the gap sum at the uncapped scale. Their perturbation adds mass at the old mean plus twice the gap divided by the mixture probability. We use that perturbation below. For the uncapped comparison their factor $(T/\Phi_{\rm free})^{1/t}$ has order $m$ when $\Phi_{\rm free}$ has order $Tm^{-t}$ for fixed $K$. We give the coupling argument with a common root for all arms, the floor at one and our own constants. For the stronger guarantee at every cap we change the mixing probability as a function of the gap.

Fix an instance and a suboptimal arm $i$ of gap $d>0$. Choose $e>0$ small enough that the old law has finite $p$-moments and $q(1+t)<1$. This is possible even for $q$ near one. Suppose first the upper guarantee is required at all caps. Mix into this arm a replacement of value $\mu_i+2d/z$ with probability
\[
 z=\lambda\min(1,d)/m
\]
for a sufficiently large fixed $\lambda$. For large $T$ this has $0<z<1$ and creates gap at least $d$ to all other arms. A valid new common root $U_T\ge1$ satisfies
\[
 U_T^p\le C_\nu+C d^p z^{-e}
\]
by the power inequality, with finite $C_\nu$ depending on the old instance. Then $K m U_T/T\to0$. Furthermore
\[
 U_T m^{-t}\le o(1)+C d\,(\lambda\min(1,d))^{-t},
 \qquad
 U_T^p m^{-e}\le o(1)+C d^p(\lambda\min(1,d))^{-e}.
\]
Use the first for $d\ge1$ and the second for $d<1$. Applying the profile bound at cap $U_T$, the new regret is at most $Td/4$ for all large $T$ by choosing $\lambda$ using only $e$ and the guarantee constant. Now (1) implies $\mathbb E N_i\ge (3/4)/(z+1/T)$ on the original instance. This costs at least $c m\max(1,d)$ in regret. Sum over suboptimal arms to get the lower bound in Theorem 2, allowing a factor two.

With only the uncapped profile use $z=\lambda/m$ for every $d$. The first estimate then gives the analogous lower bound $c m d$ for every arm. This recovers the gap-sum scale. Both comparisons require the corresponding distribution-free bound uniformly across orders, since the counter-instance uses a possibly smaller order than the original instance. A policy allowed to assume a specific positive lower endpoint is a different problem.

## 9. Consequences for adaptation

**Optimizing one coordinate.** At any cap $B$ the optimal order of magnitude for one chosen $e$ is $K m_*$, with
\[
 m_*=\min\left\{X^{1/(1+t)},\; X^{1/(1+e)} B^t\right\}.
\]
Each crossing balances $m$ with one decreasing branch times $X$. Their minimum is the first crossing. This is a coordinatewise envelope of choices of $m$, not a rule requiring $e$ or $B$ as input. The transition is at $B=X^{t/(1+t)}$. At infinity this recovers the exponent $(1+e)/(1+2e)$. At unit cap the answer for that coordinate is $K X^{1/(1+e)}$.

**Preserving the finite-variance endpoint.** At infinity, $F_1(\infty)=O(K X^{2/3})$ forces the common lower-bound $m=O(X^{2/3})$. Hence every $e$ incurs at least a constant times
\[
 T X^{-2e/(3(1+e))}.
\]
Choosing $m=\lfloor X^{2/3}\rfloor$ attains this simultaneously, since $2t/3\le1/3$. This sharpens the logarithmic approximation in [Genalti and Metelli, Theorems 7 and 8](https://arxiv.org/pdf/2607.29460#page=9). No uniformly sublinear rate survives taking the supremum over $e$, even at unit cap, by the zero-history proof in §2.

**Arbitrary fixed-class constants.** One might instead allow an arbitrary finite multiplier depending on $K,u,e$. Fix $K=2$. Even an $O(T^{2/3})$ guarantee at just $u=e=1$ forces $m=O(T^{2/3})$ in the lower bound for $B=1$. It therefore forces worst-case regret $\Omega(T^{1-2e/3})$ on that same *unit* scale for each $0<e<1/4$. Since
\[
 1-2e/3-(1+e)/(1+2e)=e(1-4e)/(3(1+2e))>0
\]
in this interval, there is no simultaneous balanced rate, even allowing fixed powers of logarithms in those rates. Indeed a polylogarithmic slack in the finite-variance premise costs only another power of the logarithm in the conclusion. The worst-case instances here can vary with $T$ within a single moment class. This differs from testing just one fixed law.

**Anytime version.** For each $1/2\le q<1$ take fresh consecutive epochs of lengths $K,2K,4K,\ldots$ with $m=\lfloor X^q\rfloor$ at each epoch's own length. By nonnegativity of gaps, charge a partial epoch its full expected regret. The final epoch length is at most $T+K$, so for $T\ge K$ it suffices to sum geometric bounds. If $q>1/(1+t)$, the uncapped noise term is bounded by the exploration order $K X^q$. Otherwise both noise powers $1-qt$ and $1-qe$ are at least $1/3$, since $e/(1+t)\le 2/3$. Sum both bounds separately and take their minimum. Rounding costs at most a factor of two, so (8) persists up to a universal constant with no knowledge of $T$. For $T<K$ use the trivial bound. The fixed-instance orders also carry over by summing $K$-fixed epoch bounds, with finitely many early epochs contributing $o(m)$.

These conclusions address the assumption-free rate and algorithm. They do not classify extra distributional assumptions that permit the known-parameter rate, the subject of the third COLT question.
