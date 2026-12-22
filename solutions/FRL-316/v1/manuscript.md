# When LUCB1 has a polynomial stopping tail

**No.** With Bernoulli means $(3/4,1/2,1/2)$ the original LUCB1 stopping time violates every exponential upper bound of the form in [FRL-316](../../../questions/FRL-316/v1/). Section 2 gives a finite counting proof. Sections 3–6 classify all instances in the question and give the power of time in the polynomial case.

## 1. Model and result

There are $K\ge2$ independent streams of independent Bernoulli observations with means $\mu_i$. The best mean $\mu_*$ occurs once. Fix $\delta\in(0,1)$ and generate all streams before running the algorithm. Write $\widehat\mu_{i,n}$ for a prefix mean. At the start of decision round $r$, arm $i$ has count $N_i(r)$ and empirical mean $Y_i=\widehat\mu_{i,N_i(r)}$. Its bounds $L_i,U_i$ are $Y_i$ minus and plus the radius

$$
 b(n,r)=\sqrt{\frac{B(r)}{2n}},\qquad
 B(r)=\log\!\left(\frac{5Kr^4}{4\delta}\right).
$$

In rounds $1,\ldots,K$ take one observation per arm in label order. Starting at $r=K+1$, choose a leader $h$ maximizing $Y_i$ and a challenger $l$ maximizing $U_i$ over $i\ne h$, with fixed tie rules. Stop if $L_h>U_l$. Otherwise sample each of $h,l$ once and increment $r$. Let $\tau$ count the stopping round. All logarithms are natural.

**Theorem.** If $\mu_*=1$ or all positive inferior means are distinct, then for some $c_I>0$ and all $T\ge T_0(I,\delta)$,

$$
 \Pr_I(\tau\ge T)\le \exp(-c_I T).
$$

In the remaining cases, let $\theta$ be the largest repeated mean and let $H=\{i:\mu_i>\theta\}$. Write $d(x,p)=x\log(x/p)+(1-x)\log((1-x)/(1-p))$ with $0\log 0=0$. Then

$$
 \lim_{T\to\infty}
 \frac{-\log \Pr_I(\tau\ge T)}{\log T}
 =\alpha_I,\qquad
 \alpha_I=2\sum_{i\in H}\inf_{0\le x<\theta}
 \frac{d(x,\mu_i)}{(\theta-x)^2}.
 \tag{1}
$$

The divergence ratio resembles the [pull-count exponent of Fan and Glynn](https://arxiv.org/pdf/2109.13595v8#page=19). Here the time variable is the first strict separation in a two-arm contest. Equation (1) means $\Pr_I(\tau\ge T)=T^{-\alpha_I+o(1)}$. Each summand is finite by the trial $x=0$ and positive since $\mu_i>\theta$. Neither $\alpha_I$ nor $c_I$ depends on the chosen fixed confidence level. The threshold can depend on it. The exponential upper bound allows a bounded stopping time on a deterministic instance.

For example, change the means from $(3/4,1/2,1/2)$ to $(3/4,1/2,1/2-\eta)$ with $0<\eta<1/2$. The best arm and its gap to second place stay the same. The first instance has a polynomial tail. The second has an eventual exponential upper bound. Section 3 explains why a small $\eta$ can delay the onset of the latter behavior.

## 2. A finite counterexample

Set $K=3$, $\delta=1/2$, and use labels $0,1,2$ with means $3/4,1/2,1/2$. Write $T=m(m+1)$ and choose any integer $m\ge2$ with

$$
 2\log(15T^4/2)+1<m.
 \tag{2}
$$

This holds for all sufficiently large $m$. Require the first $m$ observations on arm zero to be failures. On each fair arm, partition the first $T$ bits into consecutive blocks of lengths $2,4,\ldots,2m$. Require the first block to be $10$ and each block of length $2j$ to have exactly $j$ ones.

At every prefix length $1\le u\le T$ a fair arm has a positive count of ones, and this count differs from $u/2$ by at most $\sqrt u$. Completed blocks give zero discrepancy. Within block $j$ the discrepancy is at most $j/2$, since each bit value occurs only $j$ times. Here $u\ge j(j-1)+1$, so $j/2\le\sqrt u$. At a decision round $4\le r\le T$ each count is at most $r-1$, and $B(r)>2$. Thus both fair intervals contain $1/2$.

Arm zero starts with one failure. As long as it has at most $m$ observations it cannot lead. The fair leader cannot stop since the other fair arm has upper bound at least $1/2$. If arm zero has reached $m$ observations then its upper bound is at most $\sqrt{B(T)/(2m)}<1/2$, so it cannot be the challenger either. By induction arm zero never exceeds $m$ observations and the test never stops through $T$.

The block requirement on one fair arm has probability at least $(4m+2)^{-m}$. The initial block has probability $1/4$, and each other block has probability $\binom{2j}{j}4^{-j}\ge1/(2j+1)$ because the central term is largest. Independence therefore gives

$$
 \Pr(\tau\ge T)\ \ge\ \big[4(4m+2)^2\big]^{-m}.
 \tag{3}
$$

The negative logarithm of this lower bound is $O(m\log m)$. For every fixed $C>0$ and $b\ge0$, $T/[C(1+\log T)^b]$ grows faster, since $(\log m)^{b+1}/m\to0$. This already disproves the proposed property at a single fixed confidence level.

The [Lean certificate](lean/Solution.lean) counts four independent length-$T$ bit strings, using the Boolean OR of the first two to generate arm zero. It checks (3), the strict comparison with every proposed bound for sufficiently large $m$, and the dependence of the stopping test only on available prefixes for least-label choices. The classification below uses a larger set of streams and is a written proof.

## 3. Long runs force a heavily sampled pair

Let $a=1/(8K(K-1))$. For $T$ sufficiently large, survival until round $T$ gives $\lfloor T/2\rfloor$ consecutive nonterminal rounds starting at $\lceil T/2\rceil$. Some ordered pair $(h,l)$ of leader and challenger appears at least $\lfloor T/2\rfloor/[K(K-1)]$ times. At its last appearance $r$, each of the two arms already has at least $aT$ observations, counting initialization. Leadership and failure to stop give

$$
 0\le Y_h-Y_l\le b(N_h(r),r)+b(N_l(r),r).
 \tag{4}
$$

Let $g$ be the smallest strictly positive distance between any two means. Such a distance exists by uniqueness of the best arm. With probability at least $1-2KT\exp(-2aT\rho^2)$, every arm and every prefix of length $aT\le n\le T$ obeys

$$
 |\widehat\mu_{i,n}-\mu_i|\le\rho .
 \tag{5}
$$

This is Hoeffding’s inequality and a union bound over fixed prefixes. We never condition a prefix on the count selected by the algorithm. Take $\rho=g/8$ and $T$ large enough that $b_T=\sqrt{B(T)/(2aT)}\le g/8$. Equations (4) and (5) give $|\mu_h-\mu_l|\le 2\rho+2b_T<g$. The pair must have equal true means and must consist of inferior arms.

If $\mu_*=1$, the best arm has empirical mean one, whereas (5) puts the leader strictly below one. If all positive inferior means are distinct, a tied pair must have mean zero. Then both empirical means are zero, so leadership forces every empirical mean to be zero. The best arm competes with $l$. Since $U_*\le U_l$, we have $N_*(r)\ge N_l(r)\ge aT$. This would violate (5), since in this case $\mu_*\ge g$.

Thus in either exponential case, once the stated deterministic conditions on $T$ hold,

$$
 \Pr(\tau\ge T)\le 2KT\exp(-ag^2T/32).
$$

Absorbing the prefactor gives the assertion with $c_I=ag^2/64$. This also shows why a tie at zero differs from a tie at a positive mean. A seldom sampled arm with empirical mean zero still has a larger upper bound than a heavily sampled arm with the same empirical mean.

## 4. The cost of hiding every stronger arm

Assume now that $\mu_*<1$ and $\theta>0$ is the greatest repeated mean. Take $\rho=T^{-1/4}$ in (5). As before, for large $T$ the late pair must have equal means, at most $\theta$. At this round every arm $i\in H$ is a competitor of $h$, hence

$$
 \widehat\mu_{i,N_i(r)}+b(N_i(r),r)
 \le U_l\le q_T,\qquad q_T=\theta+\rho+b_T.
 \tag{6}
$$

For each $i\in H$ define $F_i(q)=\inf_{0\le x<q}2d(x,\mu_i)/(q-x)^2$ for $0<q<\mu_i$ and set $B_-=B(\lceil T/2\rceil)$. Necessarily some prefix of arm $i$, of size $n$ with mean $x$, has

$$
 x<q_T,\qquad n\ge\frac{B_-}{2(q_T-x)^2}.
 \tag{7}
$$

For large $T$, $q_T<\mu_i-g/2$ for all such $i$. Put $J=\lceil(\log T)^2\rceil$. The probability that any such arm has any prefix of size $J<n\le T$ satisfying (7) is at most $KT\exp(-g^2J/2)$ by Hoeffding. For $n\le J$, each possible empirical value $x$ has probability at most $\exp[-nd(x,\mu_i)]$. Indeed the likelihood of a word with this empirical value divided by its likelihood under Bernoulli mean $x$ is $\exp[-nd(x,\mu_i)]$. This also covers $x=0$.

By (7) each eligible pair $(n,x)$ costs at least $(B_-/4)F_i(q_T)$ in negative log probability. There are at most $(J+1)^2$ such pairs per arm. Whether any short prefix qualifies now depends only on that arm’s stream. Independence permits multiplying these bounds, even though the round in (6) was data dependent. Consequently

$$
\begin{aligned}
 \Pr(\tau\ge T)
 &\le 2KT e^{-2a\sqrt T}+KT e^{-g^2 J/2}\\
 &\quad +(J+1)^{2|H|}
 \exp\left[-\frac{B_-}{4}\sum_{i\in H}F_i(q_T)\right].
\end{aligned}
$$

Each $F_i(q_T)$ tends to $F_i(\theta)$. To see this, restrict $q$ to $[\theta,\theta+g/2]$. On $0\le x\le\theta+g/2$ the continuous numerator has a positive lower bound. The choice $x=0$ gives a uniform finite upper bound on the infimum. Thus minimizers stay a fixed distance below $q$. After writing $x=qz$, we can minimize a continuous function on a common compact interval of $z$ strictly below one. This proves continuity. Since $B_-/4=\log T+O_{I,\delta}(1)$ and $\log(J+1)=o(\log T)$, the lower limit of the ratio in (1) is at least $\alpha_I$.

## 5. A matching way to survive

For every $i\in H$ choose $x_i\in(0,\theta)$. It suffices to use interior choices because $d(x,\mu_i)$ is continuous down to zero. Fix $\varepsilon>0$ with $3\varepsilon<\min_{i\in H}(\theta-x_i)$. Require that on each high arm

$$
 \begin{aligned}
 M_i&=\left\lceil\frac{B(T)}{2(\theta-x_i-2\varepsilon)^2}\right\rceil,\\
 \widehat\mu_{i,n}&\le x_i+\varepsilon\quad(1\le n\le M_i),\\
 |\widehat\mu_{i,M_i}-x_i|&\le\varepsilon.
 \end{aligned}
 \tag{8}
$$

On all other arms $j$, require for every $n\ge1$

$$
 |\widehat\mu_{j,n}-\mu_j|\le v_n,\qquad
 \widehat\mu_{j,n}\ge\mu_j-\varepsilon,\qquad
 v_n=\sqrt{2\log(n+1)/n}.
 \tag{9}
$$

At every decision with $n$ observations on an arm we have $r\ge n+1$, so $v_n\le b(n,r)$. Thus the intervals for all arms outside $H$ contain their means.

Suppose no high arm has exceeded its cap $M_i$. This holds at initialization. No high arm can lead since its empirical mean is below $\theta-\varepsilon$ and every arm of mean $\theta$ reaches that level. The leader’s lower bound is at most its true mean, hence at most $\theta$. At least one of the two or more arms of mean $\theta$ competes with it and has upper bound at least $\theta$. Stopping is impossible.

If a high arm $i$ has reached its cap at any round $r\le T$, then

$$
 U_i\le x_i+\varepsilon+\sqrt{B(T)/(2M_i)}
 \le\theta-\varepsilon<\theta .
$$

It cannot be the challenger. Every other high arm gains at most one observation. Induction proves survival through $T$, regardless of tie choices. The argument does not require any arm to reach its cap.

## 6. Probability of the construction

First consider an arm of mean $p\le\theta$. Condition (9) holds surely for $p=0$. Otherwise prescribe a finite initial string of length $m_0$ with cumulative successes $\lceil np\rceil$ for all $n\le m_0$. Successive differences are zero or one, and the string has positive probability. Both requirements in (9) hold within this string because $1/n<v_n$. Afterward the initial excess of successes is in $[0,1)$. Conditional on the string, Hoeffding applied to the next $n-m_0$ observations bounds the two failure probabilities at $n>m_0$ by

$$
 2\exp\!\left(-2(nv_n-1)^2/n\right)
 \quad\text{and}\quad \exp(-2\varepsilon^2n).
$$

The first expression is eventually at most $2(n+1)^{-3}$. Taking $m_0$ large makes the sum over all later failures less than $1/2$. This proves positive probability independent of $T$.

For a high arm $i$, first use the Bernoulli law with mean $x_i$. Prescribe an initial string of $m_0$ failures. Conditional on it, for $n>m_0$ the probability that the prefix mean exceeds $x_i+\varepsilon$ is at most $\exp(-2\varepsilon^2n)$. Choose $m_0$ so the sum is below $1/4$. Given that fixed string, the endpoint condition in (8) holds with probability tending to one as $M_i\to\infty$. Thus (8) has probability bounded below under this law by some $c_i>0$ for all sufficiently large $T$.

On a word with endpoint mean $y$, the log likelihood ratio of this auxiliary law to the true law, divided by $M_i$, is

$$
 y\log\frac{x_i}{\mu_i}+(1-y)\log\frac{1-x_i}{1-\mu_i}.
$$

It is affine in $y$ and equals $d(x_i,\mu_i)$ at $y=x_i$. On (8) it is at most $d(x_i,\mu_i)+\varepsilon D_i$, where $D_i$ is the absolute slope. The true probability of (8) is therefore at least $c_i\exp[-M_i(d(x_i,\mu_i)+\varepsilon D_i)]$.

The events concern independent streams. Multiply their probabilities and use $M_i/\log T\to2/(\theta-x_i-2\varepsilon)^2$ to obtain

$$
 \limsup_{T\to\infty}\frac{-\log\Pr(\tau\ge T)}{\log T}
 \le\sum_{i\in H}
 \frac{2[d(x_i,\mu_i)+\varepsilon D_i]}{(\theta-x_i-2\varepsilon)^2}.
$$

First send $\varepsilon$ to zero for these fixed interior choices. Then take the infimum independently in each $x_i$. This gives the other half of (1).

## 7. Relation to earlier work

[Balagopalan and coauthors](https://arxiv.org/pdf/2411.01808v2#page=13) already used an unlucky best arm and two tied alternatives to prove possible nontermination under a different confidence rule. For LUCB1 the radius grows with the round even when the arm receives no new observations. An unlucky first observation alone cannot exclude that arm forever. The cap in (8) instead costs order $\log T$ observations. Optimizing the probability of these observations gives (1). This phenomenon has several antecedents. [Audibert, Munos and Szepesvári](https://chercheurs.lille.inria.fr/munos/papers/files/TCS09.pdf#page=21) showed how a logarithmic number of bad observations on the best arm can lead to polynomial regret tails for UCB policies. [Fan and Glynn](https://arxiv.org/pdf/2109.13595v8#page=19) derived sums of divergence ratios for the tails of arm pull counts. [Jourdan and coauthors](https://arxiv.org/pdf/2206.05979v2#page=40) identified the difficulty caused by equal inferior means for a Top Two policy with an empirical leader.

For LUCB1, the late-round argument must produce two heavily sampled arms. The largest repeated positive inferior mean determines how many stronger arms have to stay out of that contest. The confidence rule fixes the quadratic denominator and the coefficient in (1). See the [source comparison](review/literature.md) for the algorithm, experimental and version distinctions.
