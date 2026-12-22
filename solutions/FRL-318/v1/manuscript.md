# How often does a bounded bandit keep pulling the wrong arm?

**Yes.** The exponent in [FRL-318](../../../questions/FRL-318/v1/) is exact. A scalar moment of the better arm determines it. In the finite case the probability also has a logarithmic correction, and the two-sided bounds below recover that correction up to fixed factors. The same exponent separates moments of the pull count that grow logarithmically to a power from those that grow polynomially in the horizon.

## 1. The count and the rate

Let $X_1,X_2,\ldots$ and $Z_1,Z_2,\ldots$ be independent streams of independent, identically distributed rewards with laws $\mu,\nu$ on $[0,1]$. Write $m=\mathbb E X_1$, $a=\mathbb E Z_1$ and assume $0<a<m<1$. Each arm supplies its next unused observation when pulled. For a law $q$ on the unit interval let
$$
K(q,b)=\inf\{D(q\Vert v):v\text{ is a law on }[0,1],\ \mathbb E_v X\ge b\}.
$$
Here $D$ denotes relative entropy, possibly infinite. All logarithms are natural. Pull each arm once. After $t\ge2$ completed pulls, the next arm maximizes
$$
I_i(t)=\sup\{b\in[0,1]:N_i(t)K(\widehat\nu_{i,N_i(t)},b)\le f(t)\},
\qquad f(t)=\log t+\log\log t .
$$
The empirical law uses all $N_i(t)$ observations from arm $i$. Use either initial order and either fixed priority for ties. Let
$$
c=\inf_{q:\,\mathbb E_q X<a}\frac{D(q\Vert\mu)}{K(q,a)},\qquad
D_\gamma(T)=[(\log T)^{1+\gamma},(1-\gamma)T],\quad 0<\gamma<1 .
$$

**Theorem 1.** If $\Pr(X_1<a)>0$, then $c$ is the unique solution $s>1$ to
$$
\mathbb E\left[\left(\frac{1-X_1}{1-a}\right)^s\right]=1 .
$$
There are constants $0<C_1\le C_2<\infty$ and $T_0$ depending only on the instance and $\gamma$ such that for every integer $T\ge T_0$ and every real $x\in D_\gamma(T)$,
$$
C_1 (x\log x)^{-c}\le\Pr(N_2(T)>x)\le C_2 (x\log x)^{-c}.
$$
If $\Pr(X_1<a)=0$, then $c=\infty$ and for each fixed $s>1$ the upper estimate holds with $s$ in place of $c$, allowing the constants to depend on $s$. Thus in both cases, with $\log 0=-\infty$,
$$
\lim_{T\to\infty}\inf_{x\in D_\gamma(T)}
\frac{\log\Pr(N_2(T)>x)}{\log x}=-c .
$$
Indeed the window is eventually nonempty, its lower endpoint diverges and $\log\log x/\log x$ tends uniformly to zero there. In the infinite case take $s$ arbitrarily large.

[Honda and Takemura](https://www.jmlr.org/papers/volume16/honda15a/honda15a.pdf#page=17) introduced the moment exponent in this setting and proved a deviation bound for a fixed sample count. [Panda and Agrawal](https://arxiv.org/pdf/2604.14876v1#page=7) identified the gap for the bounded-class index. The issue here is the probability that the policy actually allocates more than $x$ pulls to an inferior arm. We control the whole sequence of possible sample counts without losing a power of $\log x$, and exhibit a matching event that forces the allocation. The [prior-work review](review/literature.md) details the overlap.

The [Lean file](lean/Solution.lean) covers Theorem 1. Sections 6 and 7 give written extensions to several arms and higher moments.

## 2. Why one moment gives the information ratio

For $0\le b<1$ put
$$
Y_b(z)=\frac{1-z}{1-b},\qquad
g_{r,b}(z)=1-r+rY_b(z).
$$
We use the bounded-class dual formula
$$
K(q,b)=\sup_{0\le r<1}\int\log g_{r,b}\,dq . \tag{1}
$$
For completeness, if $v$ has mean at least $b$, then $\int g_{r,b}\,dv\le1$. The entropy inequality gives the lower bound on $K$ for each $r$. If $q$ itself is feasible, $r=0$ gives equality. Otherwise the concave score has positive derivative at zero. At a stationary point $r\in(0,1)$,
$$
0=\int\frac{Y_b-1}{g_{r,b}}\,dq
=\frac1r\left(1-\int\frac{1}{g_{r,b}}\,dq\right).
$$
Thus $dv=dq/g_{r,b}$ is a probability of mean $b$ with the required entropy.

If there is no such stationary point, the derivative stays positive. Consequently $\int 1/g_{r,b}\,dq\le1$. Fatou's lemma gives $\int 1/Y_b\,dq\le1$, so $q$ puts no mass at one. Take $dq/Y_b$ and place the missing mass at one. The resulting probability $v$ satisfies $\int Y_b\,dv=1$ and $D(q\Vert v)=\int\log Y_b\,dq$. The integral is the limit of the interior scores by dominated convergence. The positive parts are bounded and the negative parts are bounded by $1/Y_b$ where $Y_b<1$. This proves (1). At $b=1$ a finite divergence is possible only for $q=\delta_1$. Using interior targets approaching one gives the same index in that case.

Write $Y=Y_a(X_1)$, $H=1/(1-a)$ and $\rho=\mathbb E Y=(1-m)/(1-a)<1$. If $\Pr(Y>1)>0$, the continuous, strictly convex function $s\mapsto\mathbb E Y^s$ on $[1,\infty)$ starts below one and diverges. It crosses one exactly once. For this root $s$, convexity in $r$ gives
$$
\mathbb E g_{r,a}(X_1)^s\le1 \quad(0\le r\le1).
$$
Applying the entropy inequality with $s\log g_{r,a}$ and then (1) gives $D(q\Vert\mu)\ge sK(q,a)$. The denominator is positive and finite for each admissible $q$, by the derivative at zero and the bounded positive part of the score.

For equality use $dq=Y_a^s\,d\mu$. Its expectation of $\log Y_a$ is finite and positive. It is the derivative of the moment at $s$, at least $(1-\rho)/(s-1)$ by convexity. The derivative is legitimate since $y^u\log y$ extends continuously by zero at zero for $u$ near $s>1$. Jensen gives $\mathbb E_q Y_a>1$, hence $\mathbb E_q X<a$. Taking $r$ up to one in (1) yields $K(q,a)\ge\int\log Y_a\,dq=D(q\Vert\mu)/s$. This proves the identification. If $Y\le1$ almost surely, every law of mean below $a$ has infinite divergence from $\mu$, and $\mathbb E Y^s\le\rho<1$ for all $s>1$.

## 3. A uniform crossing bound

Fix $s>1$ such that $\mathbb E Y^s\le1$. Write $L$ for a large positive level, $b=a+1/L$ and
$$
S_k(r,b)=\sum_{j=1}^k \log g_{r,b}(X_j).
$$
For some constant $C$ independent of $L$,
$$
\Pr\left(\exists k\ge1:\ k K(\widehat\nu_{1,k},b)>L\right)\le C e^{-sL}. \tag{2}
$$
We will also use the proof with $b$ fixed at $a$.

**Long prefixes.** A crossing requires a prefix mean below $b$. For $L$ large, $m-b\ge(m-a)/2$. Hoeffding's inequality and a geometric sum bound the probability of a crossing at $k>AL$ by a constant times $\exp(-A(m-a)^2L/2)$. Choose $A$ large enough to make this at most a constant times $e^{-(s+1)L}$.

**Short prefixes.** By (1), a crossing has an interior witness $0<r<1$ with $S_k(r,b)>L$. Uniformly for large $L$,
$$
\log g_{r,b}(z)\le r\,b/(1-b)\le Br
$$
for a fixed $B>0$. If $k\le AL$, this forces $k\ge dL$ and $r\ge\eta$ for constants $d>0$, $0<\eta<1$. Take $M=\lceil L\rceil$ and round $r$ down to $r'=\lfloor Mr\rfloor/M$. Then $r'\ge\eta/2$ eventually. Concavity and the zero score at $0$ give
$$
S_k(r',b)\ge(r'/r)S_k(r,b)>L-1/\eta .
$$

**Why the grid costs only a constant.** Put $M_s(q,z)=\mathbb E g_{q,z}(X_1)^s$. On $[\eta/2,1]$ we have
$$
M_s(q,a)\le1-\delta(1-q)
$$
for some $\delta>0$. Indeed $M_s(1,a)\le1$, and strict convexity of the power gives $M_s(\eta/2,a)<1$ since $\Pr(Y\ne1)>0$. Use the chord between these two endpoints. The factors at $b$ are bounded above by $(1-a)/(1-b)$ times the factors at $a$. Consequently
$$
\log M_s(q,b)\le -\delta(1-q)+C_0/L
$$
for a fixed $C_0$. The moments are positive since $m<1$.

For a fixed interior grid point $q$ the process
$$
\frac{\exp(s S_k(q,b))}{M_s(q,b)^k},\qquad k\ge0,
$$
is a nonnegative martingale starting at one. If this point witnesses the rounded crossing, the logarithm of the martingale exceeds
$$
sL-s/\eta-A C_0+dL\delta(1-q).
$$
By Ville's inequality the probability at this grid point is at most a constant times $e^{-sL}\exp(-dL\delta(1-q))$. Since $L/M\ge1/2$ for $L\ge1$, summing over the grid costs at most the finite sum bound $\sum_{j\ge0}e^{-d\delta j/2}$. This proves (2). In particular, maximizing over sample counts and fractions preserves the scale of a single endpoint crossing.

## 4. The upper bound on the count

Set $u=\lfloor x\rfloor$ and $L=f(u)$. Uniformly on the window, $L$ diverges and
$$
f(T)=o(u/L^2),\qquad sL=o(u/L^2).
$$
For the first estimate, $u/f(u)^2$ is eventually increasing by differentiation. At the left edge of the window its ratio to $f(T)$ grows at least as a constant times $(\log T)^\gamma/(\log\log T)^2$. The second follows from $f(u)^3/u\to0$.

The first pull raising $N_2$ from $u$ to $u+1$ must be chosen at some completed clock $u\le t<T$. Consider the first $u$ entries of the inferior stream, whether or not they are used. Except on an event of probability at most $\exp(-u/(2L^2))$, their mean is at most $a+1/(2L)$ by Hoeffding. Every target at least $a+3/(4L)$ then has divergence at least $1/(128L^2)$. For instance, Pinsker's inequality and the bound of a unit-interval mean difference by total variation give a stronger constant. Thus $I_2(t)\le a+3/(4L)<b=a+1/L$.

The selection implies $I_1(t)\le I_2(t)<b$. For the actual count $k=N_1(t)$ this requires $kK(\widehat\nu_{1,k},b)>f(t)\ge L$. Equation (2) applies to the entire stream. The exceptional event for arm two also has probability at most $e^{-sL}$ eventually. Hence the upper bound is $O(e^{-sL})=O((x\log x)^{-s})$. This step never conditions the distribution of a prefix on the policy having reached it.

## 5. A matching allocation event

Take $s=c<\infty$. We need a sufficiently long period of pessimism about the better arm and a fixed positive chance that the other index stays high enough to exploit it.

**The inferior index.** There is a constant $p_0>0$ such that up to any horizon, with probability at least $p_0$, every prefix of the inferior stream of length $j\ge1$ satisfies
$$
j K(\widehat\nu_{2,j},a)\le f(\max\{2,j\}).
$$
This suffices for the index to be at least $a$ at all decision times. To see it, put $D_0=a/(1-a)$ and choose an integer $J\ge2$ with $\log J\ge\max(1,200D_0)$. Require the first $J$ rewards to be at least $a$. This has positive probability since their mean is $a$. Every such value contributes a nonpositive score for each $r<1$.

On the independent suffix, the products of the factors $g_{q,a}$ for $q=2^{-\ell}$, $\ell=0,1,\ldots$, are nonnegative mean-one martingales. With probability at least one half, all these products stay below $10(5/4)^\ell$ at every prefix, since the sum of the reciprocal thresholds is $1/2$. At any suffix length $k$ consider an interior score $S$ obtained by summing $\log g_{r,a}$ on that suffix. If $S\le1$, it is at most $f(J+k)$. Otherwise $1<S\le kD_0 r$. Choose $q=2^{-\ell}$ with $r/2<q\le r$. Its score is at least $S/2$ by concavity, so
$$
e^S\le100(5/4)^{2\ell}\le100\cdot 2^\ell\le200D_0 k\le(J+k)\log(J+k).
$$
This gives the claim with $p_0=\Pr(Z_1\ge a)^J/2$. The geometric fractions here play a different role from the additive grid in (2).

**The better index.** Let $M=\lceil\gamma x/2\rceil$, $n=u+1+M$ and $\ell=f(n)+1$. Then $n\le T$ uniformly for large $T$ because $(1+\gamma/2)(1-\gamma)<1$. For the better stream set $W_k=\prod_{i=1}^k Y_a(X_i)$. Stop the mean-one martingale $W_k^s$ on first exceeding $e^{s\ell}$ or at $M$, whichever comes first. On no hit its contribution to the stopped expectation is at most
$$
e^{(s-1)\ell}\mathbb E W_M=e^{(s-1)\ell}\rho^M\le1/2
$$
eventually, since $\ell=O(\log x)$ and $\rho<1$. On a hit the stopped power is at most $H^s e^{s\ell}$, as one factor can multiply the wealth by at most $H$. The probability of a hit is therefore at least $(2H^s)^{-1}e^{-s\ell}$. This argument permits a zero factor.

Suppose a hit occurs at prefix $k\le M$. All its factors are then positive. Their log sum at $r=1$ and target $a$ exceeds $f(n)+1$. By continuity of this finite sum, an interior fraction and a target $a'<a$ still give a score above $f(n)$. By (1) and monotonicity in the target, the first-arm index at count $k$ is at most $a'<a$ up to time $n$. On the independent inferior-index event, arm one cannot be pulled beyond that count by time $n$. This is also true if the prefix is never reached. Thus $N_2(n)\ge n-M=u+1>x$. The probability is at least $p_0 e^{-s\ell}/(2H^s)$, which has the required order as $n$ is comparable to $x$. This finishes Theorem 1.

## 6. Several arms

**Theorem 2.** Let a fixed number $d\ge2$ of independent streams each supply independent, identically distributed rewards on $[0,1]$. Assume strictly ordered means $1>m_1>\cdots>m_d>0$ and run the same rule after one pull of each arm. For $i\ge2$, let $c_{ji}$ be the exponent in Theorem 1 with better law that of arm $j$ and target $a=m_i$. Set
$$
s_i=\sum_{j<i}c_{ji}.
$$
Then Theorem 1's probability bounds hold for $N_i$ with exponent $s_i$ if finite. When $s_i=\infty$, the upper bound holds for each fixed exponent greater than one.

**Proof.** At the first crossing by arm $i$ the estimate in Section 4 applies to its own stream. Outside its exceptional event, *every* better arm must have a crossing as in (2) on its own stream. The individual events depend only on their respective streams and are independent. Multiply their probabilities, then add the exceptional probability for arm $i$, which is smaller than any fixed inverse power. If any exponent is infinite we can take the corresponding upper power arbitrarily large.

For the lower bound suppose all exponents are finite. Require the positive-probability event of Section 5 for arm $i$. Now take
$$
M=\left\lceil\frac{\gamma x}{2(d-1)}\right\rceil,\qquad n=u+1+(d-1)M.
$$
We still have $n\le T$ eventually. On each better stream require a hit by $M$ with level $f(n)+1$. The product of the lower bounds is at least a constant times $(x\log x)^{-s_i}$. On each worse arm $j>i$ require its length-$M$ empirical mean to be at most $(m_j+a)/2$. These additional independent requirements have joint probability tending to one. For such an arm every target at least $(m_j+3a)/4$ has divergence at least a positive fixed constant by the mean gap. Since $f(n)=o(M)$, its index is strictly below $a$ if it has reached $M$ samples by any decision up to $n$. Thus every arm except $i$ has at most $M$ pulls by $n$, which forces $N_i(n)>x$. This also shows why the lower event needs the target arm to have no exact tie in mean.

## 7. A threshold for higher moments

**Theorem 3.** Under Theorem 2's hypotheses, for each $i=2,\ldots,d$ and each fixed $p>0$,
$$
\mathbb E N_i(T)^p =
\begin{cases}
\Theta((\log T)^p), & p\le s_i,\\
\Theta(T^{p-s_i}(\log T)^{-s_i}), & p>s_i.
\end{cases}
$$
The pseudo-regret $\mathcal R_T=\sum_{i=2}^d(m_1-m_i)N_i(T)$ obeys the same moment formula with $s_2$ in place of $s_i$. All constants may depend on the laws, $d$ and $p$.

**A lower bound at the ordinary scale.** With probability tending to one, $N_i(T)$ is at least a fixed positive multiple of $\log T$. Choose $m_1<b'<b<1$. For any empirical law $q$, mixing it with mass $b$ at one gives $K(q,b)\le-\log(1-b)$. Hence throughout the second half of the horizon an arm with at most $h\log T$ observations has index at least $b$ for any sufficiently small fixed $h>0$. On the other hand, with probability tending to one, every arm at every count between $A\log T$ and $T$ has empirical mean below $(m_1+b')/2$. This follows by Hoeffding and a geometric sum for fixed $A>0$. A fixed positive divergence gap at $b'$ implies that on this event every such arm has index at most $b'$ if $A$ is large. If arm $i$ ended below $h\log T$, every second-half choice would have to be from an arm with fewer than $A\log T$ observations. There are only $d\lceil A\log T\rceil$ such choices, a contradiction for large $T$.

**The transition to large counts.** We first give a crude bound valid closer to the ordinary scale. For suitable fixed $B,C$,
$$
\Pr(N_i(T)>x)\le C/x,\qquad B\log T\le x\le T . \tag{3}
$$
Pick a fixed target $b$ strictly between $m_i$ and $m_1$. Outside an event of probability exponentially small in $u=\lfloor x\rfloor$, arm $i$ at count $u$ has empirical mean at most $(m_i+b)/2$. For $B$ large its index up to time $T$ is then strictly below $b$ by the same margin argument as before. A crossing requires arm one to have a prefix at which the count times its empirical divergence at $b$ exceeds $f(u)$. Apply (2) with fixed target $b$ in place of $a$ and any $s>1$ sufficiently close to one. The corresponding moment is strictly below one by continuity at one. This proves (3).

**Integrating the tail.** Choose $0<\gamma<1/2$ small enough that $(1+\gamma)(p-1)<p$. Write $y=(\log T)^{1+\gamma}$. Integrate $p x^{p-1}\Pr(N_i(T)>x)$ from zero to $T$. Below $B\log T$ the contribution is $O((\log T)^p)$. From there to $y$, (3) gives at most a constant times $\int_{B\log T}^y x^{p-2}\,dx$, again $O((\log T)^p)$, including $p=1$.

On $[y,(1-\gamma)T]$ apply Theorem 2, writing $s=s_i$ or choosing any fixed $s>\max(p,1)$ when $s_i$ is infinite. For $p\le s$ the integral of $x^{p-1-s}(\log x)^{-s}$ from $y$ to infinity is bounded, including equality since $s>1$. For $p>s$, split at $\sqrt T$. The first part is $O(T^{(p-s)/2})$ and the second is $O(T^{p-s}(\log T)^{-s})$. The remaining interval up to $T$ is bounded by $T^p$ times the tail probability at $(1-\gamma)T$. The lower bound for $p>s$ follows by evaluating the tail at $T/2$. This proves the count formula.

Finally $c_{1i}\ge c_{12}$ since lowering the target reduces the factor $Y_a$. Thus $s_i\ge s_2$. A fixed finite sum of nonnegative terms raised to the power $p$ is at most a fixed constant times the sum of their $p$th powers. Keeping just the second arm gives the matching lower bound for pseudo-regret.

## 8. What changes when rewards get noisier?

Consider two arms and hold the inferior mean $a$ and the better mean $m$ fixed. The second moment of pseudo-regret grows polynomially exactly when
$$
\operatorname{Var}(X_1)>(1-a)^2-(1-m)^2.
$$
Indeed this is precisely $\mathbb E Y^2>1$, or $c<2$. In that regime the variance has the same order as the second moment because the squared mean is only of order $(\log T)^2$. At equality the second moment is of order $(\log T)^2$. These statements concern the random counts times the gaps. Realized reward noise would add a different source of variation.

Higher moments can separate laws with exactly the same mean and variance. The [worked example](exercise.md) changes the third-moment growth from logarithmic cubed to polynomial while preserving both of those statistics, even with continuous reward laws. The constants in these asymptotic statements can be large. They do not specify a crossover horizon for a short experiment.
