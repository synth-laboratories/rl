# The excess logarithmic regret of full-count Maillard sampling

**No.** The equality in [FRL-320](../../../questions/FRL-320/v1/) fails for every fixed two-arm exponential instance with distinct positive means. A rare but very small first observation of the better arm can suppress its own sampling probability sufficiently to cause an additional logarithmic contribution to expected regret. Later sample counts produce further contributions of the same kind. The information coefficient and this additional cost are both present in the expectation.

## 1. Model and results

Let $X_1,X_2,\ldots$ and $Z_1,Z_2,\ldots$ be independent streams of independent exponential rewards with respective means $a>b>0$. The density of a reward with mean $h>0$ is $h^{-1}e^{-x/h}$ for $x>0$. Write $N_i(T)$ for the count of arm $i$ after $T$ pulls, and let
$$
d=D(b,a),\qquad \rho=b/a,
$$
where the relative entropy of two exponential laws is
$$
D(x,y)=x/y-1-\log(x/y).
$$
All logarithms are natural. In particular $d>0$ because $0<\rho<1$. The regret in the question is
$$
R(T)=(a-b)\mathbb E N_2(T).
$$
The usual [Lai–Robbins information coefficient](https://doi.org/10.1016/0196-8858(85)90002-8) for this instance is $(a-b)/d$.

After one pull of each arm, use the full sample count in the Maillard exponent. At completed counts $(n,m)$ define
$$
x_n=\frac1n\sum_{i=1}^n X_i,
\qquad y_m=\frac1m\sum_{i=1}^m Z_i.
$$
For $x_n\le y_m$ the probability of choosing arm 1 is $w/(1+w)$, with
$$
w=e^{-nD(x_n,y_m)}.
$$
For $x_n\ge y_m$ the probability of choosing arm 2 is $v/(1+v)$, with $v=e^{-mD(y_m,x_n)}$. At equality both formulas give one half. These are the normalized probabilities of the rule in the question. Each draw reveals the next unused observation of the chosen arm. Either initial order gives the same experiment from completed time 2 onward.

**Theorem 1.** For every $a>b>0$ there exists $\varepsilon>0$ such that, for all sufficiently large integer horizons $T$,
$$
\frac{R(T)}{\log T}\ge\frac{a-b}{d}+\varepsilon.
$$
In particular the liminf of the normalized regret is strictly above the information coefficient. This theorem, including the actual recursive policy and its expected regret on independent exponential streams, is covered by the [Lean certificate](lean/Solution.lean).

There is also an exact expression for the excess. Define, for $0<r<1$,
$$
A_n(r)=\frac{n^n e^{-n}}{n!}r^n,
\qquad A(r)=\sum_{n\ge1}A_n(r).
$$
Since $n!\ge(n/e)^n$, we have $A_n(r)\le r^n$. In particular the series converges and $A(r)\ge r/e>0$.

**Theorem 2.** For the same policy and every $a>b>0$,
$$
\lim_{T\to\infty}\frac{\mathbb E N_2(T)}{\log T}
=\frac1d+A(\rho).
$$
Equivalently,
$$
\lim_{T\to\infty}\frac{R(T)}{\log T}
=(a-b)\left[\frac1d+A(\rho)\right].
$$
Theorem 2 has the written proof in Sections 5–7. Its exact series and the matching upper bound extend beyond the Lean certificate for Theorem 1.

The conjecture motivating the question is due to [Qin, Jun and Zhang, Section 6](https://arxiv.org/pdf/2502.14379v2#page=9). They identified exponential rewards as an example where the full-count proof encounters a singular integral. Their later [Appendix D.4](https://arxiv.org/pdf/2502.14379v3#page=34) already uses the gamma prefix density and identifies the cancellation that leaves an inverse-linear singularity at the full count. The present calculation establishes how that singularity contributes to the actual sampling count. The raw divergence-form estimates in Propositions 15, 16 and 18 of the same paper already provide the ingredients of instance-dependent logarithmic-order regret for the full-count setting. Here the issue is the coefficient of that logarithm. [Qin, Jun and Zhang, v3, Appendix D](https://arxiv.org/pdf/2502.14379v3#page=30)

## 2. The ordinary information term

Generate a sequence of independent uniform random variables $U_0,U_1,\ldots$ on $[0,1]$, independent of the two reward streams. At adaptive decision $t$ after $t+2$ completed pulls, choose arm 2 when $U_t$ is smaller than its current choice probability. This realizes the required randomization. In proofs about waiting times, we may hold both entire reward streams fixed. The uniforms remain independent, and a decision is determined by the current counts and the fresh uniform. In particular at a stopping time of the uniform history the unused uniforms still have their original law, as follows by partitioning over the possible integer stopping times.

The strong law gives $x_n\to a$ and $y_m\to b$ almost surely. Positivity of every observation also holds almost surely. On this event the two sample-mean sequences are bounded above and bounded away from zero. We use this regularity of the pre-generated reward streams throughout.

**Lemma 1.** For every $0<q<1/d$,
$$
\Pr\{N_2(T)\ge q\log T\}\longrightarrow1.
\tag{1}
$$

**Proof.** Fix $\beta$ with $qd<\beta<1$, and choose $d'$ with $d<d'<\beta/q$. Hold fixed any regular pair of reward streams. There is an integer $m_0$ such that whenever $n,m\ge m_0$,
$$
x_n>y_m,\qquad D(y_m,x_n)\le d'.
$$
This follows from convergence of both sequences and continuity of $D$ at $(b,a)$.

Consider adaptive decisions with indices $\lfloor T/2\rfloor\le t<T-2$. If the inferior count satisfies $m<q\log T$, the optimal count satisfies
$$
n=t+2-m\ge\lfloor T/2\rfloor+2-q\log T.
$$
Thus $n$ is eventually at least $m_0$ uniformly over these decisions. If $m\ge m_0$ as well, the rule assigns arm 2 a probability at least
$$
\frac12 e^{-m d'}\ge\frac12 T^{-q d'}\ge T^{-\beta}
$$
for all sufficiently large $T$. The final inequality uses $q d'<\beta$. The denominator bound of two follows because both weights lie in $(0,1]$.

For the finitely many counts $1\le m<m_0$, the inferior mean is one of finitely many positive numbers while $x_n$ ranges in a compact positive interval. If $x_n\le y_m$, the inferior arm is empirically best and its probability is at least $1/2$. When $x_n>y_m$, its probability is $e^{-mD(y_m,x_n)}/(1+e^{-mD(y_m,x_n)})$. In the latter case $D(y_m,x_n)$ is bounded by a finite $D_{\max}$, so this probability is at least $e^{-m_0D_{\max}}/2$. Thus there is a uniform positive lower bound over the finitely many small counts, with nothing to prove if $m_0=1$. For sufficiently large $T$ this bound also exceeds $T^{-\beta}$.

Consequently, on these fixed reward streams, whenever the inferior count is below $q\log T$ in the indicated window, a uniform draw $U_t<T^{-\beta}$ forces an inferior pull. If the final inferior count is below $q\log T$, monotonicity of the counts means it was below this threshold at every such decision. The number of uniforms in the window smaller than $T^{-\beta}$ must then be smaller than $q\log T$. Hence for all sufficiently large $T$ on the fixed pair of streams,
$$
H_T\ge q\log T\quad\Longrightarrow\quad N_2(T)\ge q\log T,
$$
where $H_T$ counts those small uniforms. The implication holds for every realization of the uniforms.

The count $H_T$ is binomial with mean
$$
\lambda_T=(T-2-\lfloor T/2\rfloor)T^{-\beta}
$$
for sufficiently large $T$, and variance at most $\lambda_T$. We have $\lambda_T/\log T\to\infty$. For large $T$, the event $H_T<q\log T$ thus has probability at most $4/\lambda_T$ by Chebyshev's inequality. This tends to zero.

On the joint space of streams and uniforms define the measurable event $B_T=\{H_T\ge q\log T,\ N_2(T)<q\log T\}$. For each regular pair of streams the implication excludes $B_T$ eventually for every realization of the uniforms. Regular pairs have probability one. Thus $\mathbf{1}_{B_T}\to0$ almost surely, and bounded convergence gives $\Pr(B_T)\to0$. Combining
$$
\Pr\{N_2(T)<q\log T\}\le\Pr(B_T)+\Pr\{H_T<q\log T\}
$$
with the binomial estimate proves (1). $\square$

## 3. A harmonic tail from the first observation

**Lemma 2.** For each fixed $a>b>0$ there is a constant $c>0$ such that for every pair of integers $M\ge1$, $T\ge M+2$,
$$
\Pr\{N_2(T)\ge M\}\ge\frac cM.
\tag{2}
$$

**Proof.** On a regular inferior stream, $\inf_{m\ge1}y_m>0$. Indeed the means eventually exceed $b/2$, and each of the remaining finitely many means is positive. The countable union over integers $j\ge1$ of the events $\{y_m\ge1/j\ \text{for all }m\ge1\}$ consequently has probability one. There exists a deterministic $\ell>0$ with
$$
\pi_\ell=\Pr\{y_m\ge\ell\ \text{for all }m\ge1\}>0.
$$

Put $s=\ell/(2e)$, and consider the event $0<X_1\le s/M$ together with this inferior-stream floor. The better arm has count one after initialization. While its count remains one, its empirical mean lies below every $y_m$. Its selection probability on any such decision is at most
$$
e^{-D(X_1,y_m)}
=e\frac{X_1}{y_m}e^{-X_1/y_m}
\le\frac{1}{2M}.
$$
If each of the first $M$ fresh uniforms is below $1-1/(2M)$, all these decisions select the inferior arm. Its count reaches $1+M$ at completed time $2+M$ and can only increase afterward. The uniform event has probability $(1-1/(2M))^M\ge1/2$, by the union bound for the complementary events.

The small-reward event has probability at least $k/M$, where $k=(s/a)e^{-s/a}>0$. This follows by integrating the exponential density on $(0,s/M]$, where it is bounded below by $a^{-1}e^{-s/a}$. The three events involve independent parts of the experiment. Their intersection therefore has probability at least $k\pi_\ell/(2M)$. Taking $c=k\pi_\ell/2$ proves (2). $\square$

This tail persists up to counts of order $T$. The event that the first reward is at most a fixed positive constant divided by $M$ has probability of order $1/M$ and can sustain $M$ inferior draws. The harmonic sum of these probabilities is the source of the logarithmic excess in Theorem 1.

## 4. Combining the two count estimates

For any integer-valued random variable $Y$ between zero and $T$ we can estimate its expectation by the count tail. For a real $h>0$ and $L=\lceil h\rceil$, the pointwise bound
$$
Y\ge h\,\mathbf1\{Y\ge h\}
+\sum_{k=L+1}^{T-2}\mathbf1\{Y\ge k\}
$$
holds, interpreting an empty sum as zero. If $Y<L$ both terms on the right vanish. If $Y\ge L$, the sum includes at most $Y-L$ terms equal to one, so the right side is at most $h+Y-L\le Y$. This separates the contribution of the typical count from an additional range of large counts.

Apply this bound to $Y=N_2(T)$ and $h=q\log T$ with $0<q<1/d$. By Lemma 1 and Lemma 2,
$$
\begin{aligned}
\frac{\mathbb E N_2(T)}{\log T}
&\ge q\Pr\{N_2(T)\ge q\log T\}\\
&\quad+\frac{c}{\log T}\sum_{k=L+1}^{T-2}\frac1k .
\end{aligned}
$$
For large $T$, $L+1\le\sqrt T$ since $q$ is fixed. The sum is at least $\log((T-1)/(L+1))$, by comparison with the integral of $1/u$. For sufficiently large $T$ this is at least $(\log T)/4$. In particular the two terms on the right eventually sum to at least $q-c/16+c/4$.

Choose $q=1/d-\min\{1/(2d),c/16\}$. This is positive, smaller than $1/d$ and at least $1/d-c/16$. It follows that eventually
$$
\frac{\mathbb E N_2(T)}{\log T}
\ge\frac1d+\frac c8.
$$
Multiplying by $a-b$ proves Theorem 1 with $\varepsilon=(a-b)c/8$.

The certificate includes the sampling law for the recursively defined count, the convergence in probability (1), the uniform tail (2), and the two-range expectation argument. Its theorem of strict excess applies to every independent experiment with the specified laws, and a product-space construction instantiates such an experiment for each $a>b>0$. The result is a refutation of the universal equality in the question already for two arms.

## 5. Exact contribution of every optimal-arm stage

We now derive the stronger written result. Let $\tau_1=2$ and, for $n\ge2$, let $\tau_n$ be the completed time of the $n$th optimal-arm pull. Every $\tau_n$ is finite almost surely. To see this, fix regular reward streams and any fixed count of the optimal arm. Its sample mean is positive, all inferior sample means lie in a compact positive interval, and the conditional optimal selection probability has a positive lower bound uniform in the inferior count. The probability of avoiding an optimal pull for $k$ more decisions tends to zero by a geometric bound. Repeating this argument at successive optimal counts proves finiteness of all the $\tau_n$ by induction and a countable intersection.

Let $W_n$ be the number of inferior choices after $\tau_n$ and before the next optimal choice. Let $W_n(T)$ count those choices completed by $T$, taking $W_n(T)=0$ if $\tau_n>T$. Thus
$$
\tau_{n+1}=\tau_n+W_n+1,
\qquad N_2(T)=1+\sum_{n\ge1}W_n(T).
\tag{3}
$$
Each $W_n$ is finite almost surely. At any finite $T$ the count sum has finitely many nonzero terms. We will prove
$$
\lim_{T\to\infty}\frac{\mathbb E W_n(T)}{\log T}=A_n(\rho)
\tag{4}
$$
for each fixed $n\ge1$.

### Eliminating a finite number of stages from the typical term

For a positive integer $J$ put $Y_J(T)=N_2(T)-\sum_{n=1}^J W_n(T)\ge0$. Almost surely the removed sum is bounded by the finite random variable $\sum_{n=1}^J W_n$. In particular this sum divided by $\log T$ tends to zero almost surely. Given $0<q<q'<1/d$, apply (1) at $q'$ and subtract the removed sum. We obtain $\Pr(Y_J(T)\ge q\log T)\to1$. Nonnegativity then gives
$$
\liminf_{T\to\infty}\frac{\mathbb E Y_J(T)}{\log T}
\ge\frac1d,
\tag{5}
$$
by taking $q$ up to $1/d$. This step removes any possible overlap between the ordinary information term and the first $J$ stage contributions, even though the expected truncated lengths of those stages can be logarithmic.

### Rescaling an unusually small optimal prefix

Fix $n\ge1$ and let $S_n=\sum_{i=1}^n X_i$. It has gamma density
$$
f_n(s)=\frac{s^{n-1} e^{-s/a}}{(n-1)!a^n},\qquad s>0.
\tag{6}
$$
The proportions $V_i=X_i/S_n$ are independent of $S_n$, with uniform distribution on the unit simplex. For $n\ge2$ the change of variables $X_i=s V_i$ has Jacobian $s^{n-1}$. The joint product density consequently factors into the displayed gamma density and a constant simplex density. For $n=1$ the proportion is one deterministically. All the proportions are positive almost surely.

Fix positive proportions $v_1,\ldots,v_n$ and a regular inferior stream. For $s>0$ fix the first $n$ optimal rewards to be $s v_1,\ldots,s v_n$. The subsequent optimal rewards have no effect on arrival at stage $n$ or on the inferior choices made before it terminates. We write $\Pr_U$ and $\mathbb E_U$ for probability and expectation over the uniforms under this prescription.

Fix $z>0$ and study increasing integers $M$ at the scale $s=zM^{-1/n}$. Write $B_j=\sum_{i=1}^j v_i$ and $Y_{\max}=\sup_m y_m$. At earlier optimal count $j$ the optimal empirical mean equals $x_j=sB_j/j$. For any positive $x$ and fixed optimal count $j$ the probability of an optimal pull is at least
$$
\frac12\min\left\{1,(x/Y_{\max})^j\right\}.
\tag{7}
$$
If the optimal arm is empirically best its probability is at least one half. Otherwise $x\le y_m\le Y_{\max}$ and its weight satisfies
$$
e^{-jD(x,y_m)}
=e^{j(1-x/y_m)}(x/y_m)^j
\ge(x/Y_{\max})^j.
$$
Dividing by the normalizer of at most two proves (7).

For large $M$ the bound (7) holds with $x_j\le Y_{\max}$ for each $j\le n$. Its reciprocal bounds the expected duration of the stage starting at count $j$, including its terminating optimal pull. The bound holds for every possible starting inferior count and uniform history, by the geometric failure estimate. Summing over $j<n$ gives
$$
\mathbb E_U\tau_n\le 2+\sum_{j=1}^{n-1}
2\left(\frac{jY_{\max}}{zB_j}\right)^j M^{j/n}.
$$
Each exponent here is strictly less than one. Thus $\mathbb E_U\tau_n=o(M)$ and $\Pr_U(\tau_n\le M)\to1$ by Markov's inequality. This is a pointwise statement for fixed $z$, proportions and inferior stream, sufficient for the nonnegative integral below.

### Survival for a long interval within the stage

At stage $n$ the optimal empirical mean is $s/n$, eventually smaller than all $y_m$ since their infimum is positive. At inferior count $m$ let $w_m$ denote the optimal weight and $p_m=w_m/(1+w_m)$ the optimal probability. With $s=zM^{-1/n}$,
$$
w_m=\frac{e^n z^n}{n^n M}\,y_m^{-n}e^{-s/y_m}.
$$
Since the $y_m$ are bounded away from zero uniformly in $m$,
$$
M p_m=\frac{e^n z^n}{n^n}\,y_m^{-n}+o(1),
\qquad \sup_m p_m=O(M^{-1}),
$$
where the error is uniform in $m$ for the fixed stream. The identity follows from uniform convergence of $e^{-s/y_m}$ to one and $w_m=O(M^{-1})$.

If the inferior count at entry is $j$, the conditional probability of $M$ consecutive inferior choices is exactly
$$
P_M(j)=\prod_{m=j}^{j+M-1}(1-p_m).
$$
The averages of the convergent sequence $y_m^{-n}$ over blocks of $M$ consecutive indices tend to $b^{-n}$ uniformly in their initial index. Indeed at most a fixed finite number of terms in any such block can precede an index beyond which $y_m^{-n}$ is within a prescribed tolerance of $b^{-n}$. The sequence is bounded, so the contribution of those terms tends to zero uniformly after division by $M$. We obtain uniformly over $j\ge1$
$$
\sum_{m=j}^{j+M-1}p_m\longrightarrow
\lambda z^n,\quad
\lambda=\frac{e^n}{n^n b^n},
$$
while $\sum_{m=j}^{j+M-1}p_m^2=O(M^{-1})$ uniformly. Using $\log(1-p)=-p+O(p^2)$ for $0\le p\le1/2$ shows that $P_M(j)\to e^{-\lambda z^n}$ uniformly in $j$.

The probability of survival conditional on the history at entry is the product $P_M(j)$ with its actual entering inferior count. Indeed, write $J_n=N_2(\tau_n)$ and partition by the time and count at entry. Each subsequent survival adds one to the inferior count. Independence of the unused uniforms gives
$$
\Pr_U(W_n\ge M,\tau_n\le M)
=\mathbb E_U[\mathbf{1}_{\{\tau_n\le M\}}P_M(J_n)].
$$
On histories without entry by $M$ the integrand is defined to be zero. The uniformity of the estimate allows that entering count to be arbitrarily dependent on the past. Combining it with $\Pr_U(\tau_n\le M)\to1$ proves
$$
\Pr_U\{W_n\ge M,\ \tau_n\le M\}
\longrightarrow e^{-\lambda z^n}.
\tag{8}
$$
Here the probability on the left uses the rescaled prefix $s=zM^{-1/n}$ for each $M$.

### Integrating over the small prefix sums

Restore the distributions of the proportions, the inferior stream, and $S_n$. The event in (8) depends only on the first $n$ optimal observations, the inferior stream and uniforms. Its condition $\tau_n\le M$ and its survival condition can be determined by time $2M$, so it is measurable in these quantities. Under the substitution $s=zM^{-1/n}$ in (6),
$$
M f_n(s)\,ds
=\frac{z^{n-1}e^{-zM^{-1/n}/a}}{(n-1)!a^n}\,dz.
$$
Fatou's lemma applies to the resulting nonnegative integrands on the product of the $z$ axis, the simplex, and the inferior-stream space. By (8), with the fixed-prefix prescription realizing exactly this disintegration, it gives
$$
\begin{aligned}
\liminf_{M\to\infty}M\Pr\{W_n\ge M,\ \tau_n\le M\}
&\ge\frac{\int_0^\infty z^{n-1}e^{-\lambda z^n}\,dz}
{(n-1)!a^n}\\
&=\frac{1}{n!a^n\lambda}=A_n(\rho).
\end{aligned}
\tag{9}
$$
The integral equals $1/(n\lambda)$ by the substitution $u=\lambda z^n$. The disintegration concerns potential reward prefixes before any conditioning on their arrival times.

Whenever $M\le T/2$, the event $\{W_n\ge M,\tau_n\le M\}$ forces $W_n(T)\ge M$ by (3). The integer tail sum therefore gives
$$
\mathbb E W_n(T)\ge\sum_{M=1}^{\lfloor T/2\rfloor}
\Pr\{W_n\ge M,\tau_n\le M\}.
$$
By (9), each sufficiently large $M$ has a summand at least $(A_n(\rho)-\eta)/M$ for any chosen $0<\eta<A_n(\rho)$. Dividing by $\log T$, using the harmonic sum asymptotic, and then taking $\eta$ down to zero yields
$$
\liminf_{T\to\infty}\frac{\mathbb E W_n(T)}{\log T}
\ge A_n(\rho).
\tag{10}
$$
The second half of (4) will follow from the uniform upper estimate below.

For a fixed $J$, sum (10) over $n=1,\ldots,J$ and add (5), using the nonnegative count decomposition (3). Then take $J$ to infinity, justified by the bounds $A_n(\rho)\le\rho^n$, to obtain
$$
\liminf_{T\to\infty}\frac{\mathbb E N_2(T)}{\log T}
\ge\frac1d+A(\rho).
\tag{11}
$$
The elementary factorial bound used here follows from $\sum_{j=1}^n\log j\ge\int_1^n\log u\,du$.

## 6. An upper bound that is uniform over stages

Fix thresholds $b<B<C<a$. We classify each post-initialization inferior pull according to the two empirical means just before it. First consider decisions with inferior count $m$ and $y_m>B$. At most one inferior pull can occur at a given inferior count. The expected number of all these pulls is at most
$$
\sum_{m\ge1}\Pr(y_m>B)<\infty.
\tag{12}
$$
For completeness, a reward of exponential mean $h$ has moment generating function $(1-h\theta)^{-1}$ for $\theta<1/h$. Exponential Markov inequality at $\theta=1/h-1/u$ bounds the upper tail of the average of $k$ rewards at $u>h$, or its lower tail at $0<u<h$, by $e^{-kD(u,h)}$. Both divergences in the two strict cases are positive. In (12) this gives the summable bound $e^{-mD(B,b)}$. It also gives $\sum_n\Pr(x_n<C)<\infty$ below.

In all remaining decisions $y_m\le B$.

### A typical high optimal mean

If $x_n\ge C$, the optimal arm is empirically best. On $x\le y$ the derivatives of $D(x,y)$ are $1/y-1/x\le0$ and $(y-x)/y^2\ge0$. Hence $D(y_m,x_n)\ge D(B,C)>0$. Put $d_{B,C}=D(B,C)$. The conditional probability of selecting the inferior arm in this case is at most $e^{-m d_{B,C}}$.

There are at most $m_T=\lceil \log(T)/d_{B,C}\rceil$ inferior pulls with inferior count below $m_T$. At the later counts, the conditional probability of an inferior pull satisfying this case is at most $e^{-m_T d_{B,C}}\le 1/T$ at any decision. The mean conditions and the counts are determined before the fresh uniform is drawn. Summing these conditional bounds over the at most $T$ decisions gives a total expected contribution at most $m_T+1$.

### Eligible decisions at intermediate optimal means

At an optimal-count stage $n$, call a decision eligible when the stage is active, its inferior mean satisfies $y_m\le B$, and the decision occurs by horizon $T$. The eligible inferior pulls, counted by $G_n(T)$, are included among the stage's $W_n(T)$ choices. On any fixed reward streams, eligibility is known before the fresh uniform is drawn.

Suppose the probability of another inferior choice at an eligible decision is at most $v<1$, uniformly over its history. To have at least $k$ eligible inferior choices, the stage must remain active through the first $k$ eligible decisions, all of which must be inferior choices. The event of reaching the $k$th eligible decision after $k-1$ such choices is known before its fresh uniform. Conditioning at that decision, or partitioning by its possible times, gives
$$
\Pr_U(G_n(T)\ge k)\le
v\Pr_U(G_n(T)\ge k-1)\le v^k.
\tag{13}
$$
An optimal choice at any ineligible decision also ends the stage, which can only reduce the probability on the left. The estimate applies even when a stage is never reached by $T$.

If $B<x_n<C$, at every eligible decision the optimal arm is empirically best and the conditional inferior probability is at most $1/2$. Equation (13) gives $\mathbb E_U G_n(T)\le1$. After integration over the reward streams and summation over the stages with $B<x_n<C$, their expected contribution is bounded by the horizon-independent quantity
$$
\sum_{n\ge1}\Pr(x_n<C)<\infty.
\tag{14}
$$
The distinct-count charge (12) already covers all the ineligible inferior draws in every stage.

### Low optimal means and a truncated singular integral

Suppose $x_n\le B$ and define $h_n=e^{-nD(x_n,B)}\in(0,1]$. At every eligible decision the optimal selection probability is at least $h_n/(1+h_n)$. If $x_n\le y_m\le B$, the optimal weight is at least $h_n$ by monotonicity of the divergence in the second argument on this range. If $y_m<x_n$, the optimal probability is at least one half, which also implies the claim.

Using (13) with $v=(1+h_n)^{-1}$ and summing its geometric tail gives $\mathbb E_U G_n(T)\le1/h_n$. Also $G_n(T)\le T$. Therefore
$$
\mathbb E_U G_n(T)\le\min\{T,e^{nD(x_n,B)}\}
$$
whenever $x_n\le B$. Define
$$
I_n(T)=\mathbb E\left[\mathbf1\{x_n\le B\}
\min\{T,e^{nD(x_n,B)}\}\right].
$$
The total low-optimal-mean contribution is bounded by $\sum_{n\ge1} I_n(T)$, by nonnegativity and the preceding conditional estimate. This uses the actual finite horizon at each stage and is uniform in the way those stages are reached.

For $r=B/a\in(0,1)$, set $u=x_n/B$. By (6) its density for $u>0$ is $(nr)^n u^{n-1}e^{-nru}/(n-1)!$. The reciprocal weight is $e^{nD(u,1)}=e^{-n}u^{-n}e^{nu}$. Thus
$$
\begin{aligned}
I_n(T)&=\frac{(nr)^n}{(n-1)!}
\int_0^1 g_T(u)u^{n-1}e^{-nru}\,du,\\
g_T(u)&=\min\{T,e^{-n}u^{-n}e^{nu}\}.
\end{aligned}
$$
Split the integral at $u_0=e^{-1}T^{-1/n}$. On $(0,u_0)$ use $g_T(u)\le T$ and $e^{-nru}\le1$. The result is at most $(nr)^n T u_0^n/n!=A_n(r)$. On $[u_0,1]$ use the second bound on $g_T(u)$. Together the estimates give
$$
I_n(T)\le A_n(r)+n A_n(r)
\int_{u_0}^1 \frac{e^{n(1-r)u}}{u}\,du.
\tag{15}
$$
The coefficient of the logarithm comes from the singular factor $1/u$. For fixed $n$, the function $(e^{n(1-r)u}-1)/u$ has a finite limit at zero and is integrable on $(0,1]$. Meanwhile $\int_{u_0}^1 du/u=1+(\log T)/n$. Consequently
$$
\limsup_{T\to\infty}\frac{I_n(T)}{\log T}\le A_n(r).
\tag{16}
$$
For a uniform estimate over every $n\ge1$, bound the exponential numerator in (15) by $e^{n(1-r)}$. At $T\ge e$ this gives
$$
\frac{I_n(T)}{\log T}\le A_n(r)
+(n+1)A_n(r)e^{n(1-r)}.
\tag{17}
$$
This is summable over $n$ since $A_n(r)\le r^n$ and $r e^{1-r}<1$. The latter inequality follows from $\log r<r-1$ for $0<r<1$. The summable bound controls the increasing number of possible stages. Apply (16) to a finite initial segment, use (17) to bound the remaining tail uniformly in $T$, and send the segment length to infinity. We conclude that
$$
\limsup_{T\to\infty}
\frac{\sum_{n\ge1} I_n(T)}{\log T}\le A(r).
\tag{18}
$$

## 7. The exact limit and its meaning

The four cases in Section 6 cover every inferior draw after initialization. The initial pull, high-inferior-mean charge (12), typical-high-optimal-mean bound, intermediate charge (14), and uniformly bounded sum (18) imply
$$
\limsup_{T\to\infty}\frac{\mathbb E N_2(T)}{\log T}
\le \frac{1}{D(B,C)}+A(B/a).
$$
Take fixed thresholds approaching $B\downarrow b$ and $C\uparrow a$ while $b<B<C<a$. Continuity gives $D(B,C)\to d>0$. With $B/a\le r_0<1$ eventually, the estimate $A_n(B/a)\le r_0^n$ allows the limit through the defining series. Thus $A(B/a)\to A(\rho)$, proving the upper counterpart of (11) and hence Theorem 2.

For an individual stage $n$, its ineligible inferior draws also have expected count bounded by the finite quantity (12). On $x_n>B$, eligible inferior draws have conditional mean at most one by (13), even when $x_n\ge C$. On $x_n\le B$ their expected contribution is bounded by $I_n(T)$. Thus (16) gives $\limsup_T \mathbb E W_n(T)/\log T\le A_n(B/a)$. Sending $B$ down to $b$ and using (10) proves (4). The summability argument establishing (18) is needed for the exact total limit in addition to these individual limits.

The coefficient has a direct origin. At a fixed optimal count $n$, its extremely small reward sum $s$ has density proportional to $s^{n-1}$ near zero. When the inferior means are close to $b$, the optimal selection probability is asymptotic to $e^n s^n/(n^n b^n)$. Their powers combine in the expectation of the waiting time to give a logarithmic singularity. The horizon truncates the actual wait, leaving precisely the coefficient $A_n(b/a)$. The probability of entering the stage before a wait of order $M$ begins tends to one at the relevant scale $M^{-1/n}$ because the earlier stages have smaller exponents. Each of these stages is almost surely finite. Its contribution to expected regret persists because the horizons expose the rare long waits. The typical information contribution still appears after removing any fixed finite collection of stages, as in (5).

## 8. Relation to earlier work and scope

Minimum-empirical-divergence randomized allocation originates in [Honda and Takemura, Section 3.1](https://arxiv.org/pdf/0905.2776v3#page=5). The squared-gap exponential-weight rule appears in [Maillard’s 2011 thesis, Figure 1.8](https://pepite-depot.univ-lille.fr/LIBRE/EDSPI/2011/50376-2011-Maillard.pdf#page=69) and is analyzed by [Bian and Jun (2022), Algorithm 1](https://proceedings.mlr.press/v151/bian22a/bian22a.pdf#page=3). Qin, Jun and Zhang obtain the optimal full-count coefficient for Bernoulli rewards in their [2023 paper, Theorem 4](https://proceedings.neurips.cc/paper_files/paper/2023/file/bdebb4549d5a79501bc151411abdb6d7-Paper-Conference.pdf#page=8). A [survey by Qin, equation (34)](https://mjolnirt.github.io/assets/survey-of-mab.pdf#page=26), dated November 2023, proposes full-count sampling in exponential families. The later Exp-KL-MS paper gives the sharp coefficient in Corollary 3 using the one-count correction $L(k)=k-1$ under assumptions that include a uniform variance bound on the family. Its full-count coarse logarithmic bound and the discussion of the boundary singularity are particularly close antecedents to the present question. [Qin, Jun and Zhang, Corollary 3](https://arxiv.org/pdf/2502.14379v3#page=9), [Theorem 13](https://arxiv.org/pdf/2502.14379v3#page=27), [Appendix D.4](https://arxiv.org/pdf/2502.14379v3#page=34)

The neighboring general framework of [Baudry, Suzuki and Honda (2024), Theorem 1 and Corollary 2](https://arxiv.org/pdf/2303.06058v3#page=16) provides logarithmic regret guarantees for exponential-family randomized divergence rules with suitable positive attenuation. Its zero-attenuation result has a bounded-divergence condition. The relevant exponential divergence here grows without bound as the empirical mean tends to zero, so the attenuation and variance or divergence assumptions in those results matter. In the formula for $A_n$, it is exactly the full sample count that matches the density power at zero. Reducing the exponent from $n$ to $n-1$ makes the product of the reciprocal weight and the prefix density bounded near zero for each fixed stage and fixed positive comparison mean. That local calculation alone does not establish the regret coefficient of the modified rule on this family.

Our theorem concerns the unrestricted positive exponential family and the raw full-count Maillard probabilities. It establishes the expected regret excess for all two-arm instances in this class. This suffices to answer the universal question, which includes two arms. The exact coefficient for larger numbers of arms remains outside the scope of this analysis. The formal result is the strict excess in Theorem 1, including the two probability estimates and their composition. Theorem 2 and the exact stage limits (4) are written results. Further bibliographic details and the verification boundary are in the [prior-work review](review/literature.md) and [scope note](review/scope.md).
