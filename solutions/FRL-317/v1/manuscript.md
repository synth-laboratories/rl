# Ordinary averages after adaptive Neyman allocation

**Yes.** In the two-arm Gaussian problem posed by Kato and coauthors, the ordinary sample means attain the local optimal error exponent. The [archived formulation](../../../questions/FRL-317/v1/) uses four initial observations and fixed variance bounds. The first proof uses only probabilities for deterministic prefixes. A second proof compares the error to the ideal Gaussian tail at **every** budget.

## 1. Procedure and results

There are two independent streams of independent rewards $X_{i,k}\sim N(\mu_i,\sigma_i^2)$, $i=1,2$. Let $\Delta=|\mu_1-\mu_2|>0$. Fix $0<c<1$ and assume $\sigma_i^2\in[c,1/c]$. The proofs allow all finite means, including the bounded interior paths in the question.

Observe each arm twice in the prescribed order. Write $N_i(n)$ for its count after $n$ draws. At a deterministic prefix length $k$ define

$$
 \bar X_{i,k}=\frac1k\sum_{j=1}^k X_{i,j},\qquad
 \widehat v_{i,k}=\frac1k\sum_{j=1}^k X_{i,j}^2-\bar X_{i,k}^2.
$$

Clip $\widehat v_{i,N_i(n)}$ to $[c,1/c]$ and take its square root, giving $s_i(n)$. For $n\ge4$, sample arm one with probability $w_{n+1}=s_1(n)/(s_1(n)+s_2(n))$ and arm two otherwise, using a fresh independent uniform variable. At budget $T\ge4$ recommend the larger of the ordinary sample means, breaking ties by a fixed label. Write $p(T,\Delta)$ for the error probability.

Let $s=\sigma_1+\sigma_2$, $q_*=\sigma_1/s$ and $Q(x)=\Phi(-x)$. At a fraction $0<q<1$ of samples from arm one, put

$$
 V(q)=\frac{\sigma_1^2}{q}+\frac{\sigma_2^2}{1-q},
 \qquad R(q)=\frac1{2V(q)}.
$$

The ideal allocation $q_*$ minimizes $V$, with $V(q_*)=s^2$. We compare to this real-valued fraction even when $Tq_*$ is fractional.

**Theorem 1.** For each fixed pair of admissible variances and every $0<r<1/(2s^2)$, there is $\delta>0$ such that for each $0<\Delta<\delta$ and all sufficiently large $T$,

$$
 p(T,\Delta)\le \exp(-T\Delta^2r).
$$

This holds for either best-arm label and every mean pair at that gap. It implies the proposed inequality

$$
 \liminf_{\Delta\downarrow0}\frac1{\Delta^2}
 \liminf_{T\to\infty}\frac{-\log p(T,\Delta)}T
 \ \ge\ \frac1{2s^2}.
$$

**Theorem 2.** There are positive constants $C_c,\Delta_c$ depending only on the clipping bound such that for both orientations of the gap, every admissible variance pair, every $T\ge4$ and $0<\Delta\le\Delta_c$,

$$
 1\le\frac{p(T,\Delta)}{Q(\Delta\sqrt T/s)}
 \le 1+C_c\left(\Delta^2+\frac{\Delta}{\sqrt T}\right).
 \tag{1}
$$

Thus the error ratio tends to one as the gap vanishes, uniformly in the budget. For each sufficiently small **fixed** positive gap the budget-limit exponent also exists and equals $\Delta^2/(2s^2)$. The constants below are conservative. The result leaves larger gaps open.

The [Lean certificate](lean/Solution.lean) checks the probability bound in Theorem 1 from explicit prefix laws and the conditional allocation identity. Section 2 gives the link to independent Gaussian rewards. Theorem 2 is a written result. Its lower bound and the conditional normality argument come from [Wu and Zhou](https://arxiv.org/pdf/1811.12183v1#page=13). The upper bound needs control of rare allocation errors.

## 2. Probability inputs for Theorem 1

Generate both complete reward streams in advance. Whenever the rule chooses an arm, it reads the next unused reward from that stream. This has the required sequential law by independence. All decisions are measurable functions of finite prefixes and independent uniform variables. Given the history through $n$ including the observed rewards, the next arm-one indicator has conditional mean $w_{n+1}$. Equivalently, its integral over each history event equals the integral of $w_{n+1}$ there. The arm-two probability is $1-w_{n+1}$. Both probabilities are at least

$$
 a=\frac{c}{1+c},
$$

since the clipped standard deviations lie in $[\sqrt c,1/\sqrt c]$.

At every deterministic prefix length $k\ge1$, the centered average is normal with variance $\sigma_i^2/k$. For distinct arms any two such averages are independent. Moreover,

$$
 W_{i,k}=\frac{k\widehat v_{i,k}}{\sigma_i^2}\sim\chi^2_{k-1}.
$$

Indeed, apply an orthogonal change of coordinates to the first $k$ standardized rewards with first row $k^{-1/2}(1,\ldots,1)$. The joint density remains the product of standard normal densities. The first coordinate gives the standardized average and the other squared coordinates sum to $W_{i,k}$. For $k=1$ this is zero. Completing the square in the Gaussian integral gives the two moment generating functions

$$
 \mathbb E e^{\lambda(\bar X_{i,k}-\mu_i)}
 = e^{\lambda^2\sigma_i^2/(2k)},\qquad
 \mathbb E e^{uW_{i,k}}=(1-2u)^{-(k-1)/2}
$$

for every real $\lambda$ and $u<1/2$. This verifies the primitive probability laws used in the [formal statement](lean/Solution.lean#L1858-L1884). We will apply these facts to ordinary prefixes and take a union over possible lengths.

## 3. A fixed accuracy for the sampling fraction

Fix $0<\varepsilon\le1$ and $\varepsilon T\ge32$. Define

$$
 B=\lceil\varepsilon T/8\rceil,\quad
 \eta=c^3\varepsilon/100,\quad
 \kappa=\eta^2/32,\quad
 b=\min\{a^2\varepsilon/64,\kappa a\varepsilon/16,\varepsilon^2/32\}.
$$

Let $q=N_1(T)/T$. We claim

$$
 \Pr(|q-q_*|>\varepsilon)\le (6+4T)e^{-bT}.
 \tag{2}
$$

For each arm, the centered sum of the first $m$ post-initialization indicators minus their conditional probabilities is a martingale with increments of absolute value at most one. By Azuma the chance its magnitude exceeds $am/2$ at $m=B$ is at most $2e^{-a^2B/8}$. Here $B\le T-4$. Outside these exceptions, after the first $B$ randomized draws each arm already has at least $aB/2$ samples. Also, outside an event of probability at most $2e^{-\varepsilon^2T/32}$, the final arm-one centered sum has magnitude at most $\varepsilon T/4$.

At a deterministic prefix, Section 2 gives

$$
 \Pr\!\left(|\widehat v_{i,k}-\sigma_i^2|>c^2\varepsilon/100\right)
 \le \Pr(|W_{i,k}-k|>k\eta)\le 2e^{-\kappa k}.
$$

For the last inequality the bound exceeds one if $k\eta<2$. Otherwise the centered chi-square variable $W_{i,k}-(k-1)$ must have magnitude at least $k\eta/2$. Its log moment generating function is at most $2(k-1)u^2$ for $|u|\le1/4$, by expanding $-u-\log(1-2u)/2$ and bounding the series from degree two by $u^2/(1-2|u|)$. Use both signs of $u=\eta/8$. A union over the two arms and all integers $aB/2\le k\le T$, $k\ge1$, costs at most $4T e^{-\kappa aB/2}$.

Clipping cannot increase the deviation from the true variance. In the clipped interval the square root is $1/(2\sqrt c)$-Lipschitz. On the resulting square of standard deviations each partial derivative of $u/(u+v)$ has magnitude at most $1/(2\sqrt c)$. Hence on the good event every allocation probability after the first $B$ random draws is within $\varepsilon/4$ of its target. For arm one,

$$
 |N_1(T)-Tq_*|
 \le |2-4q_*|+B+T\varepsilon/4+T\varepsilon/4
 \le \varepsilon T.
$$

The initial imbalance is at most two, and $B\le\varepsilon T/8+1$. The two arm counts sum to $T$. Adding the three exception bounds gives (2).

## 4. Recommendation error and order of limits

Choose $0<r<R(q_*)$ and put $R_0=(r+R(q_*))/2$. By continuity choose $\varepsilon$ small enough that $R(q)\ge R_0$ whenever $|q-q_*|\le\varepsilon$ and $0<q<1$. Compute $b$ from this fixed choice.

For every deterministic pair of prefix lengths $k,T-k$ with $2\le k\le T-2$, the difference in means, oriented toward the better arm, is normal with mean $\Delta$ and variance $V(k/T)/T$. A Chernoff bound gives probability at most $\exp(-T\Delta^2R(k/T))$ of a nonpositive difference. On the good-allocation event an error requires this inequality for **some** pair in the chosen window. We sum unconditional probabilities over these pairs. This avoids assuming the terminal count is independent of the sample means.

For $0<\Delta<\sqrt{b/R_0}$, (2) now gives

$$
 \begin{aligned}
 p(T,\Delta)
 &\le (6+4T)e^{-bT}+(T+1)e^{-T\Delta^2R_0}\\
 &\le (7+5T)e^{-T\Delta^2R_0}
 \le e^{-T\Delta^2r}
 \end{aligned}
$$

for every sufficiently large $T$ at that fixed gap. Indeed $T\Delta^2(R_0-r)$ eventually exceeds $\log(7+5T)$. Take the lower limit in $T$, divide by $\Delta^2$, take the lower limit as the gap decreases to zero and let $r$ increase to $R(q_*)$. This proves Theorem 1.

## 5. A sharper comparison using the variance history

We now prove Theorem 2. The key observation is due to [Wu and Zhou, Lemma 4.1, Corollary 4.1 and Proposition 4.1](https://arxiv.org/pdf/1811.12183v1#page=13). In a Gaussian stream the mean of a fixed prefix of length $k$ is independent of the entire vector of empirical variances up to that length. To see this, subtract the final prefix mean from all $k$ observations. Every earlier sample variance is unchanged. The residual vector uses only the last $k-1$ coordinates of the orthogonal transformation in Section 2.

The event $N_1(T)=k$ can be tested with just the two variance histories through $k$ and $T-k$ and the independent allocation uniforms. Run the rule with these truncated streams. If it tries to read beyond either length, that terminal split is impossible. Otherwise the lengths sum to $T$ and the required split occurs. Thus conditioning on that event leaves the two corresponding sample means independent with their fixed-prefix normal laws. This step uses the fact that only variances enter the sampling decision. The terminal means tie with probability zero. Consequently

$$
 p(T,\Delta)=\mathbb E Q(y),\qquad
 y=\frac{\Delta\sqrt T}{\sqrt{V(q)}},\qquad
 x=\frac{\Delta\sqrt T}{s}.
$$

Put $D(q)=\sigma_1^2(1-q)+\sigma_2^2 q$. A direct expansion gives

$$
 \frac1{s^2}-\frac1{V(q)}
 =\frac{(q-q_*)^2}{D(q)}.
 \tag{3}
$$

This proves $0<y\le x$ and the lower bound in (1). The quadratic dependence is important. The square of a count fluctuation of order $\sqrt T$ costs only order $\Delta^2$ in the exponent.

With $\phi$ the standard normal density, the function $Q(u)-\phi(u)/(u+1)$ has derivative $-u\phi(u)/(u+1)^2$ and tends to zero at infinity. Thus $\phi(u)/Q(u)\le u+1$ for $u\ge0$. Integrating between $y$ and $x$ and applying (3),

$$
 \begin{aligned}
 \log\frac{Q(y)}{Q(x)}
 &\le \tfrac12(x^2-y^2)+x-y\\
 &\le \left(\tfrac12+\frac1x\right)(x^2-y^2)\\
 &\le K_c(\Delta^2+\Delta/\sqrt T)\, Z_T^2,
 \end{aligned}
 \tag{4}
$$

where $K_c=2/c^{3/2}$ and $Z_T=(N_1(T)-q_*T)/\sqrt T$. The last step uses $D(q)\ge c$ and $s\le2/\sqrt c$. To average (4) we need an exponential moment of $Z_T^2$ bounded uniformly in $T$.

## 6. Uniform control of the next sampling probability

Set $h=a/2$, $\beta=h^2c^4/8$ and $X_n'=\sqrt n\,|w_{n+1}-q_*|$ for $n\ge4$. For $u\ge0$ we prove

$$
 \Pr(X_n'>u)\le10e^{-\beta u^2},\qquad
 \mathbb E e^{\beta(X_n')^2/2}\le11.
 \tag{5}
$$

For $n>4$ the count of either arm has conditional probability sum, including its two initial draws, at least $2+a(n-4)\ge an$. The centered count argument gives

$$
 \Pr(N_i(n)<hn)\le e^{-a^2n^2/(8(n-4))}\le e^{-a^2n/8}.
$$

At $n=4$ the event is impossible. Thus except on an event of probability at most $2e^{-a^2n/8}$ both prefix lengths $k_i=N_i(n)$ are at least $hn$.

Write $Y_{i,j}=(X_{i,j}-\mu_i)/\sigma_i$, $G_{i,k}=\sum_{j\le k}Y_{i,j}$ and $H_{i,k}=\sum_{j\le k}(Y_{i,j}^2-1)$. Then

$$
 \widehat v_{i,k}=\sigma_i^2(1+H_{i,k}/k-G_{i,k}^2/k^2).
$$

Using the Lipschitz bounds of Section 3 and $\sigma_i^2\le1/c$ gives

$$
 X_n'\le\frac1{4c^2}\sum_{i=1}^2
 \left(\frac{\sqrt n\,|H_{i,k_i}|}{k_i}+
 \frac{\sqrt n\,G_{i,k_i}^2}{k_i^2}\right).
$$

For $0<u\le\sqrt n$, on the good-count event $X_n'>u$ therefore requires at least one of the following events on one of the two streams,

$$
 \max_{k\le n}|H_{i,k}|>hc^2 u\sqrt n,\qquad
 \max_{k\le n}|G_{i,k}|>hc\sqrt u\,n^{3/4}.
$$

The centered-square increment has log moment generating function at most $2\lambda^2$ for $|\lambda|\le1/4$ by the expansion in Section 3. Thus the nonnegative process $\exp(\lambda H_{i,k}-2k\lambda^2)$ is a supermartingale starting at one. Stopping at the first crossing or time $n$, with each sign of $\lambda=hc^2u/(4\sqrt n)$, bounds the first probability by $2e^{-\beta u^2}$. The same argument for the Gaussian sum uses log moment generating function $\lambda^2/2$ with unrestricted $\lambda$. Optimizing bounds the second probability by $2\exp(-h^2c^2u\sqrt n/2)\le2e^{-\beta u^2}$.

Including both arms and the count exception proves the tail bound in (5). For $u>\sqrt n$ the event is empty. Integrating the tail of $(X_n')^2$ against $(\beta/2)e^{\beta v/2}\,dv$ proves the moment bound. Taking maxima along the streams avoided a factor of $n$ that would have appeared in a union over lengths.

## 7. From count fluctuations to relative error

Let $I_j$ indicate a draw of arm one. Define

$$
 M_T=\sum_{j=5}^T(I_j-w_j),\qquad
 B_T=\frac1{\sqrt T}\sum_{n=4}^{T-1}|w_{n+1}-q_*|.
$$

The initial imbalance divided by $\sqrt T$ is at most one, so $|Z_T|\le1+|M_T|/\sqrt T+B_T$. Azuma gives $\Pr(|M_T|>u\sqrt T)\le2e^{-u^2/2}$ for $u\ge0$, hence $\mathbb E e^{M_T^2/(4T)}\le3$.

For $T>4$ let $H=\sum_{n=4}^{T-1}n^{-1/2}$ and $r_n=n^{-1/2}/H$. We have $H\le2\sqrt T$ and $B_T\le2\sum_n r_n X_n'$. Convexity and (5) imply

$$
 \mathbb E e^{\beta B_T^2/8}
 \le\sum_n r_n\mathbb E e^{\beta(X_n')^2/2}\le11.
$$

At $T=4$ both sums defining $B_T,M_T$ are zero. The weights are deterministic, so this estimate needs no independence across rounds. Set $\gamma=\min(1/24,\beta/48)$. Cauchy–Schwarz gives

$$
 \begin{aligned}
 \mathbb E e^{\gamma Z_T^2}
 &\le e^{3\gamma}
   \big(\mathbb E e^{6\gamma M_T^2/T}\big)^{1/2}
   \big(\mathbb E e^{6\gamma B_T^2}\big)^{1/2}\\
 &\le e^{3\gamma}\sqrt{33}=J_c.
 \end{aligned}
$$

Choose $\Delta_c=\min(1/2,\gamma/K_c)$. If $0<\Delta\le\Delta_c$, then $\lambda=K_c(\Delta^2+\Delta/\sqrt T)\le\gamma$. The convexity inequality

$$
 e^{\lambda z}\le1+(\lambda/\gamma)(e^{\gamma z}-1)
$$

applied at $z=Z_T^2$ turns (4) into (1), with $C_c=(J_c-1)K_c/\gamma$. Finally $Q(x)\le e^{-x^2/2}$ by Gaussian Chernoff and $Q(x)\ge\phi(x)/(x+1)$ by Section 5. At each fixed gap in the stated range, taking logarithms in (1) and dividing by $T$ therefore gives the claimed exact exponent.

Clipping is what produced a positive lower bound on the assignment probabilities. Letting $c$ decrease with the budget would change the count estimates and the constants in (1). The [comparison with previous work](review/literature.md) explains why this matters for other allocation rules.
