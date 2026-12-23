# Paid observations without a minimum context probability

Yes. For the [specified finite-support problem](../../../questions/FRL-520/v1), the following candidate rule has expected regret including query fees
$$
O_{K,d,B,c,\Delta}(\log(2T))\quad\text{in the stochastic model},
\qquad
O_{K,d,B,c}(T^{2/3})\quad\text{against an oblivious adversary}.
$$
The constants are independent of the support size and its smallest probability. **The stronger result in §§7–10** has a stochastic bound polynomial in $d,K,B$ with gap dependence $\Delta^{-2}$ and a genuinely local variance calculation. It needs at most $dK(K-1)$ auxiliary two-arm comparisons. The simpler construction in §§1–6 develops the common ingredients and incurs a larger constant. Both use polynomially many operations per round. Both modify the source's updates. The lower bounds in §11 explain the two horizon exponents and the gap dependence for fixed positive price.

Assume $K\ge2$ and $d\ge1$. For one arm play it without queries. Write $S$ for the known support, $\Sigma$ for its second moment and $\|x\|_*^2=x^\top\Sigma^{-1}x$. The quantity $B$ in the question equals $\max_{x\in S}\|x\|_*^2$ by Cauchy–Schwarz, so $B\ge d\ge1$. Every true mean parameter has $\|\theta_{t,a}\|_\Sigma\le1$, by averaging the squared loss over $S$.

## 1. Play and estimates

Use the source's FTRL rule with half-Tsallis entropy
$$
H(p)=2(\sum_a\sqrt{p_a}-1),\quad
\Phi_\beta(L)=\min_{p\in\Delta_K}\{\langle p,L\rangle-\beta H(p)\}.
$$
At every round and point $x$ put $L_{t,a}(x)=\sum_{s<t}\langle x,\widehat\theta_{s,a}\rangle$ and play the unique minimizer $\pi_t(x)$ at the observed context. The initial coefficient is $\beta_0=(32B)^2$. No history is erased. Write $g_t(x)$ for the difference of the two smallest entries of $L_t(x)$, counted with multiplicity.

For each arm choose a predictable query probability $p_{t,a}(x)>0$ as specified below. Given the context, use independent coins for the queries, independently of the sampled action. Use exactly
$$
M_{t,a}=\mathbb E_D[p_{t,a}(X)XX^\top],\qquad
\widehat\theta_{t,a}=\mathbf1_{\{a\in O_t\}}M_{t,a}^{-1}X_tY_t(a).
$$
The conditional mean assumption implies unbiasedness given the past, even when evaluating the linear estimate at a point outside the support. Only actual support points are queried.

## 2. A bounded calibration period

Query all arms and keep $\beta=\beta_0$ for at most $W=\lfloor T^{2/3}\rfloor$ rounds. Let $h_0=\lceil\log_2(2T)\rceil$, $m=4(h_0+d+K)$, and
$$
R_j=B\sqrt{2dm/j}.
$$
After $j\ge h_0$ calibration rounds compute the minimum second-best gap $G$ over $S$ for the **average** estimated losses. End calibration if $G>4R_j$. If calibration reaches its cap without such a certificate, use no auxiliary points in the continuation. Every warm-up action still uses the FTRL rule above.

With a certificate set $r=\min(1,G/(8B))$. Build mutually orthogonal vectors $v_1,\ldots,v_d$ in the inner product for $\|\cdot\|_*$. At each step pick a support point whose residual after orthogonal projection on the previous span has greatest squared norm, and take that residual. The expected squared residual under $D$ equals the remaining dimension, by whitening, so $1\le\|v_i\|_*\le\sqrt B$. Write $x=\sum_i\alpha_i(x)v_i$. All coordinates are bounded in absolute value by $\sqrt B$.

Greedily select centers from $S$, adding a point if its coefficient vector is at $\ell_1$ distance greater than $r$ from all previous centers. For each center $z$ put the $2d$ auxiliary points $z\pm r v_i$ in $V$. The set $V$ has size at most
$$
2d(2+2d\sqrt B/r)^d
$$
by partitioning the coefficient cube into boxes of side at most $r/d$. It also has size at most $2d|S|$. Every support point in a center's cluster is a convex combination of its auxiliary points, since their hull is a translated $\ell_1$ ball in coefficient coordinates. All auxiliary points have $\|x\|_*\le2\sqrt B$.

### What calibration establishes under stochastic losses

Except with probability $1/T^2$, every tested average predicts every support arm within $R_j$ of truth. To see this, take any orthonormal basis for $\|\cdot\|_*$. On each unit direction the full-observation inner product is bounded in absolute value by $\sqrt B$. Conditional Hoeffding on each coordinate gives deviation at most $\sqrt{2Bm/j}$ except with probability $2e^{-m}$. With adaptive stopping, use increments times the predictable indicator that calibration is still running, and test only while all $j$ increments were taken. A union bound over $dKT$ choices and Cauchy–Schwarz yield the claimed event, with no factor $|S|$.

On that event $|G-\Delta|\le2R_j$ since each order statistic is Lipschitz in maximum norm. At certification $G/2\le\Delta\le3G/2$, so $r\ge\Delta/(12B)$. The true best arm at each center stays the unique best at every auxiliary point of that center and throughout its cluster. Each pairwise true gap from the optimum falls by at most $2r\sqrt B\le G/4$, so the new margins are at least $G/4\ge\Delta/6$.

Furthermore if calibration is still running when $j\ge h_0$ and $j>72B^2dm/\Delta^2$, then $R_j<\Delta/6$ and the test necessarily succeeds. Thus good calibration histories have length $O_{K,d,B,\Delta}(\log(2T))$. If the cap binds on such a history without a certificate, $T^{2/3}$ itself is at most this order plus one. In that case the general continuation bound below suffices.

## 3. Continuation rule

Let $U=S\cup V$ with $V=\varnothing$ in the uncertified case. In any continuation round use
$$
g=\min_{x\in U}g_t(x),\quad s=\beta+g,\quad u=\frac{\beta}{s}.
$$
Take $\lambda$ in $[1/\sqrt s,2/\sqrt s]$, set $h=\lambda+1/\beta$ and $b=uh$. Query locally with probabilities
$$
p_{t,a}(x)=\min\left\{1,32B b\left(1+
\frac{\beta}{\beta+L_{t,a}(x)-\min_j L_{t,j}(x)}\right)\right\}.
$$
After the round increase $\beta$ to $\beta+h$. All choices use prior estimates. This uses the known scale bound on loss estimates, without knowing the regime, gap or the optimal arm. The fixed positive price enters the constants. Multiplying the local surcharge by $1/(1+c)$ is also valid.

The common lower bound $\rho=\min(1,32B b)$ is at least $b$ and at least $32B/s$. Indeed $h\le3/\sqrt\beta\le1$, $b\ge u/\beta=1/s$ and $\beta\ge(32B)^2$. The paid cost conditional on the past is at most $64cKB b$. For $x\in U$ write $Z_a=x^\top\widehat\theta_{t,a}$. From $M_{t,a}\succeq\rho\Sigma$ and bounded observations,
$$
|Z_a|\le 2B/\rho\le s/16,\qquad
\mathbb E_t[Z_a^2]\le x^\top M_{t,a}^{-1}x\le 4B/\rho.
$$

## 4. Regret at any one evaluation point

For any fixed $x\in U$, given the calibration history, the FTRL argument controls the expected regret at $x$ against any fixed arm. This virtual evaluation uses the same estimates as the actual learner. The following bounds hold simultaneously as deterministic inequalities conditional on the pre-round history.

For $p=\nabla\Phi_\beta(L)$ the first-order condition gives
$$
p_a=\frac{\beta^2}{(\nu+L_a-\min_j L_j)^2},
\qquad \beta\le\nu\le\beta\sqrt K .
$$
Existence and uniqueness follow from the decreasing sum of these terms on $\nu>0$, and the infinite entropy slope excludes zero coordinates. Put $q=\nabla\Phi_{\beta+h}(L+Z)$, $r_i=\sqrt{p_i}$, $v_i=\sqrt{q_i}$ and $M=\|Z\|_\infty$. Fix a minimizing arm $j$ of $L$, breaking ties arbitrarily. For $i\ne j$, $r_i\le u$. The new score of $i$ exceeds the new minimum by at least $L_i-L_j-2M\ge g-s/8$. Thus $v_i\le 2\beta/(7s/8)\le3u$. This argument covers a change of leader. It gives $H(q)\le6Ku$.

The first-order condition $L_i+\nu-\min L=\beta/r_i$ implies the following exact identity. Expand the squares and use $\sum p_i=\sum q_i=1$.
$$
\langle q,L\rangle-\beta H(q)-\Phi_\beta(L)
=\beta\sum_i\frac{(v_i-r_i)^2}{r_i}.
$$
In particular the potential increment, measured against the linearized loss, satisfies
$$
\begin{aligned}
\langle p,Z\rangle-\Phi_{\beta+h}(L+Z)+\Phi_\beta(L)
&= hH(q)+\sum_i\left[(r_i^2-v_i^2)(Z_i-Z_j)
-\frac{\beta}{r_i}(v_i-r_i)^2\right]\\
&\le 6Kuh+\frac{16K u^3}{\beta}M^2.
\end{aligned}
$$
The term for $j$ is nonpositive. For all other indices, completing a square bounds each summand by
$r_i(r_i+v_i)^2(Z_i-Z_j)^2/(4\beta)\le16u^3M^2/\beta$.
Now $\mathbb E_t M^2\le \sum_i\mathbb E_t Z_i^2\le 4KB/\rho$. The second term in the bound therefore has conditional mean at most
$$
64K^2 B\, u^3/(\beta\rho)\le64K^2B\, b
$$
because $\rho\ge b=uh$ and $h^2\ge u/\beta$. No independence of feedback across arms is required. Stability, the regularization change and the price are all covered by a constant times $b$.

Summing the potential differences and using predictive unbiasedness yields, for each evaluation point $x$ and arm $i$,
$$
\mathbb E\sum_{\text{post}}\langle\pi_t(x)-e_i,\ell_t(x)\rangle
\le L_0+C_1\,\mathbb E\sum_{\text{post}} b_t ,
\quad L_0=4Bj_0+2\beta_0\sqrt K,\quad C_1=64K^2B+6K ,
$$
conditionally on the calibration history of length $j_0$. The end potential is at most the chosen arm's cumulative estimate. The start potential is at least the smallest initial cumulative estimate minus $2\beta_0\sqrt K$. Each calibration estimate at $x$ has magnitude at most $2B$, explaining the initial range term. There is no switch to a biased estimator after the test.

## 5. Horizon bounds

Write $Q=\sum_{\text{post}}b_t$. Pathwise $Q\le\sum h_t\le\beta_{\rm end}$ and $(\beta+h)^{3/2}-\beta^{3/2}\le 7$ by the mean value theorem and $h\le3/\sqrt\beta$. Thus $Q=O_B(T^{2/3})$. Averaging the previous bound over real contexts against the fixed hindsight comparator, adding post-calibration fees and $(2+cK)j_0$ for calibration, proves the adversarial guarantee. The bound holds conditionally for any calibration history, since the adversary is oblivious.

For every $0<\varepsilon\le1$ the deterministic inequality
$$
Q\le\varepsilon\sum u_t^2+\frac{18}{\varepsilon^2}
\log(\beta_{\rm end}/\beta_0)
$$
follows by splitting at $u\beta=9/\varepsilon^2$. Above the threshold $h/u\le2/\sqrt{u\beta}+1/(u\beta)\le\varepsilon$. Below it $uh\le9h/(\varepsilon^2\beta)$. Use $h/\beta\le2\log(1+h/\beta)$.

Now condition on any good certified stochastic calibration history. For a point attaining $g$, let $a^*$ be its true best arm. There exists $i\ne a^*$ with $L_i-L_{a^*}\le g$. If this point is real, linearity and the common true best arm on its surrounding hull give an auxiliary vertex $v$ with the same inequality and the same best arm. If already auxiliary, use that point itself. At $v$, either $\pi_{a^*}<1/2$ or
$$
\frac{1}{\sqrt{\pi_i}}\le\sqrt2+g/\beta\le\sqrt2/u.
$$
In either case the probability of choosing a suboptimal arm at $v$ is at least $u^2/2$. Since all vertex margins exceed or equal $\Delta/6$, the **sum** of the vertex regrets in this round is at least $\Delta u^2/12$. The witness can change every round. All vertices were fixed at calibration time.

Consequently
$$
\mathbb E\sum u_t^2\le \frac{12|V|}{\Delta}(L_0+C_1\mathbb E Q).
$$
Use $\varepsilon=\min(1,\Delta/(24|V|C_1))$ in the analysis alone. Absorb half the expected $Q$ onto the left. The uniform vertex count and logarithmic calibration length imply $\mathbb E Q=O_{K,d,B,\Delta}(\log(2T))$. Apply the same potential estimate on real contexts and include costs. Good histories that hit the cap without certification were handled above. Bad calibration histories contribute at most $(2+cK)T/T^2$ since actual regret is bounded. The good-history tests concern only the observed prefix under the fixed stochastic instance, so conditioning on such a prefix does not select future observations.

## 6. Exact arithmetic

All matrix operations, projection steps, minima, greedy covering and probability computations require only polynomially many real arithmetic operations and comparisons on the support. The calibration test uses squares. The cap is tested as $j^3\le T^2$. The integer $h_0$ can be obtained by doubling a counter once per calibration round, as no earlier certification is attempted.

To choose $\lambda$ without extracting square roots, keep $1\le\lambda^2s\le4$ by doubling or halving. Initialize at $1/(32B)$ and track $s$ for real points throughout calibration. Each calibration update changes the minimum gap by at most $2B$. At insertion the virtual gaps are at least $3/4$ of the certified minimum cumulative gap. Indeed every calibration estimate on a residual vector has magnitude at most $B$, so a shift by $r v_i$ changes an average pairwise difference by at most $2Br\le G/4$. Subsequent changes to $s$ have ratios between $7/8$ and $1+1/8+h/\beta<2$. Only a constant number of dyadic corrections is needed per round.

For completeness, exact categorical sampling also admits a polynomial arithmetic implementation with the standard uniform random draw. Let $d_a=L_a-\min L$, $P(z)=\prod_a(z+d_a)^2$, $Q(z)=P(z)-\beta^2\sum_a P(z)/(z+d_a)^2$. Each quotient is a polynomial product. The normalization multiplier is the unique positive root of $Q$. For a uniform draw $U_0$, compare each cumulative probability to it by the sign at this root of
$$
R_i(z)=\beta^2\sum_{a\le i}P(z)/(z+d_a)^2-U_0P(z).
$$
For any polynomial $R$, the sum of signs over distinct positive real roots of $Q$ equals half the sum of the two signed-root queries with weights $z^2 R$ and $zR$. The root at zero drops out and negative roots cancel. A signed-root query is the signature of the symmetric trace form for multiplication by the weight in $\mathbb R[z]/Q$. To see this, decompose by coprime real factors. On a real root factor of multiplicity $m$, the trace of multiplication equals $m$ times evaluation, giving one signed square or zero. A conjugate pair gives a complex evaluation plane with equally many positive and negative directions when nonzero. Nilpotent directions lie in the radical. Matrices of multiplication use polynomial remainders of degree below $2K$, and signatures use symmetric elimination. Thus this method uses polynomially many field operations and comparisons, without an oracle for algebraic roots. Exact importance weights involve only the query probabilities, never the FTRL action probabilities.

This first proof uses the specified finite-support model and a fixed positive gap for the stochastic guarantee. Its constant can grow exponentially in dimension. The next construction removes that dependence. Neither argument gives a continuous-context margin theorem.

## 7. Polynomial dependence via two-arm comparisons

We now replace the covering construction and the query rule. The key is that one near tie in a full score vector needs only one pair of arms as evidence. A synthetic point can therefore be certified for **one comparison**. It need not have the same best arm as a nearby real context among all $K$ arms.

Keep the exact estimates, FTRL action rule, $\beta_0$, calibration cap, $h_0,m,R_j$ and $G$ of §§1–2. Put $J=d+1$. The new stopping test is
$$
G>4 J R_j .
$$
With no certificate at the cap, take an empty list of comparisons. Otherwise form the following list $V$ once, based exclusively on the prefix. Outside the support we never play or query.

### Build the comparison list

Use the residual vectors $v_i$ of §2. In fact $|\alpha_i(x)|\le1$ for every $x\in S$. The residual of $x$ at step $i$ has norm at most $\|v_i\|_*$ by the maximization, and its inner product with $v_i$ equals that of $x$ with $v_i$. Divide by $\|v_i\|_*^2$.

For an unordered pair, order its labels as $a,b$ by a fixed convention. Let $f$ be the estimated average **parameter** of $b$ minus that of $a$ over calibration. Write $f(x)=x^\top f$. Retain the pair if $\max_{x\in S}|f(x)|\ge G$. At least one pair qualifies. Define
$$
D_f=f^\top\Sigma f,\qquad z=G\Sigma f/D_f,\qquad
P_f v=v-f(v)\Sigma f/D_f.
$$
Here $D_f>0$ by positive definiteness. Since $\sqrt{BD_f}\ge G$, $\|z\|_*=G/\sqrt{D_f}\le\sqrt B$. The map $P_f$ is the orthogonal projection for $\|\cdot\|_*$ onto the kernel of $f$. For each $1\le i\le d$ append both comparisons
$$
(v,a,b),\qquad v=\frac{z\pm d P_f v_i}{J}.
$$
The list has $m_V\le dK(K-1)$ entries, counting multiplicities. Each satisfies $\|v\|_*\le\sqrt B$ and $f(v)=G/J$. Each comparison uses a separate **two-arm** FTRL calculation at $v$ with the same coefficient and cumulative parameter estimates. The intended better arm at $v$ is always $a$. This ordering is attached to that comparison only.

### A pathwise lower bound on all real second gaps

For a comparison index $v$ with labels $a,b$, write $D_t(v)=L_{t,b}(v)-L_{t,a}(v)$. In a post-calibration round set
$$
g=\min_{v\in V}[D_t(v)]_+,
$$
and define $g=0$ if the list is empty. Use $s,u,\lambda,h,b_t$ as in §3 with this $g$, writing $b_t=uh$ to distinguish the budget from the arm label.

For every real support point $x$,
$$
g\le g_t(x)
$$
on **every** history. To prove this let $A$ be the best arm at $x$ by the calibration estimates. There exists $I\ne A$ with $L_{t,I}(x)-L_{t,A}(x)\le g_t(x)$, using the runner-up if $A$ is still the best, and a leader otherwise. Its comparison pair was retained. Choose $\sigma\in\{1,-1\}$ so $\sigma f(x)$ is the positive calibrated gap of $I$ from $A$. Then
$$
0<\eta=G/(\sigma f(x))\le1,\qquad
y=\eta\sigma x=z+\sum_i \eta\sigma\alpha_i(x)P_f v_i .
$$
The coefficient vector on the right has $\ell_1$ norm at most $d$. Thus $y/J$ is a convex combination of this pair's $2d$ comparison points. At that combination the current signed comparison score is
$$
\frac{\eta}{J}(L_{t,I}(x)-L_{t,A}(x))\le g_t(x).
$$
Some comparison score is at most $g_t(x)$. Taking its positive part preserves this inequality. This is why a signed score is used before clipping. An absolute value in the rule could lose a badly inverted comparison.

### Statistical effect

On the same simultaneous coordinate concentration event as §2, every point of norm at most $\sqrt B$ has each arm error at most $R_j$ at every tested time. This bound covers the random list constructed at stopping. Every comparison has true gap at least
$$
G/J-2R_j\ge G/(2J)\ge\Delta/(3J).
$$
Here $\Delta\le G+2R_j\le3G/2$. On the same event the test succeeds by the first tested $j>72J^2B^2dm/\Delta^2$ if calibration lasts that long. Indeed $R_j<\Delta/(6J)$ suffices. No calibration assumption is used in the adversarial bound.

## 8. The local query and its two variance bounds

Let $j$ be a minimizing arm at a real context $x$. Write $d_i(x)=L_{t,i}(x)-L_{t,j}(x)$ and put
$$
w_i(x)=\frac{\beta}{\beta+\max\{g_t(x),d_i(x)\}}.
$$
Every $w_i(x)\le u$, with $w_i(x)\le w_j(x)$. For the set $V_i$ of comparisons using arm $i$ and $k_v(x)=x^\top\Sigma^{-1}v$, buy feedback with probability
$$
p_i(x)=\frac{32B}{s}
+b_t\,\max\left\{
   \left(\frac{w_i(x)}{u}\right)^3,
   \ \max_{v\in V_i}\frac{k_v(x)^2}{B}
\right\}. \tag{7}
$$
Use zero for an empty inner maximum. The rule has one shared time scale. It requires only local score weights and the precomputed comparison projections to evaluate the query at $x$. As in the source, exact computation of each $M_{t,i}$ uses expectations over the known law.

Since $|k_v(x)|\le B$, $B\ge1$, $b_t\ge1/s$ and $b_t\le3/\sqrt\beta$, the price per round is at most $33cKB b_t$ in conditional expectation. The probabilities are at most $32B/\beta+3B/\sqrt\beta\le1/8$ and strictly positive. From the first term of (7), $M_{t,i}\succeq(32B/s)\Sigma$. It follows that all real and comparison estimates obey $|Z_i(x)|\le s/32$. No assumption $p_i(x)\ge b_t$ is needed.

The remaining terms in (7) play different roles. Write $M_i=M_{t,i}$.

**Individual comparisons.** For any $v\in V_i$, $k_v(x)^2\le Bp_i(x)/b_t$. For any vector $q$, the identity $v=\mathbb E_D[k_v(X) X]$ and Cauchy–Schwarz give
$$
(v^\top q)^2\le\frac{B}{b_t}\,q^\top M_i q.
$$
In particular $\mathbb E_t Z_i(v)^2\le v^\top M_i^{-1}v\le B/b_t$. This suffices for §4 at every comparison separately with two arms and the **effective** variance parameter $b_t$. The magnitude bound came from a different inequality.

**Real contexts on average.** With $X$ an independent evaluation context, $w_i(X)^3\le u^3 p_i(X)/b_t$. Therefore
$$
\mathbb E_D[w_i(X)^3 \mathbb E_t Z_i(X)^2]
 \le \frac{u^3}{b_t}\mathbb E_D[p_i(X)X^\top M_i^{-1}X]
 =\frac{d u^3}{b_t}. \tag{8}
$$
The last equality is the trace of $M_i^{-1}M_i$. The inner expectation uses a fresh observation round at its own random context. Confusing it with playing at the test context would yield a different conditional moment.

## 9. Local stability and regret

The expansion in §4 applies at $x$. For $i\ne j$, the old and next fitted square roots satisfy $r_i\le w_i(x)$ and $v_i\le 3w_i(x)$. For the latter use $2\|Z(x)\|_\infty\le(\beta+d_i(x))/8$ in the same score comparison. These $v_i$ denote square roots, unrelated to the basis vectors of §7. Suppress $x$ in the next display. Completing a square as before gives
$$
\begin{aligned}
 (r_i^2-v_i^2)(Z_i-Z_j)-\beta(v_i-r_i)^2/r_i
 &\le 4 w_i^3 (Z_i-Z_j)^2/\beta\\
 &\le 8(w_i^3 Z_i^2+w_j^3 Z_j^2)/\beta .
\end{aligned}
$$
The leading arm's original summand is nonpositive. Summation bounds the stability term by $(8K/\beta)\sum_i w_i^3 Z_i^2$. Equation (8), $u^3/(\beta b_t)\le b_t$ and the same entropy bound as §4 give a conditional bound $(8K^2 d+6K)b_t$ after averaging over the real context. Summing the potential differences over time and integrating over $D$ works with any fixed comparator map $x\mapsto a(x)$. It needs no union bound over the support. In particular, the distribution-averaged estimated advantage has exactly the conditional mean of the actual learner's excess loss, since its action distribution is predictable as a function of $x$.

At each auxiliary point use §4 directly with $K=2$, the two signed score entries and the comparison variance bound in §8. The local gap $|D_t(v)|$ is at least $g$, so the hypotheses for that calculation hold. The coefficient is $C_V=256B+12$. Use the common initial bound $L_0=4Bj_0+2\beta_0\sqrt K$ for both types of evaluation.

Set $C_R=8K^2d+6K+33cKB$. The regret, conditional on a calibration history, is bounded above by
$$
 (2+cK)j_0+L_0+C_R \mathbb E[Q\mid\text{prefix}].
$$
The deterministic growth estimate in §5 gives the desired adversarial bound including the case where the list is empty. On a good certified stochastic prefix, some comparison has signed score $D_t(v)\le g$. By §5 its mistake probability is at least $u^2/2$. All comparison regrets are nonnegative. Hence
$$
\frac{\Delta}{6J} \mathbb E\sum_{\text{post}} u_t^2
 \le m_V(L_0+C_V\mathbb E Q)
$$
with expectations conditional on that prefix. Take $\varepsilon=\Delta/(12Jm_VC_V)\le1$ in §5. Since $\beta_{\rm end}/\beta_0\le1+T$, the result is
$$
 \mathbb E Q\le L_0/C_V
     +36(12Jm_V C_V/\Delta)^2\log(1+T).
$$
Both the calibration length on good histories and the right side are polynomial in $K,d,B$ times $\Delta^{-2}\log(2T)$. If the cap binds without certification, then $T^{2/3}\le j_0+1$ and the adversarial bound supplies this order as well. Bad prefixes are handled as in §5. In particular the total stochastic bound is
$$
 O\!\left((1+c)\operatorname{poly}(K,d,B)\Delta^{-2}\log(2T)\right).
$$
All conditional estimates involve integrable quantities. For example $g$ is at most the real minimum gap, the absolute new score increments are bounded by $s/32$ and $\beta$ grows by at most one. Thus for a fixed horizon the scores are bounded even pathwise by a finite geometric sequence. None of the constants in the rate uses this coarse integrability bound.

## 10. Computational conventions for the stronger rule

The calibration and exact categorical sampler of §6 still apply. During calibration track the dyadic scale for $\beta+\min_{x\in S}g_t(x)/J$. On certification every newly formed signed comparison has cumulative score exactly $j_0G/J$, so the tracked value is the desired one. Without certification start at $1/(32B)$ for $g=0$. In continuation the positive part and minimum are Lipschitz in sup norm, so $g$ changes by at most $s/16$ and $s$ stays within a factor two of its previous value. The projection and all local weights are rational operations and comparisons. The list and its projections cost polynomially many operations, even in their worst case. The exact-IW matrices are the only full-distribution expectations needed in continuation. No enumeration of an exponential covering or knowledge of the true gap is required.

## 11. Lower bounds on the horizon and gap dependence

Here are elementary comparisons to distinguish the rate claim from dimension optimality. They are standard change-of-measure arguments. Play never reveals an additional observation in these examples.

Take $D$ uniform on the $d$ coordinate vectors, so $B=d$. Fix $0<\Delta\le1/2$. At each context arm 1 has mean loss zero, all other arms mean $\Delta$. Use independent $\{-1,1\}$ feedback with these means. For each context and each other arm there is an alternative changing just that pair to $-\Delta$. All instances have minimum gap $\Delta$. For a learner with logarithmic regret on each, let $E$ be the event that the changed arm is played at that context fewer than $T/(2d)$ times. On the base instance $P(E)\to1$ by Markov's inequality. On the alternative, the count of visits to that context is at least $3T/(4d)$ except with exponentially small probability. Missing at least $T/(4d)$ optimal plays has probability $O(\log T/T)$ by Markov's inequality. Thus $Q(E)=O(\log T/T)$ on that alternative.

If $N$ counts queries of this pair, transcript relative entropy is $\mathbb E_P N$ times $\Delta\log((1+\Delta)/(1-\Delta))$ by conditioning round by round. Binary data processing bounds this from below by $P(E)\log(1/Q(E))-\log 2$. Summing over the finitely many alternatives yields
$$
\liminf_{T\to\infty} R_T^{\rm base}/\log T
 \ \ge\ \frac{c\,d(K-1)}{\Delta\log((1+\Delta)/(1-\Delta))}.
$$
Since the denominator is at most $4\Delta^2$, the inverse-square gap power cannot generally decrease at fixed positive price.

For a worst-case horizon bound take $d=1,K=2$ and $\Delta=(c/T)^{1/3}\le1/2$. If the expected count of arm 2 queries under the base law exceeds $1/(32\Delta^2)$, query cost alone gives at least $c^{1/3}T^{2/3}/32$. Otherwise the two transcript laws have relative entropy at most $1/8$, hence total variation at most $1/4$. Across the two laws the sum of expected wrong-action counts is at least $3T/4$ by applying total variation to each play. The larger regret is at least $3\Delta T/8$. The fixed mean losses in both laws are admissible oblivious sequences. These arguments do not claim sharp $K,d,B$ or price dependence of the upper bound.
