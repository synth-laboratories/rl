# A transport bound below 0.607 for exact sequential calibration

The resulting interval for the minimax exponent of **unbinned** binary calibration is
\[
  0.58008 < \gamma^\star \le \frac{125}{206}=0.6067961165\ldots .     \tag{1}
\]
The lower bound is [Noarov's Theorem 1.7](https://arxiv.org/pdf/2612.31356v1#page=18). The upper endpoint improves $200/329$ there by $75/67774$. The change is a new volume and a new rule for transporting intervals in the rank game. The reduction back to calibration, including equality of the adaptive and oblivious exponents, is Noarov's. We do not determine the exact exponent. In particular (1) still permits $3/5$.

There is a reason to look beyond optimizing this type of transport to settle the question. We also prove a limitation, uniform in the degree of homogeneity. For the class of endpoint updates specified below, the exponent obtained by the power-volume and leaf argument is **strictly greater** than $5000/8259>0.6054$. This restriction on the method gives no lower bound on the calibration error itself.

## The interface with the rank game

We use [Noarov, Sections 5.1 to 5.4](https://arxiv.org/pdf/2612.31356v1#page=53). To make the change of constants checkable, we spell out the interface. The ranks are $1,\ldots,n$. A hidden prefix $V$ is sampled with law $\lambda$ on nonempty rank strings of length at most $h$. An ordinary extension of a prefix appends arbitrary ranks. A positive extension appends only strictly larger ranks than the last rank of the prefix. A negative extension uses strictly smaller ranks. Each convention includes the prefix itself. Let $H_0,H_+,H_-$ be the maximum conditional entropies of $V$ given a random extension of the corresponding kind, optimized separately. Put $H=(H_++H_-)/2$. For a prefix $u$ of positive mass let $m_j(u)$ be the total mass of proper extensions of kind $j$.

On a string, scan its positive-mass prefixes of kind $j$ in order of increasing length. At $u$ stop with probability $\lambda(u)/(\lambda(u)+m_j(u))$. Write $r_j(v)$ for the probability of stopping at $v$ on input $v$ and $p(v)=r_+(v)r_-(v)$. Let $D_0$ denote the positive-mass prefixes with no positive-mass proper ordinary extension.

Our transport uses a continuous strictly increasing distribution function $F$ on $[0,1]$ with $F(0)=0$ and $F(1-z)=1-F(z)$. Write $L_M(A)=M^s F(A/M)$ and $a=s\beta$, with $s,a>0$. For each $D\ge0,b\ge1$, we require a single map taking $0\le A\le\min(M,D)$ on an interval of length $M>0$ to a new distance $\widetilde A$ on an interval of length $M+\Delta$, with $\Delta=(b-1)D$.

* The displacement belongs to $[0,\Delta]$.
* The map is nondecreasing in the pair $(M,A)$ for the product order.
* For two positions at the same length, $A_1\le A_2$, we have
\[
 L_{M+\Delta}(\widetilde A_2)-L_{M+\Delta}(\widetilde A_1)
 \ \ge\ b^a \big(L_M(A_2)-L_M(A_1)\big).                 \tag{2}
\]

These are the conditions of Lemma 5.5 with the volume and power replaced. They imply
\[
 \sum_{v\in D_0}\lambda(v)p(v)^{-\beta}\le n^{1/s}.       \tag{3}
\]
Here is the bookkeeping. Start each prefix with length one and the subinterval between the two successive $F$-quantiles for its last rank. Process nonleaves in increasing length of the string. For each sign with $m_\sigma(u)>0$, take $D$ to be the gap from the subinterval for $u$ to the right end for $+$ or to the left end for $-$. Take $b=1+\lambda(u)/m_\sigma(u)$ and apply the same update to both endpoints of every proper extension of this kind, measuring from that end.

Both endpoints lie within $D$ by the order argument in the proof of Lemma 5.3. For example, for a positive extension, all earlier positive records of $u$ survive. The only losses are a final segment of negative records, whose ranks decrease with time. Before the first loss the two intervals had equal lengths and underwent identical maps, preserving their order from both ends. After that loss every common update is positive and preserves the order from the right since the extension has at most the length of $u$. A missed update can only increase the distance of the subinterval for $u$ from the right end. Reflection covers the other sign.

Each sign spends $m_\sigma(u)\Delta=\lambda(u)D$ in weighted length. The two gaps sum to at most the length removed at $u$ before weighting. Thus the leaf lengths satisfy $\sum_{v\in D_0}\lambda(v)M_v\le1$. Reflection preserves volumes, and (2) multiplies the initial volume $1/n$ by at least one factor $b^a$ per continuation in the two scans. At a leaf the final stops are certain, so $M_v^s\ge p(v)^{-a}/n$. Taking roots proves (3).

Now maximize $2\beta H-H_0$ over these laws. By [equations (40) and (41) and Lemma 5.2](https://arxiv.org/pdf/2612.31356v1#page=56), on each positive-mass leaf we have
\[
 e^{2\beta H-H_0}=r_0(v)p(v)^{-\beta},
 \qquad \sum_{v\in D_0}\lambda(v)/r_0(v)=1 .
\]
Averaging and applying (3) gives $2\beta H\le H_0+(\log n)/s$ for all laws. By Theorem 5.1 and $H_0\le\log h$,
\[
 W_{\rm pre}(n,h)\le\min\{n,n^{1/(2a)}h^{1/(2\beta)}\}.
\]
For $a\ge1/2$ and $1/\beta\ge 1+1/(2a)$, [Corollary 2.8, equation (9)](https://arxiv.org/pdf/2612.31356v1#page=28) and Theorem 1.6 give
\[
 \gamma^\star\le\Gamma(s,a)=\frac{2}{2+(2a-1)/s}.           \tag{4}
\]
We achieve $s=4,\ a=773/250,\ \beta=773/1000$. The exponents on $n,h$ are $125/773,500/773$, respectively. They meet the interpolation condition, and (4) gives (1).

## A differential test

Choose $F$ with density $f$ continuous on $[0,1]$, positive and continuously differentiable on $(0,1)$. Put
\[
 z=A/M,\qquad t=A/D,\qquad g(z)=z f'(z)/f(z).
\]
Our endpoint speed $K(z,t)$ is Lipschitz on the square, takes values in $[0,1]$, and is nonincreasing in $z$ at fixed $t$. We require the following inequality on the interiors of finitely many rectangles of a grid covering the square, with $K$ continuously differentiable there.
\[
 zK_z+tK_t+g(z)(K-z)+(s-1)z-a t\ge0.                     \tag{5}
\]
This separates the choice of the density from the choice of motion. Once $g$ is fixed the inequalities for $K$ are linear.

If $D=0$ use the identity. Otherwise let $M,D$ increase at unit speed and evolve each position with velocity $K(A/M,A/D)$ until elapsed time $\Delta$. Local Lipschitz continuity gives a unique solution. One can clip the position to its allowed interval in the arguments of $K$ for existence, since speeds in $[0,1]$ keep the solution in that interval. At fixed $A,D$ the velocity is nondecreasing in $M$. The positive part of the difference in positions for initially ordered inputs has derivative at most a common Lipschitz constant times itself almost everywhere. Hence the order is preserved.

For the volume, at a given instant put $r=D/M$. The derivative with respect to elapsed time of $L_M(A)/D^a$ along the motion is $M^{s-1}/D^a$ times
\[
 B(z)=(s-a/r)F(z)+f(z)(K(z,z/r)-z).
\]
On each open piece of the ray $t=z/r$, the derivative $z B'(z)/f(z)$ equals the left side of (5). The ray crosses only finitely many grid lines, and $B$ is continuous at each crossing and at the endpoints. Thus $B$ is nondecreasing throughout the allowed range. Subtract the two normalized derivatives for the ordered endpoints. The resulting derivative is nonnegative, and $D+\Delta=bD$, proving (2).

## The density and the speed

Let $u(x)$ on $[0,1/2]$ equal one up to $3/10$. Interpolate linearly at the knots $(15+i)/50$ for $i=0,\ldots,10$, using values
\[
 (1000,785,619,489,382,292,218,152,95,44,0)/1000 .
\]
For $0<z\le1/2$ set
\[
 f(z)=C\exp\!\left(-\int_z^{1/2} 3u(x)\,\frac{dx}{x}\right).
\]
Use reflection on the right, take $f(0)=f(1)=0$ and choose $C$ to make the integral one. Near zero this density is proportional to $z^3$. The two derivatives at the center agree because $u(1/2)=0$. For the CDF of this density,
\[
 g(z)=
 \begin{cases}
  3u(z) & z\le1/2,\\
  -3zu(1-z)/(1-z)& z\ge1/2 .
 \end{cases}                                               \tag{6}
\]
The two formulas also agree at the center.

Use a bicubic Bernstein polynomial per cell inside $3/10\le z\le7/10$. The **complete integer table** is the definition `controls` in the accompanying Lean file. It has 61 rows numbered from 0 through 60, and 37 entries per row numbered from 0 through 36. Denote it by $P$ and put $N=300000000$. For $I=15,\ldots,34$ and $J=0,\ldots,11$, put
\[
 X=50z-I,\quad Y=12t-J,\quad
 k_{ij}=P_{3(I-15)+i,3J+j}/N,\quad 0\le i,j\le3 .
\]
On $0\le X,Y\le1$ use
\[
 K(z,t)=\sum_{i,j=0}^3 k_{ij} b_i(X)b_j(Y),\qquad
 b_i(x)=\binom3i x^i(1-x)^{3-i}.
\]
Adjacent cells share an edge row or column. Thus the speed is continuous and piecewise polynomial with bounded slopes. The integer table satisfies $0\le P_{r,j}\le N$, $P_{r,0}=0$, $P_{r+1,j}\le P_{r,j}$. The basis functions are nonnegative and sum to one. In the $X$ derivative, the controls are three times successive row differences in the quadratic basis. This proves both the range and the required monotonicity.

Extend by the nearest edge value at each $t$ outside this strip. To check (5) there, first discard the nonpositive term $zK_z$ in its inside limit. On the left the remaining expression is $tK_t+3K-at$, independent of $z$. On the right it is
\[
 tK_t+\frac{3z}{1-z}(1-K)-at ,
\]
which only increases as $z$ moves to the right. Thus it suffices to verify (5) on the 240 closed cells using their respective polynomial derivatives.

## Replaying the arithmetic

The table was found by linear programming. The following certificate uses only signed integers. Write $p,q$ for the two consecutive numerator values in (6) before division by 1000, taken in order of increasing $z$ and therefore reversed on the right. Use $v_{ij}=Nk_{ij}$ and omit terms multiplied by zero at array boundaries. Form
\[
\begin{aligned}
 R_{ij}={}&(3-i)I(v_{i+1,j}-v_{ij})+i(I+1)(v_{ij}-v_{i-1,j})\\
          &+(3-j)J(v_{i,j+1}-v_{ij})+j(J+1)(v_{ij}-v_{i,j-1}),\\
 Z_i={}&6000000(3I+i),\\
 E_{ij}={}&3(R_{ij}+Z_i)-77300000(3J+j),\qquad H_{ij}=3v_{ij}-Z_i.
\end{aligned}
\]
Indeed $R_{ij}$ are the bicubic coefficients of $N(zK_z+tK_t)$ by differentiating and elevating the degree. The $E$ and $H$ arrays represent $3N(zK_z+tK_t+3z-at)$ and $3N(K-z)$.

For $I<25$ set
\[
 d=(50000,100000,50000),\qquad c=150(p,p+q,q).
\]
For $I\ge25$ set
\[
 d=1000(50-I,99-2I,49-I),\qquad
 c=-3(Ip,Iq+(I+1)p,(I+1)q).
\]
These are coefficients in the basis $((1-X)^2,X(1-X),X^2)$, with no factor two in the middle term. They represent $50000$ times $(1,g)$ on the left and $50000$ times $(1-z,(1-z)g)$ on the right. Multiply out and check, for $l=0,\ldots,5$ and $j=0,\ldots,3$,
\[
 \sum_{\substack{0\le i\le3\\0\le l-i\le2}}
 \binom3i \left(d_{l-i} E_{ij}+c_{l-i} H_{ij}\right)\ge0 .  \tag{7}
\]
The weights of these sums are $X^l(1-X)^{5-l} b_j(Y)$, all nonnegative. The factors cleared from (5) are strictly positive throughout this strip. This proves the test including cell boundaries from either side.

Of the 5,760 sums exactly one vanishes. If each is divided by $50000\cdot 3N\binom5l$, the least positive coefficient is $821/112500000$. As a separate way to check the expansion, evaluate the expression in (5), multiplied on the right by $1-z$, at $X=(2i+1)/12,\ Y=(2j+1)/8$ for $0\le i\le5,\ 0\le j\le3$. Invert the two Bernstein evaluation matrices over the rationals. This recovers the same normalized coefficients because the respective degrees are at most five and three.

## A limit on this family of upper bounds

Suppose (2) and the displacement bound hold for every $D,b$ with the power volume above. Impose one additional condition. At $M=1$, $A=3/10$ and fixed $\Delta>0$, the displacement tends to zero as $D\to\infty$ and $b=1+\Delta/D$. For example this holds for a speed continuous on the square with $K(z,0)=0$ for all $z$, including the speed just constructed. Indeed $A/D$ along the motion is at most $(1+\Delta)/D_{\rm initial}$. No smoothness of $F$ is necessary in this argument.

Let $x=3/10,\ r=7/10,\ G=F(r)=1-F(x)$. Starting at length one, transport $[0,1/2]$ with $D=1/2,\ b=7/3$. The final length is $5/3$ and the new normalized upper endpoint is at most $7/10$. Hence
\[
 G\ge \tfrac12 (3/5)^s(7/3)^a.                           \tag{8}
\]
Next use $[0,x]$ in the large-$D$ limit at fixed $\Delta$. Dropping the nonnegative volume below the new lower endpoint gives $(1+\Delta)^s F(x/(1+\Delta))\ge F(x)$. Separately transport $[0,r]$ with $D=r$ and the same $\Delta$. Its normalized upper endpoint is at most $1-x/(1+\Delta)$. By reflection, adding the two inequalities gives
\[
 (1+\Delta)^s\ge 1-G+(1+\Delta/r)^a G.
\]
The right derivatives at zero imply $G\le rs/a$. In combination with (8),
\[
 (a/s)(3/5)^s(7/3)^a\le 7/5 .                            \tag{9}
\]

Write $b_0=3259/5000$. We claim $a<b_0s+1/2$. Otherwise, by monotonicity, the left side of (9) is at least
\[
 \sqrt{7/3}\,(b_0+1/(2s))\exp(sL),\qquad
 L=\log(3/5)+b_0\log(7/3).
\]
Here $L>207/5000$ and $\exp(4/25)>11735/10000$. For exact comparisons use $2.7182<e<2.719$ and the integer power comparisons
\[
 (2719/1000)^{207}5^{5000}<3^{1741}7^{3259},\qquad
 (11735/10000)^{25}<(27182/10000)^4.
\]
The exponential lies above its tangent at $4/25$. For $s>0$ we get
\[
 (b_0+1/(2s))\exp(sL)
 \ge (b_0+1/(2s))\frac{11735}{10000}
       \left(\frac{21}{25}+\frac{207s}{5000}\right)
 >\frac{9166}{10000}>\frac{\sqrt{21}}5 .
\]
For the strict middle comparison, subtract the proposed lower bound and multiply by $10000s$. The quadratic has leading coefficient $1583316711/5000000$ and discriminant $-6974216222519/2500000000$. Multiplication by $\sqrt{7/3}$ now contradicts (9). Thus when the interpolation in (4) applies with positive denominator,
\[
 \Gamma(s,a)>\frac{1}{1+b_0}=\frac{5000}{8259}.
\]

The two tests only use transport of intervals anchored at zero. A proof able to exploit restrictions on which intervals actually arise in a rank tree, or to recover slack elsewhere in the entropy comparison, need not obey this bound. Optimizing the speed alone under the stated assumptions cannot reach $3/5$.
