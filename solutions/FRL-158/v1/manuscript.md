# Opposite shortcut effects on trees of equal size

Yes. For every radius $r\ge1$, two **trees of the same order** exhibit opposite signs. Both trees have only one branch extending away from the three marked leaves at their common hub.

## Construction

Let $B(n,k)$ have a hub $c$, three leaves $s,u,v$ at $c$, a stem of $n\ge1$ edges from $c$ to $y$, and $k\ge1$ additional leaves at $y$. Use $s$ as the start and add the edge $uv$. Write $\Delta(n,k)$ for the change in expected cover time.

Set $n=r+64$. Use $B(n,4n)$ for the negative sign and $B(5n-1,1)$ for the positive sign. Each tree has $4+5n$ vertices. The union of the marked radius-$r$ balls sees $s,u,v,c$ and the first $r-1$ stem vertices. The stem vertices in view have full degree two. The hub has degree four. All three marks have degree one, the marked distance from $s$ is two and $R_{uv}=2$ since the unique path in the original tree has length two. This checks all [matching conditions](../../../questions/FRL-158/v1).

## Reduction to target hits

The first step $s\to c$ is forced in both graphs. Thereafter one need only hit $u,v$ and the $k$ outer leaves, as every other vertex lies on a forced approach path or has been visited. The shortcut does not change this property. For any nonempty subset of these targets, its first-hit time is the minimum of the individual hit times. The maximum of all hit times equals the alternating sum of these minima with coefficient $(-1)^{|S|+1}$ for subset $S$. This follows by inclusion-exclusion of the events that each individual time exceeds a given threshold, integrated over thresholds. All expectations are finite since each target in a finite connected graph can be reached with uniformly positive probability in a bounded block of moves.

Fix $j\in\{0,\ldots,k\}$ targeted outer leaves. From $c$, take the stem edge and stop upon hitting one of them or returning to $c$. Denote the success probability and expected duration including that first step by $b_j,t_j$. They are
$$
b_j=\frac{j}{1+nj},\qquad t_j=n+\frac{2k+n-j}{1+nj}.
$$
Indeed at distance $i$ on the stem the corresponding potentials before adding that first step are
$$
h_i=\frac{ij}{1+nj},\qquad
d_i=i(n-i)+\frac{i(n+2k-j)}{1+nj}.
$$
They vanish at zero. On the interior, $2h_i=h_{i-1}+h_{i+1}$ and $2d_i=2+d_{i-1}+d_{i+1}$. At $y$, accounting for the $k-j$ nontarget leaves that force a return, the equations are
$$
(j+1)h_n=h_{n-1}+j,\qquad
(j+1)d_n=d_{n-1}+2k+1-j.
$$
These verify the formulas by uniqueness of the absorbing walk equations. Now $b_j=h_1$ and $t_j=1+d_1$.

Starting at $c$, each of its four departure edges is equally likely. The expected hit time is the sum of the four expected stopped excursion durations divided by the sum of the four success probabilities, by conditioning on a return and restarting. The contribution of $s$ to the numerator is two. The remaining local calculations give the following table.

| Number of $u,v$ targeted | Before adding $uv$ | After adding $uv$ |
| --- | ---: | ---: |
| 0, with $j>0$ | $(6+t_j)/b_j$ | $(8+t_j)/b_j$ |
| 1 | $(5+t_j)/(1+b_j)$ | $(5+t_j)/(3/2+b_j)$ |
| 2 | $(4+t_j)/(2+b_j)$ | $(4+t_j)/(2+b_j)$ |

With neither local vertex targeted, a trip into the triangle lasts three moves in expectation because the chance of returning at each step after entry is $1/2$. With just one targeted, a departure to the other lasts two steps and succeeds with probability $1/2$ after insertion. The shortcut changes no term in the last row.

## Evaluate the alternating sum

For $A_k f=\sum_{j=0}^k(-1)^j\binom{k}{j}f(j)$, let $M(0)=0$, $M(j)=2/b_j$ for $j>0$, and $L_w(j)=(5+t_j)/(w+b_j)$. There are two choices of the single targeted local vertex. The table gives exactly
$$
\Delta(n,k)=-A_k[M+2(L_1-L_{3/2})].
$$
The overall minus sign includes the case $j=0$ with a single local target. Put $H_k=\sum_{j=1}^k1/j$ and
$$
P_k(c')=A_k\left[\frac1{1+c'j}\right]
       =\prod_{i=1}^k\frac{ic'}{1+ic'}\qquad(c'>0).
$$
One verification is to integrate the binomial expansion of $(1-x^{c'})^k$ over $[0,1]$ and integrate by parts for the product recurrence. Also $-A_k M=2(n+H_k)$, using $1/b_j=n+1/j$ and integrating $[1-(1-x)^k]/x$ on $[0,1]$.

Let $C=2n+2k+5$, $V=n^2+5n-1$, $c_w=n+1/w$, $D_w=(C-V/c_w)/w$. Algebra gives
$$
L_w(j)=\frac{C+Vj}{w+(wn+1)j}
=\frac{V}{wc_w}+\frac{D_w}{1+c_wj}.
$$
Consequently, for $k\ge1$,
$$
\Delta(n,k)=2(n+H_k)-2\{D_1P_k(n+1)-D_{3/2}P_k(n+2/3)\}.
$$

## Signs

For $k=4n$ and $n\ge64$, $H_k\le16+k/16\le n/2$, by bounding the terms after the first sixteen. Every factor in $P_k(c')$ increases with $c'$ and lies in $[0,1]$. The product inequality $\prod_i(1-z_i)\ge1-\sum_i z_i$ gives
$$
P_k(n+1)\ge1-\frac{H_k}{n+1}\ge\frac12 .
$$
Here $D_1=n+2k+1+5/(n+1)>9n$. Since $V>0$, $D_{3/2}\le(2/3)D_1$. The expression in braces is at least $D_1P_k(n+1)/3>3n/2$, while $n+H_k\le3n/2$. The change is strictly negative.

For a single outer leaf write $m$ for the stem length, so the distance to that leaf is $m+1$. Directly from the table,
$$
\Delta(m,1)=2(m+1)-\tfrac23(2m+7)
 +2(L_1(1)-L_{3/2}(1))>0
$$
for $m\ge5$, since the first two terms sum to $(2m-8)/3$ and the difference is positive. Taking $m=5n-1$ completes the proof.

The construction also gives a linear order bound $5r+324$. In particular it does not require a dense graph far from the marks.

## A stronger pair with one degree sequence

Both trees can have maximum degree four, exactly the same degree counts, the same number of leaves, and the same shape after suppressing degree-two vertices. This proof uses a discrete specialization of [Si, Theorem 3.2](https://arxiv.org/pdf/2608.27474v1#page=8). We give the calculation since it also predicts the sign in a family of larger maps.

Retain $s,u,v,c$ and the stem of length $n$. At its far end $y$ attach a rooted tree with $K\ge1$ edges, $k$ leaves other than the root, height $h$ and root degree $d$ within the attached tree. Set $L=n+K$. Delete the three local leaves and run the remote walk from $c$ until it covers this remote tree. Write $N$ for the number of departures from $c$ up to this stopping time. Let $D$ be the mean time to return to $c$ from the final discovered vertex, given that vertex.

### Discrete excursion identity

Put
$$
A_j=2^{-j},\quad B_j=(2/5)^j,\quad F_j=A_j-B_j .
$$
Then
$$
\frac{\Delta}{2}=\mathbb E N-
 (5+2L)\mathbb E(A_N-\tfrac23B_N)-\mathbb E(D F_N). \tag{1}
$$

To see this, generate the remote walk independently and insert local excursions before each remote departure. The number of departures along each local edge before the next remote choice has mean one. A local excursion entering $u$ or $v$ has mean length two before insertion and three afterward. Hence the expected extra time up to remote completion is $2\mathbb E N$.

Conditional on the remote walk, a specified local endpoint is still unvisited with probabilities $A_N$ and $B_N$ respectively. Before each remote departure the chance to exit remotely before finding the specified endpoint is $1/(1+1)$ or $1/(1+3/2)$, by the success probabilities in the hit table. The probability that both are missing is $(1/3)^N$ in either case. If any are missing, the expected remaining return time to $c$ is $D$. Its contribution changes by $-2DF_N$. From $c$, the expected hitting time of a specified endpoint is $(5+2L)$ or $\tfrac23(5+2L)$, since a full remote excursion has mean length $2L$. If both are missing, the expected time to find both is the sum for the two singles minus the time to find either. The latter expectation $(4+2L)/2$ is identical in the two graphs, as is the probability of needing this correction. This proves (1) including the unfinished remote excursion.

The tree hitting-time fact used here is elementary. From a child to its parent the mean is twice the number of edges strictly below the child plus one. Conditioning on the first move reduces the formula to its children, starting with mean one at a leaf. Summing up the stem and then bounding the extra route from the last discovered leaf to $y$ gives
$$
n^2+2nK\le D\le n^2+2nK+2hK. \tag{2}
$$
For the upper bound each of the at most $h$ additional traversals has mean at most $2K$. The same identity gives $2L$ for a full remote excursion including its first step.

### The number of returns

Let $G$ count departures through the first visit to $y$. It is geometric on the positive integers with parameter $1/n$ by the unbiased path hitting probability. In particular,
$$
\mathbb E G=n,\quad \mathbb E A_G=\frac1{n+1},\quad
\mathbb E F_G=\frac{n}{(n+1)(3n+2)}=:f_n .
$$
At $y$ erase all stem attempts, leaving the trace on the attached tree. Count its root departures through coverage by $M$. One root excursion reaches any specified leaf at depth $a$ with probability $1/(da)$, since it must take the correct initial edge and then climb an unbiased path before returning to the root. Excursions into side branches only delay that path. If $j$ leaves are still missing, the expected number newly reached is at least $j/(dh)$. Discovering $b$ lowers the harmonic potential $H_j$ by at least $b/j$. Summing these conditional drops up to the lesser of $M$ and an integer cutoff, then increasing the cutoff, gives $\mathbb E M\le dh H_k$.

Before each root departure into the attached tree, the expected number of attempts down the stem is $1/d$. Each such attempt reaches $c$ before returning to $y$ with probability $1/n$. When it does, it induces a fresh mean $n$ departures from $c$ to get back to $y$. These counts and paths can be drawn independently of the trace. Consequently
$$
n\le\mathbb E N=n+\mathbb E M/d\le n+h H_k,\qquad
\Pr(N=G)\ge1-\frac{h H_k}{n}.
$$
The event of no return to $c$ before coverage after first reaching $y$ depends only on the walk from $y$ onward and is independent of $G$. The function $F_j$ is nonnegative and decreasing for $j\ge1$. Since $N\ge G$, this proves
$$
(1-hH_k/n)f_n\le\mathbb E F_N\le f_n,\qquad
0\le\mathbb E(A_N-\tfrac23 B_N)\le1/(n+1). \tag{3}
$$
No independence between $D$ and $N$ is required.

### Matching the entire degree sequence

Choose $n=16(\lceil r/16\rceil+32)$ so $n\ge512$ and $n\le r+527$. The common branching structure is a complete binary tree of depth six, with 126 edges and 64 leaves.

- **Negative.** Use the stem of length $n$ and insert $n/16$ degree-two vertices on each terminal binary-tree edge. Now $K=126+4n$ and $h=6+n/16$. Since $H_{64}<5$ (direct rational summation), $hH_{64}\le3n/8$. Equations (2) and (3) give $D\ge9n^2$ and $\mathbb E F_N\ge(5/8) f_n\ge5/(32n)$. The right side of (1) is at most $11n/8-45n/32=-n/32$.
- **Positive.** Put all $4n$ subdivisions on the stem, giving length $m=5n\ge2560$ with $K=126$, $h=6$. Now $D\le m^2+252m+1512\le3m^2/2$ and $5+2L\le3m$. Use $\mathbb E N\ge m$, $f_m\le1/(3m)$ in (1) to get $\Delta/2\ge m-3-m/2>0$.

Both original trees have $5n+130\le5r+2765$ vertices, 67 leaves, 63 vertices of degree three, one of degree four, and all remaining vertices of degree two. The marks, visible degree labels, distances and resistance match as in the first construction. The only structural change moves degree-two vertices between edges beyond the observed neighborhood.

### A sign prediction

For a sequence of these one-stem trees let $n\to\infty$, $K/n\to\lambda<\infty$ and $hH_k=o(n)$. Then
$$
\boxed{\displaystyle \frac{\Delta}{n}\longrightarrow \frac43(1-\lambda).}
$$
Indeed $\mathbb E N/n\to1$, $n\mathbb E F_N\to1/3$, and $D/n^2\to1+2\lambda$ uniformly by (2). The remaining term in (1) is $O(1)$ before dividing by $n$. The limit fixes the eventual sign for $\lambda\ne1$. It does not decide the critical case, general graphs, worst-start time or behavior under a learned policy.

### An exact one-sided threshold, including equality

In fact **if $K\le n$, the edge always increases expected cover time**, without any bound on $hH_k$. Together with the sign prediction this makes one a sharp limiting ratio for such a guarantee. When $K/n\to1$ but $K>n$, the one-sided result does not apply.

Here $N$ counts departures from the hub. The expected number of departures to get to a deepest leaf equals its distance $n+h$ by the same path hitting argument as before. Thus $\mathbb E N\ge n+h$. Also $A_j-\tfrac23 B_j$ decreases with $j$ by direct subtraction. From $G\le N$ we have
$$
\mathbb E (A_N-\tfrac23 B_N)\ \le\ \frac{5n+2}{3(n+1)(3n+2)}.
$$
If $\mathbb E N\ge n+a$ and $D\le U$, multiplying (1) by $3(n+1)(3n+2)$ gives a lower bound on the scaled $\Delta/2$ of
$$
P=3(n+1)(3n+2)(n+a)-(5+2(n+K))(5n+2)-3Un.
$$

* For $h\ge2$, take $a=h$, $U=3n^2+2hn$. Replacing $K$ by $n$ in the middle term gives
  $P\ge n^2+3n+2+(h-2)(3n^2+15n+6)>0$.
* For $h=1$ and $K\ge2$, the attached tree is a star. Covering even two specified leaves takes a mean $K+K/2$ root excursions of the trace (first either of the two, then the other). Thus $a=3/2$ is valid. Here $U=3n^2+1$, since the final leaf is one move from $y$. The same substitution yields $P\ge (n-1)(17n+2)/2>0$.
* For $K=1$ take $a=1$ and $U=(n+1)^2$. Then $P=6n^3+8n^2-21n-8$, positive for $n\ge2$ by expansion in $n-2$. For $n=1$ the formula for $B(1,1)$ gives $\Delta=1/3$.

No sign reversal at or below the threshold is possible for this family of shortcut and start positions. For any fixed ratio strictly greater than one, putting $\lfloor \lambda n\rfloor$ leaves at $y$ shows by the limit that a reversal is possible for all sufficiently large $n$. With the same number of edges, continuing along a single path still gives the positive sign.
