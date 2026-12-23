# A finite-budget proof of Dorner and Hardt’s binary comparison conjecture

**Yes.** Under the correlated binary comparison model of [Dorner and Hardt, §3.2 and Conjecture 1](https://arxiv.org/pdf/2402.02249v3#page=11), spending the same budget on distinct items strictly improves the probability of identifying the better classifier for every positive integer $n$ and every odd $m\ge3$. The comparison is of two fixed classifiers. Success means identifying the winner, with ties counted as failures. The result concerns evaluation of trained predictors.

**Theorem.** Draw independent test items from one population. On an item where the predictions differ, the retained label gives one point to the classifier that predicted it. Agreements have zero effect on the score gap. Compare $mn$ fresh items, one label per item, with $n$ fresh items each scored using a majority of $m$ labels. In the paper's model the first score gap has strictly higher probability of being positive. The result extends to nested odd majorities. In the reduced vote model the largest universal upper bound on the probability of disagreement is $4/5$.

[GameSetMatch, part (d)](https://prove2.me/theorems/0b402f05-dcbe-4ef1-a706-0202e34c3ccd) reports the nested comparison in an earlier special case. It assumes the same label accuracy on both types of disagreement, agreement probability at least one half and more than one grouped item. We give the comparison with ordered accuracies for every positive sample size, together with a sharp bound on disagreement. See [earlier work](review/literature.md).

## Reduction to votes with erasures

Write $a=(1-p_w)p_b^0$ and $b=p_w(1-p_b^1)$ for the probabilities that only the better or only the worse classifier is correct. Here $p_w$ is the accuracy of the weaker classifier. Conditional on its correctness indicator being $i$, the better classifier has accuracy $p_b^i$. The source assumes $p_w,p_b^0,p_b^1\in[1/2,1]$, $a>b$, and conditional label accuracies $1/2<q_w\le q_b\le1$ on the two disagreement types. The label draws within a type use its fixed accuracy independently. For the paper's formula for $G$ only the two probabilities after aggregation are needed. Define
$$
s=a+b,\qquad u=2q_b-1,\quad v=2q_w-1,\qquad
d=\frac{au-bv}{s}.
$$
In particular, a fresh score difference takes values $1,-1,0$ with probabilities $a q_b+b(1-q_w)$, $a(1-q_b)+b q_w$ and $1-s$. The majority experiment uses the same probabilities with $M_m(q_b),M_m(q_w)$ in place of $q_b,q_w$.

The constraints imply $0<s\le1-p_w/2\le3/4$ and $0<d\le u\le1$. To see the upper bound, use $a\le1-p_w$ and $b\le p_w/2$. For the rest of the proof allow any $a>b\ge0$ with $a+b\le4/5$ and keep the ordered label accuracies. The one-label gap is zero with probability $1-s$. Otherwise it is a sign of mean $d$.

For independent signs of mean $t\in[0,1]$ let $g_k(t)$ be the expected sign of their sum, with the sign of zero equal to zero and $g_0=0$. For odd $m$, $g_m(2q-1)=2M_m(q)-1$, where $M_m(q)$ is the chance that a majority of $m$ independent labels of accuracy $q$ is correct. The actual mean conditional on disagreement after majority voting is
$$
d_*=\frac{a g_m(u)-b g_m(v)}s\le g_m(d).
$$

To see this, put $c_j=4^{-j}\binom{2j}j$. For $j\ge0$,
$$
g_{2j+1}(t)-g_{2j}(t)= t c_j(1-t^2)^j,\qquad
g_{2j+2}(t)=g_{2j+1}(t).
$$
The first identity follows by considering whether the preceding even sum vanishes. For the second, deleting a uniformly random sign from a tied even sample gives expected sign zero, and deleting one from a nontie preserves its sign. Thus $g_m(t)/t$ is nonincreasing for $t>0$. Replacing $g_m(v)$ in the negative term by $v g_m(u)/u$ upper bounds $d_*$ by $d g_m(u)/u\le g_m(d)$. Also $g_m(d)\ge d$. By conditioning on which items disagree and coupling each sign with the same uniform draw, success is nondecreasing in the conditional mean.

It suffices to compare the following experiments with $N=mn$.

* **Spread.** Take $N$ independent votes, each active with probability $s$. An active vote is a sign of mean $d$.
* **Grouped.** Take $n$ independent votes with the same activation probability. Each active vote is a sign of mean $D=g_m(d)$.

A sum $Z$ succeeds with probability $(1+\mathbb E\operatorname{sgn}(Z)-\Pr(Z=0))/2$. We show that spreading weakly improves the sign term and strictly reduces ties. When $d=1$ the success comparison follows immediately from $1-(1-s)^N>1-(1-s)^n$. Below take $0<d<1$.

## Advantage with ties split evenly

Let $K\sim\operatorname{Bin}(N,s)$ and $J\sim\operatorname{Bin}(n,s)$. The spread sign term is $\mathbb E g_K(d)$, while the grouped term is $\mathbb E g_J(D)$. For each $j$,
$$
g_j(D)\le g_{mj}(d).
$$
Indeed test uniform hypotheses under which the $mj$ signs are independent with means $d$ or $-d$. Use a fair tie break. The likelihood ratio is increasing in their sum, so a majority over all signs attains the greatest success probability. Splitting into $j$ blocks of size $m$ and voting on their majorities is another test. Under reflection, its two errors are equal, as for the full majority. This proves the inequality, including $j=0$.

We prove $\mathbb E g_K(d)\ge\mathbb E g_{mJ}(d)$. When $n=1$, the sequence $g_k(d)/k$ is nonincreasing for integers $k\ge1$. Only the step from $2j$ to $2j+1$ needs checking. Since $\sum_{i<j}c_i=2jc_j$ by induction using $c_{j+1}=(2j+1)c_j/(2j+2)$,
$$
g_{2j}(d)=d\sum_{i<j}c_i(1-d^2)^i\ge 2j\, d c_j(1-d^2)^j.
$$
Hence $g_K(d)\ge (K/m)g_m(d)$, giving the claim.

For $n\ge2$, set $z=\sqrt{1-d^2}$, $w=1-s$ and $T=z\cos\Theta$ for $\Theta$ uniform on $[0,\pi]$. The odd moments of $T$ vanish and $\mathbb E T^{2j}=c_j z^{2j}$ by integration by parts. The increment formula above gives
$$
g_k(d)=d\,\mathbb E\frac{1-T^k}{1-T}.
$$
Thus the desired sign comparison after division by $d$ is $\mathbb E F(T)\ge0$, where
$$
F(t)=\frac{(w+s t^m)^n-(w+s t)^N}{1-t}.
$$

For $0\le t<1$, the Jensen gap for $y^m$ on $[t,1]$ satisfies
$$
w+s t^m-(w+s t)^m\ge\frac{m(m-1)}2\,sw\, t^{m-2}(1-t)^2.
$$
Subtract the quadratic with constant second derivative $m(m-1)t^{m-2}$ before applying convexity. Since $w+s t\ge t$, the difference of the $n$th powers then gives
$$
F(t)\ge \frac{N(m-1)}2\,sw\,t^{N-2}(1-t).
$$

At $-t$ put $A=w-s t^m$, $B=w-s t$. If $B\ge0$, then $A\ge B\ge B^m$ so $F(-t)\ge0$. This includes every $s\le1/2$. Otherwise write $L=2s-1>0$ and use $|B|\le Lt$. If $n$ is even, the numerator is at least $-L^N t^N$. If $n$ is odd, the numerator is nonnegative unless $A<0$, and then $|A|\le L t^m$, so it is at least $-L^n t^N$. Since $0<L<1$, write $p=N$ if $n$ is even and $p=n$ otherwise. We have $p\ge3$ and
$$
F(-t)\ge-L^p\frac{t^N}{1+t}\ge -\frac{L^p}2t^{N-2}.
$$

Write $U=|T|$. Integration by parts on $[0,\pi/2]$ gives $\mathbb E U^N=z^2(N-1)\mathbb E U^{N-2}/N$. Thus
$$
\mathbb E[U^{N-2}(1-U)]
\ge\frac12\mathbb E[U^{N-2}(1-U^2)]\ge\frac1{2N}\mathbb E U^{N-2}.
$$
For $1/2<s\le4/5$, symmetry now gives
$$
2\mathbb E F(T)\ge
\left(\frac{(m-1)sw}4-\frac{L^p}{2}\right)\mathbb E U^{N-2}.
$$
Since $sw\ge4/25$ and $L\le3/5$, this is positive for $m\ge5$ or $p\ge5$.

### The exceptional pair of block sizes

It remains to compare the sign terms when $m=n=3$. In the notation of the main argument, at $0\le t<1$ set $A=w+s t^3$ and $B=w+s t$. Then
$$
A-B^3\ge3sw t(1-t)^2,\qquad
A\ge B^3=(t+w(1-t))^3\ge t^3+3w t^2(1-t).
$$
Using $A^2+AB^3+B^6\ge3 B^6$ gives
$$
F(t)\ge 9sw t^7(1-t)+54sw^2 t^6(1-t)^2.
$$
On the negative side, $s t^3-w\le L t^4$. Indeed $4L\le 3s$ and $3(1-t^4)\le4(1-t^3)$. Whenever the negative-side numerator is negative, $w-s t^3<0$ as before. Hence
$$
 F(-t)\ge -L^3 t^{12}/(1+t)\ge -L^3 t^{11}/2 .
$$

Use the cosine moment recursion twice to obtain $\mathbb E U^{11}\le(80/99)\mathbb E U^7$. Also
$$
\mathbb E[U^6(1-U)^2]\ge\frac14\mathbb E[U^7(1-U^2)^2]\ge\frac{3}{4\cdot9\cdot11}\mathbb E U^7.
$$
For the last inequality replace $1-U^2$ by $1-\cos^2\Theta$ and apply the same recursion. The coefficient is $1-2(8/9)+80/99=3/99$ before division by four. Since $\mathbb E[U^7(1-U)]\ge \mathbb E U^7/18$, we have
$$
2\mathbb E F(T)\ \ge\
\left(\frac4{25}\left(\frac12+\frac{54}{5\cdot132}\right)
-\frac{27}{125}\frac{40}{99}\right)\mathbb E U^7
=\frac8{1375}\mathbb E U^7.
$$
This finishes the exceptional case.

## Strict reduction in ties

For $r\in[0,1]$ write $H_k(r)=\mathbb E(1-r+r\cos\Theta)^k$. Define $z'=\sqrt{1-D^2}$. Then $z^m\le z'\le z$. The upper bound follows from $D\ge d$. For the lower bound, the sum of square roots of products of corresponding path probabilities under the two hypotheses above is $z^m$ for one block. Grouping paths by the sign of their majority increases that sum by Cauchy–Schwarz. The sum after grouping is $z'$.

Conditional on $2j$ active votes, the tie probability is $c_j z^{2j}$ for individual votes or $c_j(z')^{2j}$ for majority votes. With an odd count it is zero. Using the same cosine moments as above, the tie probabilities in spread and grouped order are
$$
(w+s z)^N H_N(r),\qquad (w+s z')^n H_n(r'),\qquad
r=\frac{s z}{w+s z},\quad r'=\frac{s z'}{w+s z'}.
$$
Here $0<r'\le r\le4/5$. Also $w+s z'\ge w+s z^m>(w+s z)^m$ by strict convexity. It remains to show $H_N(r)\le H_n(r')$.

For odd $k$, $H_k(r)$ is nonincreasing as a function of $r$ since the integrand is. For even $k$, $H_k(r)\ge H_{k+1}(r)$ by pointwise comparison. The even subsequence is nonincreasing in its index. We also have, for $0\le r\le4/5$,
$$
H_k(r)\ge H_{k+2}(r)\quad(k\text{ odd},\ k\ge1),\qquad
H_k(r)\ge H_{k+3}(r)\quad(k\text{ odd},\ k\ge3).
$$

For $r\le1/2$ both inequalities are immediate. For $r>1/2$, let $c=2r-1$. The law of $1-r+r\cos\Theta$ has density
$$
h(u)=\frac1{\pi\sqrt{(1-u)(u+c)}}\quad(-c<u<1).
$$
For $0<u<c$, $h(-u)\ge h(u)$ since $(1-u)(u+c)-(1+u)(c-u)=2u(1-c)$. For odd $k$ and $h$ as above,
$$
H_k(r)-H_{k+j}(r)=\int_0^1 u^k
\left[h(u)(1-u^j)-\mathbf{1}_{\{u<c\}}h(-u)(1-(-u)^j)\right]du .
$$
The bracket is nonpositive for $u<c$ and nonnegative above $c$. Replacing $k$ by $k+2$ therefore gives at least $c^2$ times the old integral. It suffices to verify the base cases $H_1\ge H_3$ and $H_3\ge H_6$.

Indeed $H_1-H_3=(1-r)r(2-5r/2)\ge0$. For $x=5r/4$, $y=1-x$, binomial expansion using the cosine moments gives
$$
\begin{aligned}
15625(H_3-H_6)={}&37500xy^5+7500x^2y^4+35000x^3y^3\\
&+15000x^4y^2+9420x^5y+284x^6\ge0.
\end{aligned}
$$

If $n$ is odd, use $H_n(r')\ge H_n(r)\ge H_N(r)$ since $N$ is odd. If $n$ is even, $n\ge2$ and $N\ge n+4$ is even. Apply
$$
H_n(r')\ge H_{n+1}(r')\ge H_{n+1}(r)
\ge H_{n+4}(r)\ge H_N(r).
$$
These moments are positive since the event of zero active votes has positive probability in the equivalent symmetric walk. This completes the strict tie comparison. Combining the sign and tie inequalities with the initial monotone coupling proves the conjecture.

## Why the threshold is sharp

Take any $4/5<s<1$. For $m=3$ and $n=1$, the difference of spread minus grouped strict-win probabilities at common label bias zero is $(H_1(s)-H_3(s))/2<0$. Each probability is a polynomial in that bias, so for every fixed $a>b\ge0$ with $a+b=s$ the inequality reverses at sufficiently small **positive** common label bias. At $s=1$ one can take $a=1,b=0$ and $n=1$, giving equality. The classifier constraints in the source restrict $s$ to at most $3/4$.

## Nested odd majorities

Let $G$ be any composition of the odd-majority functions $g_{m_i}$ and take $m=\prod_i m_i\ge3$. The functions are positive on $(0,1]$ and nondecreasing by coupling. The ratio $G(t)/t$ is a product of nonincreasing positive ratios evaluated at nondecreasing positive arguments. It too is nonincreasing. Therefore the true conditional bias obtained using nested majorities satisfies
$$
 \frac{aG(u)-bG(v)}{s}\le G(d)\le g_m(d).
$$
The last inequality follows from the same likelihood ratio test on $m$ signs, since a nested odd majority also reverses sign under global reflection. Compare with the same hypothetical grouped law as before.

This proof assumes fresh items and independent draws of labels with the stated fixed type-specific probabilities. A rule that buys the next label only after observing earlier answers changes the joint distribution of the number of scored items and their scores. It needs a separate comparison.
