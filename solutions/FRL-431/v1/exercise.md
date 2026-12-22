# How can Sequential Halving lose a comparison between its two finalists?

Consider the setting of [the paper](manuscript.md), with $n=2^d\ge8$ arms and budget $T\ge81n$. Arm 1 pays $1/4$ or $3/4$ with equal probabilities on every independent draw. Arm 2 always pays $1/2-1/n$ and the remaining arms always pay zero. At stage $\ell$, the Option 2 schedule takes
$$
m_\ell=\left\lfloor\frac{T}{81n}\left(\frac{16}{9}\right)^{\ell-1}\ell\right\rfloor
$$
new samples from each survivor and retains the half with the highest averages from those samples. Use tolerance $\varepsilon=1/(2n)$.

## Questions

1. Take $n=8$ and $T=648$. How many samples per surviving arm are taken in each stage? Which arms are certain to reach the final comparison? Compute the exact probability that the recommendation has gap greater than $\varepsilon$. Does the fixed tie order affect this probability?
2. Sort the means from best to worst and write $\Delta_i=\mu_1-\mu_i$. Define $g(x)=\#\{i\mid\Delta_i\le x\}$. Compute $g(\varepsilon)$ and $g(\varepsilon/2)$ for general $n\ge8$. Find
   $$
   M(\varepsilon)=\max_{i>g(\varepsilon)}\frac{i}{\Delta_i^2},
   \qquad H_2(\varepsilon)=\frac{M(\varepsilon)}{g(\varepsilon/2)}.
   $$
   Which arm determines this maximum?
3. Let $m=m_d$ be the number of samples per arm in the last stage, and let $S$ be the sum of $m$ independent fair signs, one for each of the best arm's final rewards. Its final empirical mean is $1/2+S/(4m)$. Suppose $n^2\ge256m$. Show that $S\le-\sqrt m/2$ implies a strict error. Set $X=S^2/m$ and use $\mathbb E S^2=m$ and $\mathbb E S^4=3m^2-2m$ to compute the expectation of $X/2-X^2/16-1/8$. Why does this yield an error probability of at least $3/32$?
4. Set $d=12k$, $n=2^d$ and $T=81n^2 2^k$ with $k$ a positive integer. Show that $m/n^2$ tends to zero and that $T/[H_2(\varepsilon)(\log(2n))^q]$ tends to infinity for any fixed $q\ge0$. Compare the proposed instance-dependent error bound to the actual error probability. Why is this compatible with a worst-case simple regret guarantee of order $\sqrt{n/T}$ and the minimax error theorem's budget condition?

## Worked answers

**1.** There are three stages. The per-arm sample counts are
$$
1,\qquad \left\lfloor\frac{32}{9}\right\rfloor=3,
\qquad \left\lfloor\frac{768}{81}\right\rfloor=9.
$$
The survivor counts are $8$, $4$, $2$ and finally $1$. In the first two stages both leading arms have strictly positive empirical means even in their least favorable outcomes, whereas all other arms have empirical mean zero. Hence arms 1 and 2 both reach the final stage. If arm 1 draws $3/4$ a total of $r$ times among its nine final samples, its empirical mean is
$$
\frac14+\frac{r}{18}.
$$
Arm 2 has empirical mean $3/8$. Arm 1 loses exactly when $r<9/4$, or equivalently $r\le 2$. Equality is impossible because $r$ is an integer. Since all $2^9$ sign sequences are equally likely, the probability is
$$
\frac{\binom90+\binom91+\binom92}{2^9}
=\frac{1+9+36}{512}=\frac{23}{256}.
$$
Arm 2 has gap $1/8$, which exceeds $\varepsilon=1/16$. This is also the exact probability that the recommendation has greater than $\varepsilon$ loss. Ties among zero-payoff arms cannot remove either finalist, and the final comparison admits no tie.

**2.** The gaps are $0$, $1/n$ and $1/2$ for every remaining arm. Therefore $g(\varepsilon)=g(\varepsilon/2)=1$. The contribution from rank 2 in the maximum is $2/(1/n)^2=2n^2$. Every rank $i\ge3$ contributes $4i\le4n<2n^2$. Rank 2 determines the maximum, giving $M(\varepsilon)=H_2(\varepsilon)=2n^2$. The factor rewarding a large number of good arms is one on this family.

**3.** From $n^2\ge256m$ we have $n\ge16\sqrt m$. On the event $S\le-\sqrt m/2$, arm 1's score is at most
$$
\frac12-\frac{1}{8\sqrt m}\le\frac12-\frac2n
<\frac12-\frac1n.
$$
Its score is strictly lower than arm 2's score. Because $m\ge1$, the random variable $X$ is well defined and has $\mathbb E X=1$ and $\mathbb E X^2=3-2/m$. Hence
$$
\mathbb E\left(\frac X2-\frac{X^2}{16}-\frac18\right)
=\frac3{16}+\frac1{8m}.
$$
For $0\le x<1/4$ the expression in parentheses is nonpositive, and for all real $x$ it is at most $7/8$ by completing the square. Thus it is bounded above by the indicator of $X\ge1/4$. Taking expectations gives
$$
\Pr(|S|\ge\sqrt m/2)\ge\frac3{16}.
$$
Reflection of the fair signs gives equal probabilities to the two disjoint tails. In particular $\Pr(S\le-\sqrt m/2)\ge3/32$. All earlier reward streams lead to the same finalists, so this last-stage event suffices for the same unconditional error lower bound.

**4.** The final count is
$$
m=\left\lfloor n2^k\left(\frac{16}{9}\right)^{12k-1}12k\right\rfloor.
$$
Dropping the floor and bounding $(16/9)^{12k-1}$ by $(16/9)^{12k}$ gives
$$
\frac{m}{n^2}\le 12k\left(2\left(\frac89\right)^{12}\right)^k
\le\frac{12k}{2^k}.
$$
The last inequality uses $(8/9)^{12}<1/4$. This tends to zero, so eventually $n^2\ge256m$. By answer 3 the actual error is at least $3/32$. On the other hand, answer 2 gives
$$
\frac{T}{H_2(\varepsilon)(\log(2n))^q}
=\frac{81\,2^k}{2((12k+1)\log 2)^q},
$$
which tends to infinity since $2^k$ outgrows every fixed power of $12k+1$. As $M=H_2$, the required instance-dependent budget condition is eventually satisfied for any fixed positive constant. For any positive $c$, the proposed exponential upper bound $\exp[-cT/(H_2(\varepsilon)(\log(2n))^q)]$ tends to zero and ultimately contradicts the actual error lower bound.

The worst-case error theorem applies when the budget exceeds a sufficiently large constant times $n/\varepsilon^2$. Here
$$
\frac{T}{n/\varepsilon^2}=\frac{81\,2^k}{4n}\longrightarrow0.
$$
The theorem's hypothesis therefore fails at this tolerance. The expected simple regret, which averages the gap of the recommended arm, is at most $1/n$ because the only possible outputs are the two leading arms. This is compatible with the worst-case order $\sqrt{n/T}$, since $(1/n)/\sqrt{n/T}=9\sqrt{2^k/n}$ also tends to zero.
