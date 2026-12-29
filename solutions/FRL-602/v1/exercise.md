# Exercise · Recovering a hidden denominator

## A six-state game

Use the construction in §§5–6 of the paper. It has $S=2r=6$ states and $m=5$ actions available per player. Write $\mu=\lambda/(1-\lambda)$, $D_j=m^j-(m-1)^j$, $B=(m-2)m^{r-1}$ and $L=BD_r$.

1. Calculate $D_r,L$ and $D_{2r}$. Compare $L$ with the index of the one-chain example with the same state and action counts.
2. The first coordinate divided by $\mu$ has a leading term $\mu^{800/L}$. The two switches first change its coefficients at powers $1488/L$ and $1776/L$ respectively. Why does choosing the first switch and then the second allow all three coefficients to be nonzero?
3. What index is forced by the leading term alone? What does the set of three terms force? Does multiplying the coordinate by $\mu$ change the least denominator?

## Adding a state

On a grid with denominator $4L$ an old coordinate $x$ uses only degrees divisible by four. Add the term $\mu^{1/4}Z$ where $Z$ has constant coefficient one. Write $X=x+\mu^{1/4}Z$.

4. Why is the coefficient at degree $L$ in the finer grid exactly one? If the three fractional powers from question 2 also occur in $X$, determine the index of $\mu(X-1)$ assuming the entire expansion is on the finer grid.
5. Suppose two choices of a switch change $x$ first at power $d>0$, while $Z$ is given by a common analytic function of $\mu^{1/4}$ and $x$. Show that $X$ also first changes at $d$. Why does this let us reuse the switch argument?

## The rate question

6. Put $r=1$ in the one-chain example. Its leading power is $(m-1)/m$. For $m=5$ compare the index and leading power with those of the same construction restricted to two actions. Which value converges more slowly?

## Answer key

1. $D_r=125-64=61$, $B=75$, $L=4575$, and $D_{2r}=15625-4096=11529$. The chain with a zero sink gives $5^5=3125$.
2. For either fixed setting of the second switch, the two coefficients at $1488/L$ obtained by changing the first switch are different. At least one is nonzero. Flipping the second switch preserves it because $1776>1488$. One of the second settings has nonzero coefficient at $1776/L$. Both changes preserve the leading term.
3. Since $\gcd(800,4575)=25$, the first power forces divisibility by $183$. For all three, $\gcd(800,1488,1776)=16$ is coprime to $4575$. Thus the required denominator is a multiple of $4575$. The constructed grid gives equality. Adding one to each exponent leaves its fractional part unchanged.
4. $4575$ is odd. The old series contributes zero at that degree, while the shifted constant term contributes one. The denominator must include four and $4575$, which are coprime. It is exactly $18300$. The offset and the outside factor do not change fractional parts.
5. The difference of the two evaluations of the analytic function factors as the difference of the two inputs $x$ times an analytic factor. After multiplication by $\mu^{1/4}$ its order is strictly greater than $d$. Thus the leading difference in $x$ cannot cancel. The two changes remain ordered, so the same selection works.
6. Five actions give index five and power $4/5$. Two actions give index two and power $1/2$. The two-action example converges more slowly despite its smaller denominator.
