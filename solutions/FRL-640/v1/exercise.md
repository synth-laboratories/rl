# Testing a sum of two means

Let $X$ and $Y$ be independent zero-one variables with respective means $p$ and $q$. A case asserts that $p+q\le 1$. A proposed test factor is
$$
 F(X,Y)=4(1+X)(1+Y)/9.
$$

1. Prove that $\mathbb E F\le1$ in the case. When is equality possible?
2. A learner chooses a row using past observations. In the case each row satisfies the same sum constraint, with fresh independent components given the past and the row. Bound the chance that the product of the first ten factors is at least $100$.
3. Suppose $X=Y$ is one fair coin. Find $\mathbb E F$ and give a factor that works even if the two observations are dependent.
4. The learner only knows that one of twenty cases covers the true model. For each case its own product has expected value at most one if that case is true. Which criterion justifies the same error bound as in part 2, the minimum product reaching $100$ or the maximum reaching $100$, at the end of ten rounds?

## Answer key

1. Independence gives $4(1+p)(1+q)/9$. This is at most $(2+p+q)^2/9\le1$. Equality requires $p=q=1/2$.
2. Each step multiplies past wealth by a factor of conditional mean at most one. The final product has expectation at most one. Markov's inequality gives a bound of $1/100$.
3. The possible values are $4/9$ and $16/9$, so the expectation is $10/9$. Use $\sqrt F$ instead. Cauchy–Schwarz gives $\mathbb E\sqrt F\le 2\sqrt{(1+p)(1+q)}/3\le1$.
4. Use the minimum. Fix one case that covers the truth. Its product has to reach $100$ as well. A false case can have an arbitrarily large product with high probability.
