# What can a single success tell us?

There are two equally probable environments. A static schedule that knows the environment would try a certain link with probability $X$. An attempt succeeds with probability $U$.

* In the first environment $X=1$ and $U=3/4$.
* In the second environment $X=0$ and $U=1/4$.

Let $S=XU$. A learner activates the link with probability $p=\mathbb E X$, independently of the environment.

1. Compute $m=\mathbb E S$, the learner's success rate $y$ and their difference.
2. Given activation, compute the posterior means $m_1$ and $m_0$ of $S$ after success and failure.
3. Put $\nu=\mathbb E U$. Show that $m^2\le y m_1$ for arbitrary joint laws of $X,U\in[0,1]$ with $\nu>0$. Is this inequality tight in the example?
4. Suppose on each attempt the learner also sees the uniform random number used to generate the success. Its distribution is identical in both environments. Does this additional signal leave the information comparison unchanged?

## Answer key

1. $p=\nu=1/2$, $m=3/8$ and $y=p\nu=1/4$. The shortfall is $1/8$.
2. The posterior probability of the first environment is $3/4$ after success and $1/4$ after failure. Multiplication by $3/4$ gives $m_1=9/16$ and $m_0=3/16$.
3. Cauchy–Schwarz applied to $\sqrt X$ and $\sqrt X U$ gives $m^2\le\mathbb E X\,\mathbb E[XU^2]=p\nu m_1$. Both sides equal $9/64$ here.
4. No. For a uniform draw strictly between $1/4$ and $3/4$, success identifies the first environment and failure identifies the second. An extra signal drawn by a common kernel given the ordinary feedback would preserve the likelihood comparison.
