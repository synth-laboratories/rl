# How many failures hide a good coin?

Work with three independent Bernoulli arms of means $(3/4,1/2,1/2)$, confidence parameter $\delta=1/2$ and the [original LUCB1 rule](../../../questions/FRL-316/v1/). At count $n$ and decision round $r$ the radius is

$$
 b(n,r)=\sqrt{\log(15r^4/2)/(2n)}.
$$

## Questions

1. Suppose an arm has seen only failures. What is the smallest positive integer count $m$ that puts its upper bound strictly below $1/2$ at every round $r\le T$?

2. The best arm begins with $m$ failures. Both fair arms have positive prefix averages and both of their intervals always contain $1/2$ through $T$. Why can LUCB1 neither stop by $T$ nor take the $(m+1)$-st observation from the best arm by then?

3. On each fair stream require the first bit to be one and every prefix of size $n$ to have average within $\sqrt{2\log(n+1)/n}$ of $1/2$. Use Hoeffding and a union bound to give a positive lower bound on this event independent of $T$. What lower bound on the stopping tail follows?

4. Change the last mean to $0.49$. Which part of the construction fails? Explain why the gap from the best arm to the next best cannot by itself determine whether the tail is exponential.

## Answer key

1. The largest radius is at $T$, and the inequality requires $m>2\log(15T^4/2)$. Thus $m=\lfloor 2\log(15T^4/2)\rfloor+1$. The strict inequality removes dependence on tie-breaking.

2. So long as the best arm has at most $m$ observations, a fair arm leads. Its lower bound is at most $1/2$. The other fair arm offers an upper bound of at least $1/2$, which the challenger must match or exceed. Once the best arm reaches $m$ observations it cannot be the challenger. These two facts preserve the conditions for the next round.

3. The size-one condition holds for either outcome. From the probability $1/2$ of an initial one, subtract at most $2\sum_{k=3}^\infty k^{-4}\le 2\int_2^\infty x^{-4}\,dx=1/12$ for failures at later prefixes. This leaves $5/12$ on each stream. At any decision $r$ the count $n$ is at most $r-1$, so the actual interval contains $1/2$ on this event. Independence across the three streams gives

   $$
   \Pr(\tau\ge T)\ge(5/12)^2\,4^{-m}
    \ge\frac{(5/12)^2}{4}(15/2)^{-2\log4}\,T^{-8\log4}.
   $$

   For the final bound use $m\le 2\log(15T^4/2)+1$. The [paper](manuscript.md) also allows some successes on the good arm to obtain the sharp exponent.

4. A heavily sampled third arm now tends to $0.49$ while its confidence radius shrinks. Keeping its interval at $1/2$ indefinitely no longer has positive probability. Section 3 of the paper shows that any long run contains a heavily sampled pair. With three distinct means, such a pair staying close requires an exponentially unlikely deviation. Both examples have the same gap of $1/4$.
