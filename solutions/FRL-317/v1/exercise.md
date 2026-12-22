# How much does an allocation mistake cost?

Consider independent Gaussian arms with standard deviations $1$ and $2$. The gap between their means is $\Delta>0$ and the total budget is $T$. Let $q$ be the fraction of observations allocated to the quieter arm. For a fixed split with both counts positive, write the variance of the difference of the two means as $V(q)/T$.

## Questions

1. Compute $V(q)$ and find its minimum over $0<q<1$. Compare with an equal split.
2. Take $T=600$ and $\Delta=0.3$. Write the two probabilities of recommending the worse arm using the standard normal upper tail $Q$.
3. Show that the loss in reciprocal variance from moving away from the ideal fraction is quadratic in the displacement. How does a count error of order $\sqrt T$ change the Gaussian exponent $T\Delta^2/(2V(q))$?
4. If a procedure takes two observations per arm, then draws the remaining observations from whichever arm has the larger initial sample mean, can one apply the same fixed-count normal law after conditioning on the final counts?

## Worked answers

**1.** Independence gives $V(q)=1/q+4/(1-q)$. The derivative is $-1/q^2+4/(1-q)^2$. It vanishes at $q=1/3$, and the second derivative is positive. Thus $V(1/3)=9$ and $V(1/2)=10$.

**2.** The difference oriented toward the better arm is normal with mean $0.3$ and variance $V(q)/600$. The two error probabilities are $Q(0.3\sqrt{600}/3)$ and $Q(0.3\sqrt{600/10})$ respectively. Both allocations use the same total number of samples.

**3.** Multiplying through by $1+3q$ verifies

$$
 \frac19-\frac1{V(q)}
 =\frac{(q-1/3)^2}{1+3q}.
$$

If the quieter arm receives $T/3+z\sqrt T$ observations, its exponent drops by $\Delta^2z^2/[2(1+3q)]$. For bounded $z$ the drop is of order at most $\Delta^2$, independent of the budget. To average over a random allocation one must also bound the probability of large $|z|$. That is the purpose of Sections 6–7 of the [paper](manuscript.md).

**4.** In general, no. For $T>4$ the counts reveal which initial mean won. In particular, conditional on arm one receiving every additional observation, the initial mean of arm two was the smaller one. Its conditional distribution is biased downward. The clipped Neyman rule uses estimated variances and independent random draws only. The sharper comparison uses independence of the mean at each fixed prefix length from all variance estimates through that length.
