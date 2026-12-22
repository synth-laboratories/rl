# Can equal means and variances hide different risks?

Take the weaker arm to pay $2/5$ on every pull. The better arm follows one of two laws. Under law A it pays $0$ with probability $1/5$ and $5/8$ otherwise. Under law B it pays $1$ with probability $1/5$ and $3/8$ otherwise. Use the full bounded-class index from [the paper](manuscript.md), even when the payoffs can take only two values.

## Questions

1. Check that the two better arms have the same mean and variance. Compute $\mathbb E(1-X)^3$ under each law.
2. Under which law does the third moment of pseudo-regret grow as a power of the horizon divided by a power of its logarithm?
3. Does the difference persist with continuous rewards? Replace each better reward $X$ by $X'=(999X+U)/1000$, with $U$ independent and uniform on $[0,1]$.
4. What would a comparison of expected pseudo-regrets alone tell you about these risks?

## Worked answers

**1.** Both means are $1/2$ and both second moments are $5/16$, so both variances are $1/16$. The two third moments of the shortfall from one are
$$
\mathbb E_A(1-X)^3=\frac{31}{128},\qquad
\mathbb E_B(1-X)^3=\frac{25}{128}.
$$

**2.** The threshold $(1-2/5)^3=27/125$ lies strictly between the two. Both second moments of the shortfall are $5/16<(3/5)^2$. Thus $2<c_A<3<c_B$. For example, $c_B=\log(5/4)/\log(25/24)$, since only one of its two payoffs contributes a positive factor. Under A the third moment grows as $\Theta(T^{3-c_A}/(\log T)^{c_A})$, while under B it grows as $\Theta((\log T)^3)$. The pseudo-regret is $N_2(T)/10$ in both experiments.

**3.** Each perturbed law has a density on two short intervals. Independence preserves equal means and equal variances across the pair. Since $|X'-X|\le1/1000$, the third moments of the shortfall change by at most $3/1000$ by the mean-value theorem. Neither can cross $27/125$. The same argument with $2/1000$ keeps both second moments below $(3/5)^2$. The exponents can change, but the two growth regimes persist. For a continuous density function take $U$ with density $6u(1-u)$ on the unit interval instead. The argument is unchanged.

**4.** The expected pseudo-regrets are both of logarithmic order. Their leading constants may differ. The common growth order gives no warning that the third moments have different orders. Rare, long runs on the weaker arm can dominate the higher moments even with a fixed positive gap.
