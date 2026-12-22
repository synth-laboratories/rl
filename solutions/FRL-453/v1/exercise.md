# Can a perfectly fitted predictor be wrong about two rooms?

There is one action. The transition probabilities from rooms $0$ and $1$ are $(2/3,1/3)$ and $(1/6,5/6)$, respectively. Use $d=\rho=(1/3,2/3)$, discount $1/2$ and two candidates. Use the objective of [the question](../../../questions/FRL-453/v1). Let $p_s=P_s(0)$ and write $z_s$ for the old classifier's first-slot probability on the ordered pair $(0,1)$ at room $s$.

## Questions

1. Check stationarity. Suppose a fair coin is tossed after every move and the process stops on the first heads. Derive and solve a pair of equations for the probability $m_s$ of stopping in room zero from each starting room.
2. Let $r_s$ be the first-slot probability on $(0,1)$ under a proposed new table. On which of the four ordered pairs can the new logits affect the log score? Find the coefficients of $\log r_s$ and $\log(1-r_s)$ in the conditional objective, showing how the shared candidate pair enters.
3. Find the unique maximizing probability in each row. Show that the maximum absolute difference between the scores of two updated tables is at most $8/15$ times the maximum difference before the update. Check the fixed point $(12/17,6/17)$ and give finite logits that attain it.
4. Derive the conversion from a mixed-pair probability to the forecast for room zero. Compute both row errors in $\ell_1$. If the reward is one in room zero and zero in room one, how large is the error in the expected reward at the stopping time from each starting room?
5. Suppose we replace each draw of a candidate pair by the arithmetic mean of the log-objective contributions of 100 independent pairs, computing the old weight on its own pair each time. Does the population fixed point change? What different prediction does the [large-candidate calculation](manuscript.md) give for using $2N$ candidates in each list instead of $N$ when $N$ is large?

## Worked answers

**1.** The probability of room zero after a step from $\rho$ is $(1/3)(2/3)+(2/3)(1/6)=1/3$. The other probability is its complement, so $\rho$ is stationary. After the first move the coin either stops the process or lets it continue from the room just reached. Thus $m=p/2+Pm/2$. The first equation gives $4m_0-m_1=2$ and the second gives $-m_0+7m_1=1$. Hence $m_0=5/9$ and $m_1=2/9$.

**2.** The pairs $(0,0)$ and $(1,1)$ always give first-slot probability one half. On the mixed pairs $(0,1)$ and $(1,0)$ it is $r_s$ and $1-r_s$, respectively. The immediate mixed-pair probabilities are $2p_s/3$ and $(1-p_s)/3$, both weighted by $1/2$. In the recursive term each mixed pair has probability $2/9$, and the factor $N$ cancels the discount. Conditional on the next room $t$, the old probabilities for those same pairs are $z_t$ and $1-z_t$. Averaging over $t$ gives
$$
 U_s=p_s/3+(2/9)(Pz)_s,\qquad
 V_s=(1-p_s)/6+(2/9)(1-(Pz)_s).
$$
These multiply $\log r_s$ and $\log(1-r_s)$, respectively.

**3.** The derivative is $U_s/r_s-V_s/(1-r_s)$ and the second derivative is negative. The maximizing probability is $U_s/(U_s+V_s)$, strictly between zero and one. The denominator is $1/2$ for room zero and $5/12$ for room one. Substituting $P$ gives
$$
 \begin{aligned}
 r_0&=4/9+(8/27)z_0+(4/27)z_1,\\
 r_1&=2/15+(4/45)z_0+(4/9)z_1.
 \end{aligned}
$$
The nonnegative row sums of the linear part are $4/9$ and $8/15$. The triangle inequality gives the claimed bound. Substituting the proposed fixed point gives $r_0=12/17$ and $r_1=6/17$. Take the logarithms of $(12,5)$ and $(6,11)$ for the two logit rows. Row constants are arbitrary.

**4.** The ratio of exponentiated logits is $r/(1-r)$. Multiplication by the reference odds $1/2$ and conversion back from odds to probability gives $r/(2-r)$. Thus the forecasts for room zero are $6/11$ and $3/14$. The $\ell_1$ errors are
$$
 2(5/9-6/11)=2/99,\qquad
 2(2/9-3/14)=1/63 .
$$
The expected indicator reward equals the probability of room zero. Its forecast is too small by $1/99$ or $1/126$ depending on the starting room.

**5.** No. Linearity of expectation preserves the objective when the same sampling law is repeated and averaged. Each old weight still uses the same pair as its corresponding log score. With more candidates inside a list, the denominator changes. By the written expansion for this chain the limiting error is $2/(81N)+O(N^{-2})$. Dividing the expansion at $2N$ by that at $N$ gives a ratio tending to $1/2$. This is a statement about exact population fits after convergence. It does not specify the error of fitting a fixed finite dataset.
