# Which clock should a duplicate test use?

In one group, two arms have the same unknown mean. Their independent rewards lie in $[0,1]$. For a deterministic prefix length $m$ write $Y_m=Z+\sum_{i=1}^m(X_i-X'_i)$, where $Z$ is a single independent standard normal reused for the entire group. Let $s$ be the number of pulls so far and $m$ the smallest count of any arm.

## Questions

1. With $s=10{,}000$ and $m=100$, find the discard threshold $4\sqrt{m\log m}$ and the exploration threshold $4\sqrt{m\log s}$. If the smallest absolute pair statistic is 100, what does each procedure do?
2. Show that for fixed $m\ge1$, the chance that this equal-mean pair passes the exploration threshold is at most $2s^{-16m/(m+2)}$.
3. At an actual decision the prefix length is random. Can one still give a summable upper bound on the probability of an ordinary index decision at clock $s$?
4. A procedure could spend a long time sampling least-tried arms. Why does this also have finite expected cost in a group with a duplicate?

## Worked answers

**1.** The thresholds are about 85.8 and 121.4. Both policies keep the group. Original nested UCB picks an arm with largest index. The modified policy picks a least-sampled arm because 100 falls below the second threshold. The choices might coincide.

**2.** Hoeffding’s lemma applied separately to the two centered rewards gives a product bound $\exp(\lambda^2/4)$ for the moment generating function of a difference. Multiplying over $m$ independent pairs and including the Gaussian gives $\mathbb E e^{\lambda Y_m}\le\exp((m+2)\lambda^2/4)$. At threshold $z$ optimize the exponential bound with $\lambda=2z/(m+2)$, then bound both signs. The resulting $2e^{-z^2/(m+2)}$ has the required form.

**3.** The chance of reaching this clock and then making an ordinary choice is at most the chance of passing the stronger threshold for some $1\le m\le s$ on the pre-generated reward streams. Each term is at most $2s^{-16/3}$. Their sum is at most $2s^{-13/3}$. Conditioning on having reached clock $s$ could bias the prefix, which is why the calculation includes reaching the clock in the event.

**4.** There are at most $K$ forced steps while the minimum stays at $m$. Each such step removes an arm from that minimum. To take any of them the pair must pass the original threshold. Apply part 2 with the threshold parameter $s=m$. The expected number of forced steps is at most $2K\sum_{m\ge1}m^{-16/3}$. The [paper](manuscript.md) separately accounts for groups with all types present.
