# A ferry or two bridges

The first action uses two bridges, each with deterministic loss $1/4$. The second action uses one ferry with Bernoulli loss of mean $9/16$. Only the costs on the chosen route are observed.

1. Find the best route, the gap between routes and the gap between the outside leg and the most expensive leg of the best route.
2. Give every leg a confidence interval centered at its true mean, of radius $1/512$. In (7), what are the left and right sides for a rule choosing the ferry with probability $z$? Can the rule put positive mass on it?
3. Now change the ferry mean to $7/16$. Calculate the expected log likelihood ratio contributed by one ferry observation under the original law, in natural units. What information does a bridge choice provide?
4. Suppose the ferry is replaced by two mandatory legs reporting the same coin. Divide each reported loss by two, keeping the trip loss unchanged. Does the information double? Recalculate the outside gaps under the original law.

## Answer key

**1.** The bridges cost $1/2$ together, so they win. The action gap is $1/16$ and the outside gap is $5/16$.

**2.** The left side of (7) is $z(1/16+5/16)=3z/8$. The only sampled outside width is $1/256$ on a ferry play. The right side is $16z/256=z/16$. Thus $z=0$ is required. The narrow box already certifies the ordering of the trip costs.

**3.** The Bernoulli divergence is
$$
 \frac9{16}\log\frac97+\frac7{16}\log\frac79
    =\frac18\log\frac97 .
$$
The two deterministic bridge observations have the same joint distribution in both worlds, giving zero divergence.

**4.** A pair of identical half-coin observations still determines precisely one coin, so the divergence per ferry play is unchanged. Both new outside gaps are $9/32-1/4=1/32$. Their sum now agrees with the route gap. This example illustrates the sensitivity of the source price to the chosen arm representation.
