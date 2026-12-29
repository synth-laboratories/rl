# A hidden advantage in every context

There are $s$ contexts and a bit $b$. Reward equals the current bit. Each action is an index $k$ and a sign $u\in\{-1,1\}$. The next context is uniform. Independently, the next bit has mean $1/2+u\theta_{jk}$. In each context exactly one coordinate of $\theta$ is nonzero and equals $a$ or $-a$, with $0<a\le1/4$. The exploratory actions are uniform. Write $H=1/(1-\gamma)$.

1. From an arbitrary state and action, when is the distribution of the state and action exactly uniform? What does the statistic $Z=u(2b'-1)$ reveal?
2. Compute the optimal value at $(j,b)$. For a fixed index and fixed context, average the two optimal Q entries at $b=0$ over both signs. How does this average change if the amplitude is halved?
3. Set $s=m=1$, with $m$ the number of indices. Draw the sign of the sole entry once, uniformly. For one observation and for two observations compute the second moment of the mixture likelihood ratio under the fair law.
4. Consider two probability densities $f,g$ with respect to the same law. Suppose the expectation of $\min(f,g)$ is at least $1/2$. If a scalar target takes values $x$ and $y$ in these experiments, what is a lower bound on the larger expected absolute loss of any common estimator? Apply it to part 2.

## Answer key

1. Two steps suffice. After the first step the new context and action are independent uniforms, and the next randomized sign cancels the advantage in the bit mean. Given $j,k$, $Z$ has mean $2\theta_{jk}$. Fresh signs, the initial bit at stationarity and the final context recover the rest of the path from those observations.
2. The best sign and index give success probability $1/2+a$ at every step. Thus $v^*(j,b)=b+\gamma H(1/2+a)$. Fixing just the first action and averaging its signs gives $\gamma/2+\gamma^2 H(1/2+a)$. Halving $a$ decreases this by $\gamma^2 H a/2$.
3. With one observation the likelihood ratio is identically one. With two fair signs $Z_1,Z_2$ it is $1+4a^2 Z_1Z_2$. The second moments are $1$ and $1+16a^4$. Redrawing the hidden sign at each observation would erase this difference.
4. Weight the triangle inequality by $\min(f,g)$ and integrate. The sum of the two risks is at least $|x-y|/2$, so one risk is at least $|x-y|/4$. In part 2 the result is $\gamma^2 H a/8$ if the overlap condition holds for the mixtures. The larger error of the two individual entries dominates the error of their average.
