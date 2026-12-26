# Exercises on sampling from approximate prefix masses

Let $P$ be a law on length-$n$ sequences. An oracle $h$ returns exact normalized leaf masses and satisfies $P(w)/R\le h(w)\le RP(w)$ elsewhere, with $h(\varnothing)=1$. At a current anchor $v$, a predictor supplies conditional cylinder probabilities $q(u\mid v)$. The sampler tests extensions using a threshold $M\ge\kappa R^2$.

## Questions

1. Show that a response satisfying $h(u)>Mh(v)q(u\mid v)$ implies $P(u\mid v)>\kappa q(u\mid v)$. Why can the sampler use this feedback without knowing $P(u\mid v)$?
2. Suppose the predictor averages conditional laws over $S$ candidates. Prove that fewer than half can give the witnessed extension probability strictly above twice that average. Why would averaging joint and parent masses separately change the argument?
3. A trial starts at $w$ with $h(w)=1$. It reaches a node $z$ before testing survival with proposal probability $3/4$, and $h(z)=1/10$. It survives, resets the anchor to $z$, and then stops there because of a child witness. Compute the thinning probability, the probability that the trial inspects the children of $z$, and the emission probability for $M=4$.
4. At unknown global scale, two survivors have probability pairs $(1,0)$ and $(0,1)$ at the selected leaves. A third candidate may have no mass at either leaf. Explain why a raw answer $(0,0)$ defeats a cross-product test alone. Give a test that preserves the true candidate and makes progress.
5. Let the target be the point mass at $00$ and take $R=2$. Set $h(0)=3$ and leave all other replies exact. Explain why errors on children off the sampled path say nothing about the event used in the corruption theorem here.
6. Suppose the current softmax parameter is $z$ and the witnessed log segment likelihood $f$ is concave with gradients of norm at most $G>0$. Show why a factor-two violation leaves the entire ball of radius $\log(2)/(2G)$ around the true parameter on the same side of the cut.

## Worked answers

1. Since $h(u)\le RP(u)$ and $P(v)\le Rh(v)$, the ratio $h(u)/h(v)$ is at most $R^2P(u\mid v)$. The strict oracle inequality therefore implies the target inequality. The sampler observes both values used in the test from its own conditional predictor and the oracle.
2. If $k$ candidates remain, their contributions total strictly more than $2k$ times the old mean. The total over all $S$ candidates is $S$ times the mean, and all contributions are nonnegative. Once there is a witness the mean is positive and hence $2k<S$. A ratio of means weights each candidate's conditional by its probability of the anchor, so it need not bound the number of survivors.
3. The thinning probability is $(1/10)/(3/4)=2/15$. The unconditional inspection probability is $(3/4)(2/15)=1/10$. A surviving trial resets its ratio to one, then emits with probability $1/4$. The unconditional emission probability is $1/40$, equal to $h(z)/(Mh(w))$.
4. The cross product against two zeros is zero for every candidate. Also require the candidate and returned pairs to have the same zero pattern. A positive common scale preserves zeros, so this retains the true law and discards both displayed candidates. For a nonzero returned pair, the cross product already prevents two nonproportional pairs from both surviving.
5. The target always visits parent $\varnothing$, whose sampled child $0$ is bad. The sibling $1$ and all other off-path children are exact, so the off-path error sum is zero. The theorem counts every child of each visited parent, including $0$. The bad-parent event therefore has probability one.
6. Concavity gives $\langle\nabla f(z),\theta^\star-z\rangle\ge f(\theta^\star)-f(z)>\log 2$. Replacing $\theta^\star$ by a point at distance at most $\log(2)/(2G)$ can reduce the inner product by at most $\log(2)/2$. The whole ball scores above $\log(2)/2$, while $z$ scores zero. The cut can use any threshold strictly between these values.

[Manuscript and further results](manuscript.md)
