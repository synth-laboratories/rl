# Which direction is hidden?

A two-dimensional vector $U$ is equally likely to be any of $(1,0),(-1,0),(0,1),(0,-1)$. A learner chooses a test $v$ from this same list. The reported bit has success probability
$$
 q+\frac{\delta}{2}U^\top Fv,
$$
where $q=1/4$, $\delta=1/8$, and $F$ projects onto the orthogonal complement of the current posterior mean. When the mean is zero take $F=I$. Both players see the chosen test and the bit.

1. The first test is $(1,0)$ and the bit is one. Compute the four posterior weights in the order displayed.
2. Which coordinates can the next test use? What is the probability of success for the second test $(0,1)$ given this history?
3. Can a learner who chooses both tests adaptively distinguish this experiment from two independent bits with success probability $1/4$? Could an oracle knowing $U$ improve the expected second reward after the given first history?

## Answer key

The first four likelihoods are $5/16,3/16,1/4,1/4$. They sum to one and the prior was uniform, so these are also the posterior weights. The mean is $(1/8,0)$. Now $F$ keeps only the second coordinate. The posterior probabilities of the two vertical directions agree, so the next test has success probability $1/4$.

For any test, the conditional increment is the inner product of the posterior mean with $Fv$, times $\delta/2$. This is zero by construction. Thus the observable law agrees with that of the independent bits for every rule. An oracle choosing $v=U$ after the specified history has an increment of $1/16$ for either vertical direction and zero otherwise. Its conditional expected gain is $1/32$.
