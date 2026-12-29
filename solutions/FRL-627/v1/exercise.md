# The nearly invisible arm

There are $257$ arms. The first has scalar feature one and all others have feature zero. The reference means are $(1/8,0,\ldots,0)$. Use independent standard Gaussian noise. Suppose a policy has expected regret at most $32$ on the reference in $4096$ rounds.

1. Show that some zero-feature arm $i$ has expected pull count at most one. Change its mean to $1/4$ and keep every other mean fixed. What is the uniform linear approximation error of the new vector?
2. Show that the relative entropy of the reference history law with respect to the changed history law is at most $1/32$. Why can we use the reference count even for an adaptive policy?
3. Use Pinsker's inequality to lower bound regret after the change. Compare your bound to the trivial loss of never changing away from the first arm.
4. If the policy has exactly zero expected reference regret, can it ever sample the improved arm on the changed instance?

## Answer key

Each pull of a zero-feature arm costs $1/8$ in the reference, so the total expected count is at most $256$. Average over the $256$ arms. The new approximation error is $1/4$ because every linear prediction there is zero and coefficient $1/8$ fits all other means.

At a fixed observed history the action kernel is the same in the two experiments. The reward divergence is zero off $i$ and $(1/4)^2/2=1/32$ on $i$. The chain rule averages this conditional divergence under the first law.

The expected fraction of pulls of $i$ can increase by at most $\sqrt{(1/32)/2}=1/8$. Consequently the expected number of other pulls is at least $4096-1-512=3583$. Each loses at least $1/8$, giving regret at least $3583/8$. Staying on the first arm costs $512$.

With zero reference regret the reference count has expectation zero. The same calculation gives zero relative entropy, so the changed law also has zero probability of sampling that arm.
