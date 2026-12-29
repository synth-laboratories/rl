# Exercise · When a short policy needs long fractions

## Two conflicting tests

An observation is used at two states. A successful path must take action zero at the first and action one at the second. At either state the reactive policy draws one with probability $p$.

1. What is the largest probability of passing both tests? Why does pre-sampling the private selectors still allow this bound for a path that could have failed earlier?
2. Use three copies of the formula check. Suppose each successful copy takes ten transitions. At discount $1/2$, compute the normalized yes value and an upper bound for the no value. Can a $1/32$ approximation always distinguish these cases?
3. For the mixing construction let $H=30$, $\tau=1/10$ and $\sigma=1/100$. Find $\rho$ and a lower bound on every transition probability for $n$ states. Give bounds separating the yes and no scores for the same three copies.

## A chain with restarts

At $A_i$ action zero restarts and one advances to $B_i$. At $B_i$ one fails and zero moves to the next pair or succeeds after the final pair. The two states of pair $i$ share probability $p_i$ of action one. Success and failure absorb. Success alone earns reward one.

4. With $d=2$ and $p_1,p_2$ strictly between zero and one, find the success and failure probabilities $S,F$ in one attempt. Derive the expected long-run reward from $A_1$. What happens at $p_1=0$?
5. Find the largest $p_1$ giving at least half the supremum for $d=2$. Give an achieving value of $p_2$. Then compute the largest $p_1$ for $d=3$ at the same target.
6. For $d=10$ pairs, how many binary digits are necessary in the denominator of the first entry at the half target, using only the repeated-squaring inequality? Why is the number of digits different if a weight may have an exponent in binary?

## Answer key

1. The product is $p(1-p)=1/4-(p-1/2)^2$, at most $1/4$. Draws at the shared signals are independent of the selector draws and of each other. Conditional on a potential path, success requires the two tests to pass even if some other test is also required. One can sample all the test draws before checking the path.
2. The yes value is $2^{-30}$. The no value is at most $2^{-30}4^{-3}=2^{-36}$. A $1/32$ guarantee gives at least $2^{-35}$ in the yes case, so evaluating the policy to sufficient precision separates the cases.
3. We have $\rho=1/600$. Each entry is at least $1/(60000n)$. For both stationary reward and normalized discounted reward at $\gamma=1-\rho$, the yes score is at least $1-\tau-\sigma=0.89$. The no score is at most $1/64+0.01=0.025625$.
4. Write $a=p_1(1-p_1)$. Then $S=ap_2(1-p_2)$ and $F=p_1^2+ap_2^2$. The remaining probability $1-S-F$ gives a fresh start. The expected long-run reward is $S/(S+F)$, since eventually one of the two absorbing states is reached almost surely. At zero the first state loops forever, so the reward is zero.
5. The supremum is one. For two pairs $S\ge F$ reduces to $p_1/(1-p_1)\le p_2-2p_2^2$. The maximum on the right is $1/8$ at $p_2=1/4$. Thus $p_1=1/9$ is achievable and maximal. For three pairs the maximal first probability is $((1/9)/(2-1/9))^2=1/289$.
6. A positive first entry must be at most $2^{-512}$. Its denominator is at least $2^{512}$, requiring at least 513 binary digits. A binary exponent can specify the scale $2^{-512}$ using the integer $512$, which takes ten digits. That observation alone does not establish the accuracy of a whole policy. Sections 5–6 give the normalization and verification argument.
