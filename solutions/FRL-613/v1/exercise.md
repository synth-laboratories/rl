# Two competing rewards

There are two arms. The first always pays $a>0$. The second always pays zero in the reference problem. In another problem it pays $2a/z$ with probability $z$ and zero otherwise. Both problems are run for $T$ rounds. The policy may respond to everything it has observed.

1. Let $N$ denote the number of pulls of the second arm on the reference path. Couple the observations until the first nonzero reward from the second arm. Show that the regret on the second problem is at least $a\mathbb E[(T-N)(1-z)^N]$. Explain why replacing $N$ in the exponent by the count on the second problem would require another argument.
2. Compute the $(1+e)$-moment root of the changed arm. If $z=a/(8m)$ with $a\le1$, find the largest feasible $a$ up to an absolute constant when the allowed root is $U$. Repeat for $z=1/(8m)$ and $a\ge1$.
3. At $U=1$ suppose the finite-variance regret never exceeds $C T^{2/3}$. Use a gap shrinking with $T$ to force a lower bound of order $T^{11/12}$ at $e=1/8$. Which instance is allowed to change with the horizon?
4. If instead both observations always lie in $[0,1]$, which part of the construction stops working?

## Answer key

1. Expose a reference history, including all the policy's randomness. None of its $N$ attempts succeeds with probability $(1-z)^N$. On that event all choices are unchanged and the cost of the first arm is $a(T-N)$. The other histories have nonnegative regret. Counts after a success can depend on that success, which prevents the same conditioning argument on the changed trajectory.
2. The root is $2az^{-e/(1+e)}$. Write $t=e/(1+e)$. In the first regime the upper limit on $a$ is $\min\{1,(U/(2(8m)^t))^{1+e}\}$, of order $\min\{1,U^{1+e}m^{-e}\}$. In the second regime the upper limit is $U/(2(8m)^t)$ and an admissible gap at least one exists only when this limit reaches one.
3. Choose $m=\max(1,C)T^{2/3}$ and $a=m^{-1/8}/64$. Then $z=a/(8m)$ fits the unit class by the previous calculation. On the reference path $\mathbb E N\le m/a=o(T)$, and $z\mathbb E N\le1/8$. Bernoulli's inequality in part 1 gives at least $aT/2$ for all large $T$. Both the gap and the competing law depend on $T$, while the two moment classes remain fixed.
4. The rare reward in the first regime is $16m$. Its magnitude violates the support restriction for every $m\ge1$.
