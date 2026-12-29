# How large a pulse should we buy?

Take globally Lipschitz costs and a peak input limit proportional to $T^{1/4}$. Work in one input direction. Ignore fixed constants and integer rounding. A pulse of size $a$ costs $a$. The expected accumulated error after $N$ separated signed pulses costs at most $T/(a\sqrt N)$, in the units used below. Assume $1\le a\le T^{1/4}$.

1. Balance the two terms $Na$ and $T/(a\sqrt N)$. What size and number of pulses give the best order?
2. In the lower bound, let $e$ be the magnitude of the unknown response and $d=1+\lfloor\log_2 T\rfloor$. Suppose a learner pays at most $eT$ in movement and excursion costs on average. Its squared total variation distance between signs is at most
$$
 1280(e^2 d^3+\min\{e,e^2 U\})eT,\qquad U=T^{1/4}.
$$
Choose $e$ to make the distance at most $1/2$ for sufficiently large $T$. What is the resulting order of the testing penalty $e(T-1)/2$?
3. What changes if we require the learner to use a single pulse?

## Answer key

Balancing gives $N=T^{2/3}a^{-4/3}$ and cost $T^{2/3}a^{-1/3}$. This decreases with $a$. Take $a=T^{1/4}$, $N=T^{1/3}$ and total cost of order $T^{7/12}$. In fact, for any $N$ one of the terms is at least their common value at the balance point. The number of rounds used for a fixed dimension and logarithmic spacing fits for large $T$.

Set $e=cT^{-5/12}$ with a small fixed $c>0$. Now $eU=cT^{-1/6}\le1$ and the upper bound on squared distance becomes
$$
 1280 c^3(1+d^3 T^{-1/4}).
$$
Choose $c=1/256$, for example. The testing penalty is of order $T^{7/12}$. If the average cost exceeds $eT$, the learner already pays that order by the first term in the regret comparison.

For $N=1$ the two-term expression is $a+T/a$. Its unconstrained minimum is at $\sqrt T$. The cap forces $a\le T^{1/4}$, so even at the best feasible choice this expression has order $T^{3/4}$. This last calculation concerns the displayed performance bound for a one-pulse design. It is not a lower bound on every possible identification method.
