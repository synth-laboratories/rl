# How much exploration buys protection against an unseen reward?

An arm always pays one. Its competitor has paid zero every time you tried it. A safe decision seems obvious until you consider an alternative law for the competitor. With probability $z$ it pays $2/z$ and otherwise it pays zero. Its mean is two. If you tried it $n$ times, the probability of seeing exactly the same zeros is $(1-z)^n$.

The price of protecting against such a switch depends on how large a reward is allowed to hide. [Genalti and Metelli](https://arxiv.org/pdf/2607.29460#page=9) already give the main polynomial tradeoff for unknown moments, up to logarithms. This proposal removes those factors and studies the effect of limiting the scales on which a policy is scored.

## A single budget across orders

Let $X=T/K\ge1$ be rounds per arm, and suppose the moment of order $1+e$ is at most $U^{1+e}$, with $0<e\le1$ and $U\ge1$. Neither parameter is supplied. A policy chooses a budget $1\le m\le X$. Its proposed expected regret bound, in units of $U$, is
\[
 C\left(Km+T\min\{m^{-e/(1+e)},(U/m)^e\}\right).
\]
The constant is universal. To compare policies, take the worst normalized regret over roots $1\le U\le B$. At **each** cap $B$, including infinity, every policy pays at least a constant times this expression with $U$ replaced by $B$ for some one budget $m$ common to all orders. The lower-bound budget can change when the cap changes.

For example, at unbounded scale $m=X^{2/3}$ preserves the finite-variance rate and gives the best possible orders compatible with that choice. The same policy has a stronger guarantee on the unit scale. Yet even there no policy can obtain the individually balanced exponent $(1+e)/(1+2e)$ for every order. The conflict already occurs between $e=1$ and $e=1/8$. The heavier class then requires at least order $T^{11/12}$ for fixed $K$ if the finite-variance guarantee is $O(T^{2/3})$. The proposed simultaneous target would require $T^{9/10}$.

## Why use tournaments of different sizes?

At each stage a tournament compares groups of arms and keeps a winner in each group. A binary tournament can accumulate too much error as $e$ approaches zero. The algorithm tries several group sizes, spending progressively less on each. For every possible order, one choice makes the errors decrease geometrically at a uniform rate. A fresh comparison among the winners selects an arm that continues to be measured with raw observations. Other arms must also pass a check based on clipped observations.

[The manuscript](manuscript.md) gives the proof, including the different fixed-instance costs of the two scale requirements. [The formal scope](review/scope.md) explains the lower-bound model and which estimates are checked. The claims are proposals pending human review. Priority remains unestablished.
