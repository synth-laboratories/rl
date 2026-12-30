# An estimated gap can keep a bad arm in play

Consider two independent arms. Both have Gaussian noise of variance one. The first has mean $1/2$, the second has mean zero. Suppose we have sampled the first 9,999 times and the second 400 times, and both sample averages happen to equal their true means.

All three rules in the manuscript use the same ridge estimate and the same information about the next observation. Each chooses the distribution minimizing the square of its average estimated gap divided by its average information gain. Here is how often they would choose the worse arm on the next draw.

* Subtract each predicted mean from the highest upper confidence bound. The probability is about **8.1%**.
* Subtract each lower confidence bound from that same upper bound. The probability rises to about **11.5%**.
* Put a confidence bound directly on each difference of means. The probability falls to **zero**.

Why such a difference? The first two rules still assign a positive cost to playing the first arm. The third rule compares the first arm with itself at zero cost. Once no other comparison is positive, there is no reason to sample the second arm on that round.

## What happens over many rounds?

For the first two rules the proposed regret law grows as $\sqrt{T\log T}$ when the best action is nonzero and the action vectors span at least two dimensions. The manuscript gives the constant. Samples of the best arm still reveal information, and accounting for that information changes the constant.

For action vectors of norm at most one, the third rule's analysis bounds expected regret by a polynomial in dimension times $\log(eT)/\Delta$, where $\Delta$ is the smallest positive gap. No elimination phase is used. On independent arms the leading coefficient can nevertheless exceed the best allocation's coefficient by an arbitrarily large factor. A single close competitor can force extra observations of every distant competitor.

The catalogue bounds the parameter but allows actions of any size. Under that literal reading, neither proposed uniform bound holds. Even actions one unit apart can share a huge offset that inflates the original confidence radius. The manuscript shows how separating out the first observation restores a logarithmic bound for the pairwise rule on sets of diameter one.

These distinctions matter when using the phrase “plain IDS.” The [asymptotically optimal algorithm in the question's primary paper](https://arxiv.org/pdf/2011.05944v1#page=11) has both a different information gain and an exploitation rule.

The [formal checks](review/scope.md) cover a finite calculation. The asymptotic results are manuscript claims. Human review and priority are pending.
