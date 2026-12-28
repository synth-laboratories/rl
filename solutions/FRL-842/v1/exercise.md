# A shared successor

An agent starts uniformly at one of three edges of a triangle. Either action leads to an endpoint. Edge rewards are zero. Each endpoint is absorbing, with one action worth zero and one worth one. The discount is \(1/2\). Give the zero action data mass \(1/20\) at every vertex and the good action mass \(1/10\). Divide the remaining mass equally over the six edge-action cells. The true reward range is one.

1. What is the least cost to allow the bad action at one vertex under an optimal proxy policy?
2. At error budget \(1/20\), what is the largest normalized regret of any proxy optimizer?
3. At error budget \(1/10\), is the distribution safe for regret threshold one?
4. Suppose one affine constraint were violated at each of two unsafe distributions. Could it accept their midpoint strictly?

## Answer key

**1.** The cost is \(1/20\). The weighted triangle inequality gives the lower bound. Raising the bad reward to one realizes a tie at this cost.

**2.** It is \(2/3\). Only one vertex can be flipped. It touches precisely two edges. Leave all edge rewards unchanged and route each of those two edges to the flipped endpoint. All vertex maxima coincide, so that routing is optimal.

**3.** No. Two vertices cover the triangle. Raising both bad rewards to one costs exactly \(1/10\), allows regret one, and violates the strict safety test.

**4.** No. The value of an affine function at the midpoint is the average of its endpoint values. This is why a family of unsafe points with all pairwise midpoints safe forces distinct constraints.
