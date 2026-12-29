# Three coins and one decision

In a reachability game the sinks have values zero and one. One coin $A$ goes directly to the two sinks. A coin $B$ also goes to the sinks, and a coin $C$ goes to zero or to $B$. Max at a fourth position chooses between $A$ and $C$. Each coin has its own fixed success probability. All probabilities start strictly between zero and one.

1. Show that both strict preferences at Max are possible. How many positional strategies are needed to cover all laws?
2. Require every outcome of every coin to have probability at least $\eta$, where $0<\eta\le1/2$. For which $\eta$ is it still possible for Max to strictly prefer $C$? What happens to the minimum number of strategies at the endpoint?
3. For $\eta=1/3$, maximize the smallest consecutive gap in the order $0<A<C<B<1$. Give a law attaining the bound.
4. Replace $C$ by a Min position with a self-loop and an edge to $B$. Why can the local minimum equation suggest a false positive value there?

## Answer key

1. Write $a,b,c$ for the success probabilities, with success at $C$ meaning a move to $B$. The comparison is between $a$ and $bc$. With $b=c=1/2$ we may place $a$ on either side of $1/4$. Two strategies are needed and suffice.
2. The maximum of $bc-a$ is $(1-\eta)^2-\eta$. It is positive precisely below $(3-\sqrt5)/2$. At equality some laws produce a tie, and choosing $A$ works everywhere. Thus the minimum list length drops to one.
3. The gap $C-A$ cannot exceed $4/9-1/3=1/9$. At $a=1/3$, $b=c=2/3$ the four gaps are $1/3,1/9,2/9,1/3$, giving the optimum.
4. The equation $x=\min(x,b)$ holds at every $0\le x\le b$. Min can loop forever and pay zero, so only zero is the reachability value. The progress test in the manuscript excludes the other choices.
