# Spend the budget on one direction

Take $D=1$, $p=2$, $\xi=1/16$ and $\alpha=\xi/16$ with ordinary labels. Use the two-context design of the proof.

1. How often is the first axis selected, and how often is the pair informative?
2. What is the limiting threshold? Compare it with the small-ratio approximation.
3. If the randomized-response parameter is $r=1/2$, what happens to this threshold when the adversary acts after the channel? What if it acts before?

## Answer key

**1.** The first context occurs with probability $2\xi=1/8$. The two actions differ half the time, so an informative pair occurs with probability $1/16$.

**2.** The threshold is $\tfrac12\log(9/7)$, about $0.12566$. The linear approximation is $2\alpha/\xi=1/8$.

**3.** After the channel the effective ratio is $1/8$, giving $\tfrac12\log(5/3)$, about $0.25541$. Before the channel the limiting threshold remains $\tfrac12\log(9/7)$. Finite-sample fluctuations can still increase in either protocol.
