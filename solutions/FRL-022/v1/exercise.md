# Which samples count most?

A state has two actions. Action G pays one and action B pays zero. Ignore continuation rewards for the first four questions. Start all estimates at zero. On the $k$th occurrence of the chosen action, update both its Q estimate and the common V estimate a fraction $1/k$ of the way to the reward.

## Questions

1. For the sequence G, G, B, G, what are the successive V estimates? What are the two final Q estimates?
2. What would the last V estimate be if V used $1/n$ on visit $n$ to the state? Which update changed?
3. Let $G_n,B_n$ count the actions through visit $n$. Show that $G_nB_nV_n$ increases by $B_n$ on a G visit and stays fixed on a B visit.
4. Suppose B occurs exactly on the visits with indices $1,4,9,16,\ldots$. Its frequency tends to zero. What does V tend to?
5. Use the assumptions of the [two-door theorem](manuscript.md) for this question and the next. The left room offers G and B, and the right room always pays $r$. Both rooms lead back to the same root. If the root V estimate converges to $h$, how much of its continuation value affects the limiting difference between door Q scores?
6. With $r=3/4$ and exploration probability $n^{-p}$ on the local clock, the left immediate component tends to $1/(2-p)$. For which exponents does the limiting Q comparison favor left? Does an optimal greedy choice ensure that V is accurate?

## Answer key

1. V is $1,1,0,1/3$. The first B press uses step one on V as well as on Q. The final Q entries are 1 and 0.
2. V would be $3/4$, the empirical average. Only its step changed. With zero continuation the Q estimates are unaffected.
3. On a G visit multiply the recursion by $G_nB_n$. The old V coefficient becomes $(G_n-1)B_n$ and the new reward coefficient is $B_n$. On a B visit the old coefficient becomes $G_n(B_n-1)$ and the new reward is zero.
4. Here $B_n=\lfloor\sqrt n\rfloor$ and $G_n\sim n$. The sum of all $B_j$ through $n$ is asymptotic to $2n^{3/2}/3$ by integral comparison. Leaving out the B visits removes at most $B_n^2\le n$. Divide by $G_nB_n$ to obtain $2/3$.
5. The common term $\gamma^2 h$ cancels. The difference equals $\gamma$ times the difference between the two limiting immediate components.
6. Solving $1/(2-p)>3/4$ gives $p>2/3$ in the allowed range $0<p\le1$. At equality the limiting comparison ties. At $p=4/5$ the greedy policy is eventually optimal, yet the left immediate component is $5/6$ and the root V estimate is too low.
