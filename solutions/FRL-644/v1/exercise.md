# One rare decision

At the root two laws choose the rare branch with the same probability $1/100$. On the rare branch the next bit is surely zero under $P$ and surely one under $Q$. On the common branch the probabilities of zero are $400/841$ and $441/841$ respectively.

1. Compute total variation and squared Hellinger distance for the complete paths. Use $D=\sum(\sqrt P-\sqrt Q)^2$.
2. Give the root zero charge. At the rare node put charge four on $P$ and zero on $Q$. At the common node put zero on $P$ and $2/841$ on $Q$. Do these choices dominate the local squared distances? Compute the expected costs when the accumulated charge is capped at one on each path. Check (3).
3. Suppose the rare branch instead lasts a million steps and the conditional laws remain distinguishable after the first bit. Why can further tests be expensive in an uncapped estimate even when the contribution to total variation stays small?
4. If two policies agree on the state frequencies at every time, must the state paths have the same law?

## Answer key

1. The rare conditional distances are one and two. In the common branch the square roots are $20/29$ and $21/29$, interchanged at the other outcome. Hence
$$
 \mathrm{TV}=\frac1{100}+\frac{99}{100}\frac{41}{841},\qquad
 D=\frac2{100}+\frac{99}{100}\frac2{841}.
$$
2. The charges dominate, with equality in the common branch. The capped costs are $1/100$ and $(99/100)(2/841)$. Their sum multiplied by 14 is less than $1/5$ and larger than $D$.
3. The uncapped sum can charge order one at each further step even though the paths have already separated. The rare event has probability $1/100$ and its contribution to total variation cannot exceed that. The cap avoids charging the same path repeatedly.
4. No. Start with a fair bit. One policy keeps it and another flips it. Both bits are marginally fair under either policy, but the two path laws have disjoint support. A time-additive state reward cannot distinguish the policies, whereas a reward for matching bits can.
