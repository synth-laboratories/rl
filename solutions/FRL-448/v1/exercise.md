# Exercise · How a tiny chance can control a full round

In a reachability MDP, write $V(s)$ for the probability of eventually hitting the goal under a fixed policy. A fresh chain of $k$ binary coins reaches a state of value $u$ after $k$ heads and a state of value $v$ on the first tail. Each head probability $p_j$ can range over $[1/2-\varepsilon,1/2+\varepsilon]$. In the clock used in the manuscript, the delay chain has entry value a mixture $H=(1-\alpha)T+\alpha U$ with positive head-chain probability $\alpha$. [Manuscript §§2–3](manuscript.md#2-the-transition-graph)

1. Show that the entry value is $v+\bigl(\prod_{j=1}^k p_j\bigr)(u-v)$. For $d\ge1$, $k\le41d$ and $\varepsilon\le1/(256d)$, bound the product between $2^{-k}/2$ and $2\cdot2^{-k}$. Explain why the entry-value identity still works when one exit returns to the entry.
2. Suppose the clock has fully forwarded $B$ and the current actions give $B=A=H$ and $T=B$. Derive $B=U$. If instead $T=y<U$ and $0<\alpha\le1$, show that $H>y$. Which part of the conclusion requires a lower bound on the size of $\alpha$?
3. Compare one Howard round at a binary decision that currently goes to a state of value $y$ and can switch to a state of value $H$. What happens when $H=y$ and when $H>y$? In the counter, why can $C_k$ and $D_k$ switch in separate rounds even though both will eventually use the new signal? [Manuscript §5](manuscript.md#5-the-three-rounds-that-increment-the-counter)

## Answer key

**1. Condition on the first exit.** The all-heads event has probability $p=\prod_{j=1}^k p_j$, and a first tail occurs with probability $1-p$. The entry value is $pu+(1-p)v$. This conditions on exiting the finite chain just once. If an exit returns to the entrance, its continuation value is the same unknown entry value, so the resulting equality is a valid fixed-point equation.

Divide the product by $2^{-k}$. The resulting ratio lies between $(1-2\varepsilon)^k$ and $(1+2\varepsilon)^k$. The lower bound is at least $1-2k\varepsilon\ge1-41/128>1/2$ by Bernoulli's inequality. The upper bound is at most $\exp(2k\varepsilon)\le\exp(41/128)<2$. Each probability may take its own value in the interval.

**2. Solve the closed clock equation.** Substituting $T=B$ into $B=H$ gives $\alpha(B-U)=0$, so $B=U$. In the open comparison, $H-y=\alpha(U-y)>0$. Both conclusions follow from the sign of $\alpha$. Quantitative lower bounds on $\alpha$ matter when the proof compares competing gaps, such as the chain products that separate the bits.

The source proves the strict comparison in `CoinPI.blend_gain`. In this block, `b` is the legal bit index hypothesis and `(rates p b).2.2.2.2.1` supplies positivity of its chain probability. The tactic `linarith` uses positivity of $\alpha(u-y)$ after the mixture is unfolded. [Lean source](lean/Solution.lean)

~~~lean
theorem blend_gain : blend_gain_stmt := by
  intro d p i b y u h
  unfold blend mix
  linarith only [mul_pos (rates p b).2.2.2.2.1 (sub_pos.mpr h)]
~~~

**3. Use the old policy evaluation throughout the round.** If $H=y$, the decision keeps its current action. If $H>y$, it switches. In the first carry round $C_k$ sees the newly favorable score, while $D_k$ still sees the old value at $C_k$ and an exact tie. After the simultaneous update switches $C_k$, the next evaluation exposes the new score to $D_k$, which then switches. Each comparison refers to the values at the beginning of its own round. [Manuscript §5](manuscript.md#5-the-three-rounds-that-increment-the-counter) · [Christ and Yannakakis, §4](https://arxiv.org/pdf/2212.00083v1#page=27)
