# Convergence of modified cross-entropy updates with arbitrary greedy ties

**No.** Ties do not obstruct convergence of the action values. We prove the sufficiency statement in [FRL-024](../../../questions/FRL-024/v1/), drawn from [Laroche and Tachet des Combes, Theorem 3](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=4).

## Theorem

Consider any nonempty finite state set, a common set of $m\ge2$ actions, finite expected rewards $r(s,a)$, stochastic rows $P(\cdot\mid s,a)$ and discount $0\le\gamma<1$. Start from any finite table of logits. Write $\pi_t$ for its statewise softmax and $V_t,Q_t$ for the exactly evaluated discounted values. Thus

$$
Q_t(s,a)=r(s,a)+\gamma\sum_{u} P(u\mid s,a)V_t(u),
\qquad V_t(s)=\sum_a\pi_t(a\mid s)Q_t(s,a).
$$

At every time and state choose any single $g_t(s)$ maximizing $Q_t(s,\cdot)$. Take arbitrary finite weights $w_t(s)\ge0$ satisfying $\sum_{t\ge0}w_t(s)=\infty$ at every state. The [modified update, equations (12)–(13)](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=3) adds

$$
u_t(s)=w_t(s)\bigl(1-\pi_t(g_t(s)\mid s)\bigr)
$$

to the chosen logit and subtracts $u_t(s)/(m-1)$ from every other logit in that row.

Then $V_t\to V^\star$ and $Q_t\to Q^\star$ in the maximum norm. The weights and selections can depend on earlier iterates. For random choices this is a pathwise conclusion wherever the hypotheses hold. There is no bound on individual weights beyond finiteness.

## Improvement and existence of a limit

Adding a common scalar to a logit row leaves the probabilities unchanged. After each update, add back the common decrement to that row. Equivalently, maintain shifted logits $z_t$ starting at the original table, with only the selected logit increasing. Its increment is

$$
b_t(s)=\frac{m}{m-1} w_t(s)\bigl(1-\pi_t(g_t(s)\mid s)\bigr).
$$

Use the realized selections throughout, even if the original tie rule inspected the unshifted logits. Induction shows that the shifted and original tables differ by a row constant at every time.

At state $s$ the unselected probabilities all scale by the same number $\rho\in(0,1]$, the old softmax denominator divided by the new one. The new distribution is $\rho\pi_t+(1-\rho)\delta_{g_t}$ at this state. It weakly increases the mean of $Q_t(s,\cdot)$. Consequently the evaluation operator of $\pi_{t+1}$ maps $V_t$ to a vector at least $V_t$. Iterating this monotone discounted contraction gives $V_{t+1}\ge V_t$.

The bound $\lVert r\rVert_\infty/(1-\gamma)$ thus gives a finite limit $V_\infty$. By the evaluation formula $Q_t$ converges to $Q_\infty=r+\gamma P V_\infty$. We have yet to prove that this limit is optimal.

## A logit left behind

Fix a state and suppress it in the notation. Fix any action $a$ which is never selected from some time $T$ onward. Its shifted logit is then constant. Every other shifted logit is nondecreasing, so $\pi_t(a)$ has a limit. Suppose that limit is $p>0$. For $t\ge T$,

$$
b_t\ \ge\ w_t\pi_t(a)\ \ge\ p w_t .
$$

The sum of all shifted logits must therefore grow without bound. With finitely many actions the largest shifted logit tends to infinity. Hence the denominator of the softmax tends to infinity while the numerator of $a$ is constant. This contradicts $p>0$. The action's probability must tend to zero.

## Identifying the limit

Let $G$ be the full set of maximizers of $Q_\infty$ at the fixed state, and let $L$ be their common limiting value. For any $a\notin G$ choose $g\in G$. Their limiting gap is positive. Eventually $Q_t(g)>Q_t(a)$ at every later time. Thus $a$ is never selected again, and the preceding argument gives $\pi_t(a)\to0$. Finiteness gives $\pi_t(G^c)\to0$, including the case of an empty complement. Now

$$
|V_t(s)-L|
\le \lVert Q_t-Q_\infty\rVert_\infty
+\pi_t(G^c)\bigl(L-\min_a Q_\infty(s,a)\bigr).
$$

Both terms vanish. At every state $V_\infty(s)=\max_a Q_\infty(s,a)$. This is the Bellman optimality equation. Its operator contracts distances in the maximum norm by at most $\gamma$, so its only fixed point is $V^\star$. The action-value equation gives $Q_\infty=Q^\star$. In finite dimensions the componentwise limits give the asserted norm limits.

## A policy that keeps changing

Here is a separate illustration. Take one state, two identical actions and reward zero. Let the initial difference of logits be $a>0$, write $\sigma(a)=1/(1+e^{-a})$ and set the constant weight to $a/\sigma(a)$. Always select the less probable action. This is a valid greedy choice. At either difference $a$ or $-a$, the update adds $a$ to the smaller logit and subtracts $a$ from the larger one. The difference switches sign at every step. The probabilities never converge, while both action values are always zero.

The [Lean certificate](lean/Solution.lean) covers the convergence theorem. The example is a direct calculation. The update in equation (11), stochastic critic error and a convergence rate from initialization are outside the theorem.
