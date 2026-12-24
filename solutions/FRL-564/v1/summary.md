# What is the sharp cost ratio for finding one verified answer?

**$C^\star = 2$.** Without knowing the score distribution $D$ or the monotone pass-probability curve $h(r) = \Pr(V = 1 \mid R = r)$, a simple memoryless search rule spends at most twice the cost of an oracle that knows both $D$ and $h$ in advance—and no randomized, adaptive, pool-storing policy can beat $2$ uniformly across price pairs $(g, v)$.

More sharply, for **every** fixed generation-and-scoring price $g > 0$ and verification price $v > 0$, the exact minimax competitive ratio is
$$C^\star(g, v) := \inf_{\pi} \sup_{D, h} \frac{\mathbb{E}_{D, h, \pi}[J(\pi)]}{J^\star(D, h; g, v)} = 1 + \frac{v}{g + v} = \frac{g + 2v}{g + v}.$$
As verification becomes expensive relative to generation ($v / g \to \infty$), $C^\star(g, v) \uparrow 2$, fixing the universal constant at $C^\star = 2$. This resolves the open question of Dughmi, Haghifam, and Kalayci (*Adaptive Generate-Rank-Verify*, NeurIPS 2026, arXiv:2605.17609v3, Section 7), tightening the previously known constant-factor upper bound of $154$ (for the shellwise adaptive policy `ADAP`) by a factor of $77$ to its exact sharp value.

## Why a memoryless Best-of-$M$ rule is already optimal

When $D$ and $h$ are known, the optimal policy is a memoryless threshold rule: generate candidates one by one and immediately verify any candidate whose pass probability exceeds the break-even threshold $\tau^\star \in (0, 1)$ solving $v\,\mathbb{E}[(h(R) - \tau^\star)_+] = g\tau^\star$, paying exactly $J^\star = v / \tau^\star$.

Without knowing $D$ or $h$, a policy cannot compute $\tau^\star$. Yet it does know the price ratio $v / g$. Define $\mu := 1 + v/g$, $k := \lfloor \mu \rfloor$, and $\theta := \mu - k \in [0, 1)$. Consider **Randomized Best-of-$M$** ($\mathcal{A}^\star(g, v)$): in independent rounds, draw a batch size $M \in \{k, k + 1\}$ with mean $\mathbb{E}[M] = 1 + v/g$, generate $M$ fresh candidates, verify only the highest-scoring candidate in the batch, and discard the rest if it fails.

- **Exact price optimality:** Because $h$ is nondecreasing, checking the top score in a batch of size $m$ achieves pass probability $p_m = \mathbb{E}[\max_{j \le m} h(R_j)]$. Splitting the layer-cake integral at $\tau^\star$ and applying an elementary three-factor exponential inequality $(1-r)^{k-1}(1-\theta r)(1 + (k-1+\theta)r) \le 1$ collapses the unknown score law completely, proving
  $$\mathbb{E}\big[J(\mathcal{A}^\star(g, v))\big] \le \left(1 + \frac{v}{g + v}\right) J^\star(D, h; g, v)$$
  for every $(D, h)$. Whenever $v/g$ is an integer, $\mathcal{A}^\star(g, v)$ is completely deterministic (fixed Best-of-$(1 + v/g)$). Even for non-integer $v/g$, the completely deterministic policy **Best-of-$\lceil v / g \rceil$** always pays strictly less than $2 J^\star$, attaining $C^\star = 2$ without randomization, pool memory, or online learning.

## Why no adaptive or pool-storing policy can do better

Can an algorithm beat $1 + \frac{v}{g + v}$ by keeping a growing pool of old candidates, adapting to observed scores, or randomizing its schedule? **No.** Any policy running in the "null environment" (all scores $0$, all verifier bits $0$) traces a sequence of pre-verification generation counts $N_1 \le N_2 \le \cdots$, with $s_k := \frac{g}{v}\mathbb{E}[N_k]$.

Coupling the policy to two adversarial monotone environments forces a rigid trade-off on the single sequence $(s_k)$:
1. **Constant pass probability $E_B(p)$** ($R \equiv 0$, $h \equiv p$): if the policy generates too many candidates before checking, it wastes generation cost, forcing the Abel-series bound $p^2 \sum_{k=1}^\infty (1-p)^{k-1} s_k \le C(1 + g/v) - 1 =: A$ for all $p \in (0, 1)$.
2. **Rare deterministic positives $E_C(q)$** ($R \in \{0, 1\}$ with $\Pr(R=1) = q$, $h(r) = \mathbf{1}_{r \ge 1}$): if the policy checks too aggressively before seeing a positive score, it wastes verification checks, forcing (via convexity of $x \mapsto (1-q)^x$) the Laplace-series bound $\lambda \sum_{k=1}^\infty e^{-\lambda s_k} \le (C - 1)\big(1 + (1 + g/v)\lambda\big)$ for all $\lambda > 0$, with $B := C - 1$.

A self-contained **Reciprocal Abel–Laplace Inequality** (proved via exact convolution against the probability kernel $W(z) = e^{2z - e^z}$ and a square partition in log coordinates) proves $A B \ge 1$ for every nondecreasing sequence $(s_k)$, forcing $(C(1 + g/v) - 1)(C - 1) \ge 1$ and hence $C \ge 1 + \frac{v}{g + v}$.

## Sharp ratios across price regimes

| Price ratio $v/g$ | Exact optimum $C^\star(g, v)$ | Optimal $\mathcal{A}^\star(g, v)$ batch $M$ | Deterministic $\mathrm{BoN}(\lceil v/g \rceil)$ worst ratio | Prior `ADAP` bound |
| --- | --- | --- | --- | --- |
| $0.25$ | $1.2000$ ($6/5$) | $1$ w.p. $3/4$, $2$ w.p. $1/4$ | $1.2500$ ($m = 1$) | $154$ |
| $0.50$ | $1.3333$ ($4/3$) | $1$ w.p. $1/2$, $2$ w.p. $1/2$ | $1.5000$ ($m = 1$) | $154$ |
| $1.00$ | $1.5000$ ($3/2$) | deterministic $M = 2$ | $2.0000$ ($m = 1$) | $154$ |
| $1.50$ | $1.6000$ ($8/5$) | $2$ w.p. $1/2$, $3$ w.p. $1/2$ | $1.7500$ ($m = 2$) | $154$ |
| $2.00$ | $1.6667$ ($5/3$) | deterministic $M = 3$ | $2.0000$ ($m = 2$) | $154$ |
| $10.0$ | $1.9091$ ($21/11$) | deterministic $M = 11$ | $2.0000$ ($m = 10$) | $154$ |
| $\to \infty$ | $\uparrow 2$ | $M \approx 1 + v/g$ | $< 2$ (sup $= 2$) | $154$ |

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
