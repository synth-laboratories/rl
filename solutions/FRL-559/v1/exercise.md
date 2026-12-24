# Worked Example: One Slot Across Two Time Scales

Take $K = 2$ arms and tracking capacity $C = 1$ slot. Consider $M = 2$ geometric horizons with ratio $r = 10$, giving $T_0 = 0$, $T_1 = 10$, and $T_2 = 100$, and partition $\{1, \dots, 100\}$ into the two disjoint blocks
$$B_1 = \{1, \dots, 10\}, \qquad B_2 = \{11, \dots, 100\}.$$
For each scale $k \in \{1, 2\}$ and hidden good arm $j \in \{1, 2\}$, define losses $\ell_t^{(j)}(a) = \mathbf{1}[a \ne j]$ and delays
$$d_t^{(1)} = 0 \;\; (1 \le t \le 10), \qquad d_t^{(2)} = \begin{cases} 100 & \text{if } 1 \le t \le 10, \\ 0 & \text{if } 11 \le t \le 100. \end{cases}$$

## Common Mistake

A natural intuition from standard bandits is to use a **doubling trick** or **harmonic admission** ($A_t = 1$ with probability $1/t$ whenever the slot is free), expecting that the learner will probe roughly $\log T$ times across scales. Why does this fail here? Once the learner admits **any** round $u \in B_1$ on instance $k = 2$, that single round has delay $d_u^{(2)} = 100$ and occupies the sole slot until the end of round $u + 100 > 100$. Because admitted rounds cannot be evicted and untracked rounds emit no completion notices, the learner cannot restart, clear its slot, or even detect that $d_t^{(2)}$ dropped to $0$ at round $11$. Under harmonic probing $p_t = 1/t$, the learner already admits round $1$ with probability $1$, clogging its slot permanently on instance $k = 2$ and receiving **zero** feedback for all $100$ rounds—forcing expected regret $50$ (normalized regret $1/2$).

## Questions

1. Verify all validity conditions ($T_k \ge 3$, $0 \le d_t^{(k)} \le T_k$, and $C \le (D_k + T_k)/\sqrt{T_k K}$) for both $k = 1$ and $k = 2$.
2. Suppose a deterministic learner $\mathcal{A}$ always admits round $5$ if it has received no feedback by round $5$, and otherwise never admits any round during silence. Trace its execution on all four instances $(\ell^{(j)}, d^{(k)})$ for $k, j \in \{1, 2\}$, and compute its average normalized regret $\frac{1}{4}\sum_{k,j} R_{T_k}/T_k$.
3. Can a **randomized** learner reduce its worst-case normalized regret $\max_{k,j} R_{T_k}/T_k$ below $1/4$ on these four instances? Construct a randomized learner tailored to $(T_1, T_2) = (10, 100)$ that achieves worst-case normalized regret close to $1/4$.
4. What changes if $r$ is increased from $10$ to $10^3$ (so $T_1 = 10^3$, $T_2 = 10^6$)? Compare the guaranteed minimax regret $R_T \ge T/4$ against the target expression $B(T, D, 2, 1) = (2T(D+T))^{1/3} + \sqrt{(D+T)\ln 2}$.
5. Suppose we change the protocol in one of two ways: (a) allow the learner to **evict** an admitted round when it has waited too long, or (b) reveal a **completion notice** (without the loss value) when an untracked round's delay expires. For each change, exhibit a simple rule that gets $o(T)$ regret on all four instances as $r \to \infty$.

## Worked answers
**1.** Both $T_1 = 10 \ge 3$ and $T_2 = 100 \ge 3$, and $d_t^{(k)} \in \{0, T_k\} \subseteq [0, T_k]$.
- For $k = 1$: $D_1 = 0$, so $(D_1 + T_1)/\sqrt{T_1 K} = 10 / \sqrt{20} = \sqrt{5} \approx 2.236 \ge 1 = C$.
- For $k = 2$: $D_2 = 10 \cdot 100 = 1000$, so $(D_2 + T_2)/\sqrt{T_2 K} = 1100 / \sqrt{200} = 55\sqrt{2} \approx 77.78 \ge 1 = C$.

(Even under the strict no-post-horizon variant $\tilde d_t^{(2)} = 100 - t$ on $B_1$, $\tilde D_2 = \sum_{t=1}^{10}(100-t) = 945$ and $(\tilde D_2 + T_2)/\sqrt{200} \approx 73.89 \ge 1$.)

**2.** In silent execution, $\mathcal{A}$ admits only $u = 5 \in B_1$, so $B_2$ is quiet.
- On $k = 1$ ($d_t^{(1)} = 0$): round $5$ is admitted and released at the end of round $5$, revealing $\ell_5^{(j)}(I_5)$. From round $6$ onward $\mathcal{A}$ knows $j$ and can play arm $j$ with $0$ loss, so $R_{10}(\mathcal{A}; \ell^{(j)}, d^{(1)}) \le 5$ (and can be $2.5$ on average over $j$).
- On $k = 2$ ($d_5^{(2)} = 100$): round $5$ is admitted and stays locked in the sole slot until the end of round $105 > 100$. Because the slot is full from round $6$ through $100$, $\mathcal{A}$ cannot admit any round in $B_2$ and observes $F_t = \emptyset$ for every $t \in \{1, \dots, 100\}$. Hence $I_t$ is identical for $j = 1$ and $j = 2$, so
  $$\frac{1}{2}\big(R_{100}(\mathcal{A}; \ell^{(1)}, d^{(2)}) + R_{100}(\mathcal{A}; \ell^{(2)}, d^{(2)})\big) = \frac{1}{2} \sum_{t=1}^{100} \big(\mathbf{1}[I_t \ne 1] + \mathbf{1}[I_t \ne 2]\big) = 50.$$
Thus $\frac{1}{4}\sum_{k,j} R_{T_k}/T_k \ge \frac{1}{2}(0 + 1/2) = 1/4$.

**3.** No. By Theorem 1(3), every randomized learner respecting $C = 1$ satisfies $\max_{k,j} R_{T_k}/T_k \ge (1 - 1/2)(1 - 1/2) = 1/4$. Conversely, the randomized policy that flips a fair coin to choose $S \in \{1, 2\}$, admits only round $1$ if $S = 1$ or round $11$ if $S = 2$, plays a uniformly random arm while silent, and switches permanently to the optimal arm upon receiving a single loss (which identifies $j$ immediately for $K = 2$ since losses are $\{0, 1\}$):
- On $k = 1$: with probability $1/2$ ($S = 1$), it identifies $j$ at the end of round $1$, paying expected regret $1/2$ on round $1$ and $0$ afterward; with probability $1/2$ ($S = 2$), it gets no feedback by round $10$ and pays expected regret $5$. Total normalized regret: $\frac{1}{2}(0.05) + \frac{1}{2}(0.5) = 0.275$.
- On $k = 2$: with probability $1/2$ ($S = 1$), round $1$ clogs the slot until round $101$, paying expected regret $50$; with probability $1/2$ ($S = 2$), round $11$ is free and has delay $0$, identifying $j$ at the end of round $11$ for expected regret $11/2 = 5.5$. Total normalized regret: $\frac{1}{2}(0.5) + \frac{1}{2}(0.055) = 0.2775$.

As $r \to \infty$, this approaches $1/4 + O(1/r)$, showing the lower bound is asymptotically tight.

**4.** At $r = 10^3$, $T_1 = 10^3$ ($D_1 = 0$) and $T_2 = 10^6$ ($D_2 = 10^9$):
- $B(T_1, D_1, 2, 1) = (2 \cdot 10^6)^{1/3} + \sqrt{10^3 \ln 2} \approx 125.99 + 26.33 = 152.32$, whereas $T_1 / 4 = 250$ (ratio $1.64\times$).
- $B(T_2, D_2, 2, 1) = (2 \cdot 10^6 (10^9 + 10^6))^{1/3} + \sqrt{(10^9 + 10^6)\ln 2} \approx 126{,}034 + 26{,}341 = 152{,}375$, whereas $T_2 / 4 = 250{,}000$ (ratio $1.64\times$).

Already at $r = 10^3$, every unknown-$(T, D)$ learner exceeds the unscaled target bound $B$ by more than $64\%$; at $r = 10^6$ the ratio exceeds $18.6\times$, growing as $\Omega(r^{1/3})$.

**5.** Both relaxations break the zero-feedback coupling:
- *(a) With preemption:* Admit round $1$, wait $1$ round; if it has not finished, evict it and probe again at powers of $2$ (waiting $1$ round per probe). On $k = 1$ round $1$ finishes immediately ($R_{10} \le 1$). On $k = 2$, probes in $\{1, \dots, 10\}$ are evicted after $1$ round, so the first probe at $2^m > 10$ (at $t = 16$, or in general at most $2 T_1 = 2 T_2 / r$) lands in $B_2$ with delay $0$, identifying $j$ immediately for $O(T_k / r) = o(T_k)$ regret.
- *(b) With completion notices for untracked rounds (semi-clairvoyance):* Wait without admitting until the first round $t$ whose own untracked completion notice arrives at the end of round $t$ (signaling $d_t = 0$), and admit round $t + 1$ (or admit on a round following a $0$-delay notice). On $k = 1$ this admits round $2$ ($R_{10} \le 2$); on $k = 2$ no zero-delay notice arrives during $B_1$, round $11$ emits a $0$-delay notice, and admitting round $12$ reveals $j$ immediately for $O(T_k / r) = o(T_k)$ regret.
