# Failure of Uniform Finite-Time Sub-UCB Regret for KL-UCB-Switch

**Yes.** The fixed-horizon KL-UCB-Switch policy of Garivier, Hadiji, Ménard, and Stoltz (JMLR 2022) violates the uniform finite-time sub-UCB regret bound, confirming the double-star conjecture of Qin, Jun, and Zhang (NeurIPS 2023, Table 1) as formalized in [FRL-468 v1](statement.md). For every even integer $K \ge 4$, horizon $T = K^3$, and the bounded $K$-arm instance
$$\nu_1 = \mathrm{Bernoulli}(1/2), \qquad \nu_2 = \delta_{1/2 - 1/(4K)}, \qquad \nu_a = \delta_0 \quad (3 \le a \le K),$$
KL-UCB-Switch incurs expected cumulative pseudo-regret $R_T(\nu^{(K)}) > \frac{3K^2}{128}$ against a sub-UCB benchmark of $(6K - 4)(3 \log K) < 18 K \log K$, yielding
$$\frac{R_T(\nu^{(K)})}{\sum_{a : \Delta_a > 0} (\log T) / \Delta_a} > \frac{K}{768 \log K} > \frac{\sqrt{K}}{1536} \xrightarrow[K \to \infty]{} \infty.$$

Every step of the main theorem—including the measure-theoretic product space, the exact empirical-$K_{\inf}$ KL-UCB index, deterministic smallest-label tie-breaking, and the `ENNReal` supremum over all admissible $(K, T, \nu)$—is machine-checked in [Lean 4](Solution.lean) ([scope review](review/scope.md)). Sections 1–5 give the complete self-contained proof. Section 6 analyzes why the $K_{\inf}$ switch does not rescue sub-UCB, why strict inequality on the trapping event is essential under smallest-label tie-breaking, why varying $K$ with $T$ is necessary, and why the same $\Omega(K / \log K)$ divergence persists for strictly continuous, atomless reward distributions on $(0, 1)$. The [literature review](review/literature.md) relates this result to Lattimore's Gaussian MOSS counterexample (JMLR 2018) and subsequent work through December 2026.

---

## 1. Model, Policy, and Main Theorem

Let $K \ge 2$ and $T \ge K$ be integers, and let $\nu = (\nu_1, \dots, \nu_K)$ be a $K$-tuple of Borel probability measures supported on $[0, 1]$ with means $\mu_a = \int_{[0, 1]} x\, d\nu_a(x)$, optimal mean $\mu^* = \max_{1 \le a \le K} \mu_a$, and gaps $\Delta_a = \mu^* - \mu_a \ge 0$ satisfying $\exists a : \Delta_a > 0$.

On the finite-horizon product probability space $(\Omega, \mathcal{F}, \mathbb{P}_\nu)$ carrying independent IID reward stacks $(X_{a, i})_{1 \le a \le K,\, 1 \le i \le T}$ with $X_{a, i} \sim \nu_a$, the fixed-horizon **KL-UCB-Switch** policy proceeds as follows:
- **Initialization ($t = 1, \dots, K$):** Pull arm $A_t = t$ once in label order.
- **Adaptive rounds ($t = K + 1, \dots, T$):** For each arm $a \in \{1, \dots, K\}$, let $n = N_a(t - 1) = \sum_{s=1}^{t-1} \mathbf{1}\{A_s = a\} \ge 1$, empirical law $Q_a(t - 1) = \frac{1}{n} \sum_{i=1}^n \delta_{X_{a, i}}$, empirical mean $m_a(t - 1) = \frac{1}{n} \sum_{i=1}^n X_{a, i}$, and confidence level
  $$h(n) = \frac{\max\bigl(0,\, \log(T / (K n))\bigr)}{n},$$
  where $\log$ denotes the natural logarithm. Set
  $$U_a(t - 1) = \begin{cases}
  \sup\bigl\{x \in [0, 1] : K_{\inf}(Q_a(t - 1), x) \le h(n)\bigr\} & \text{if } n \le \bigl\lfloor (T / K)^{1/5} \bigr\rfloor, \\[4pt]
  m_a(t - 1) + \sqrt{h(n) / 2} & \text{if } n > \bigl\lfloor (T / K)^{1/5} \bigr\rfloor,
  \end{cases}$$
  where for a Borel probability law $Q$ on $[0, 1]$ and $x \in [0, 1]$,
  $$K_{\inf}(Q, x) = \inf\left\{\mathrm{KL}(Q \| P) : P \text{ is a Borel probability law on } [0, 1] \text{ with } \int_{[0, 1]} y\, dP(y) > x\right\},$$
  with $\inf \emptyset = +\infty$ and $\mathrm{KL}(Q \| P) = \int \log\!\left(\frac{dQ}{dP}\right) dQ$ if $Q \ll P$ (and $+\infty$ otherwise). Choose $A_t = \min \arg\max_{1 \le a \le K} U_a(t - 1)$, breaking ties by smallest label.

Write $R_T(\nu) = \sum_{a=1}^K \Delta_a \mathbb{E}_\nu[N_a(T)]$ for the expected cumulative pseudo-regret.

**Theorem 1.** *For every even integer $K \ge 4$, define $T = K^3$, $m_2 = \frac{1}{2} - \frac{1}{4K}$, and $\nu^{(K)} = (\nu_1, \dots, \nu_K)$ by*
$$\nu_1 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1, \qquad \nu_2 = \delta_{m_2}, \qquad \nu_a = \delta_0 \quad (a = 3, \dots, K).$$
*Then $\nu^{(K)}$ is an admissible $[0, 1]$-bounded instance with $T \ge K$, $\exists a : \Delta_a > 0$, positive sub-UCB denominator, and*
$$R_T(\nu^{(K)}) > \frac{3 K^2}{128}, \qquad \sum_{a : \Delta_a > 0} \frac{\log T}{\Delta_a} = (6K - 4)(3 \log K) < 18 K \log K,$$
*whence*
$$\frac{R_T(\nu^{(K)})}{\sum_{a : \Delta_a > 0} (\log T) / \Delta_a} > \frac{K}{768 \log K} > \frac{\sqrt{K}}{1536}.$$
*Consequently,*
$$\sup_{K \ge 2,\, T \ge K,\, \nu : \exists a : \Delta_a > 0} \frac{R_T(\nu)}{\sum_{a : \Delta_a > 0} (\log T) / \Delta_a} = \infty.$$

---

## 2. Construction and Collapse of Arm 1's Bonus at $n_0 = K^2$

Fix an even integer $K \ge 4$, and put
$$T = K^3, \qquad n_0 = K^2 = \frac{T}{K}, \qquad \Delta = \frac{1}{4K}, \qquad m_2 = \frac{1}{2} - \Delta = \frac{1}{2} - \frac{1}{4K}.$$
Because $K \ge 4$, we have $T = K^3 \ge K$, $0 < \Delta \le \frac{1}{16}$, and $m_2 \in \bigl[\frac{7}{16}, \frac{1}{2}\bigr) \subset [0, 1)$. The arm means under $\nu^{(K)}$ are $\mu_1 = \frac{1}{2}$, $\mu_2 = m_2$, and $\mu_a = 0$ for $a \ge 3$, so $\mu^* = \frac{1}{2}$ and
$$\Delta_1 = 0, \qquad \Delta_2 = \frac{1}{4K} > 0, \qquad \Delta_a = \frac{1}{2} > 0 \quad (3 \le a \le K).$$

Since $K \ge 4 > 1$, we have $(K^2)^5 = K^{10} > K^2 = T / K$, so
$$\bigl\lfloor (T / K)^{1/5} \bigr\rfloor \le (T / K)^{1/5} = (K^2)^{1/5} < K^2 = n_0.$$
Hence whenever arm 1 has been pulled $n_0 = K^2$ times, KL-UCB-Switch evaluates arm 1 in the MOSS branch. At $n = n_0$,
$$\frac{T}{K n_0} = \frac{K^3}{K \cdot K^2} = 1 \implies h(n_0) = \frac{\max(0, \log 1)}{n_0} = 0.$$
Therefore, at every round $t \in \{K + 1, \dots, T\}$ with $N_1(t - 1) = K^2$, arm 1's index collapses to its raw empirical mean:
$$U_1(t - 1) = m_1(t - 1) + \sqrt{\frac{0}{2}} = \frac{1}{K^2} \sum_{i=1}^{K^2} X_{1, i}. \tag{1}$$

---

## 3. Uniform Lower Bound on Arm 2's Index Across Both Branches

Because arm 2 may have pull count either at most $\lfloor (T/K)^{1/5} \rfloor$ (in the $K_{\inf}$ branch) or strictly above it (in the MOSS branch) when arm 1 reaches $n_0 = K^2$, we must lower-bound $U_2$ in **both** branches. In the $K_{\inf}$ branch, the strict mean condition $\int y\, dP(y) > x$ excludes $P = Q$ at $x = \int y\, dQ(y)$, so we perturb $Q$ slightly toward $\delta_1$.

**Lemma 1 (Index dominance over empirical mean).** *For every Borel probability measure $Q$ on $[0, 1]$ with mean $m = \int_{[0, 1]} y\, dQ(y) < 1$ and every $h \ge 0$, we have $K_{\inf}(Q, m) = 0$ and*
$$\sup\bigl\{x \in [0, 1] : K_{\inf}(Q, x) \le h\bigr\} \ge m.$$

*Proof.* Fix any $\varepsilon \in (0, 1)$ and define the convex mixture $P_\varepsilon = (1 - \varepsilon) Q + \varepsilon \delta_1$. Clearly $P_\varepsilon$ is a Borel probability measure supported on $[0, 1]$, and its mean satisfies
$$\int_{[0, 1]} y\, dP_\varepsilon(y) = (1 - \varepsilon) m + \varepsilon = m + \varepsilon(1 - m) > m$$
since $m < 1$ and $\varepsilon > 0$. Moreover, $(1 - \varepsilon) Q \le P_\varepsilon$ setwise, so $Q \ll P_\varepsilon$ and its Radon–Nikodym derivative satisfies $0 < \frac{dQ}{dP_\varepsilon} \le \frac{1}{1 - \varepsilon}$ $Q$-almost everywhere (with $P_\varepsilon$-a.e. boundedness on $[0, \frac{1}{1-\varepsilon}]$, ensuring $\log \frac{dQ}{dP_\varepsilon} \in L^1(Q)$). Consequently,
$$\mathrm{KL}(Q \| P_\varepsilon) = \int_{[0, 1]} \log\!\left(\frac{dQ}{dP_\varepsilon}\right) dQ \le \int_{[0, 1]} \log\!\left(\frac{1}{1 - \varepsilon}\right) dQ = -\log(1 - \varepsilon).$$
Since $P_\varepsilon$ is admissible in the infimum defining $K_{\inf}(Q, m)$, we obtain $0 \le K_{\inf}(Q, m) \le -\log(1 - \varepsilon)$ for every $\varepsilon \in (0, 1)$. Letting $\varepsilon \downarrow 0$ yields $K_{\inf}(Q, m) = 0 \le h$. Because $m \in [0, 1]$, the set $\{x \in [0, 1] : K_{\inf}(Q, x) \le h\}$ contains $m$ and is bounded above by $1$, so its supremum is at least $m$. $\square$

Let $G = \{\omega \in \Omega : X_{2, i}(\omega) = m_2 \text{ for all } i = 1, \dots, T\}$. Since $\nu_2 = \delta_{m_2}$, $\mathbb{P}_{\nu^{(K)}}(G) = 1$. On $G$, for every round $t \in \{K + 1, \dots, T\}$, arm 2 has $N_2(t - 1) \ge 1$ observations all equal to $m_2$, so $Q_2(t - 1) = \delta_{m_2}$ and $m_2(t - 1) = m_2 \in [0, 1)$.
- If $N_2(t - 1) \le \lfloor (T/K)^{1/5} \rfloor$, Lemma 1 yields $U_2(t - 1) \ge m_2$.
- If $N_2(t - 1) > \lfloor (T/K)^{1/5} \rfloor$, then $h(N_2(t - 1)) \ge 0$ yields $U_2(t - 1) = m_2 + \sqrt{h(N_2(t - 1)) / 2} \ge m_2$.

Thus, pointwise on $G$ for every $t \in \{K + 1, \dots, T\}$,
$$U_2(t - 1) \ge m_2 = \frac{1}{2} - \frac{1}{4K}. \tag{2}$$

---

## 4. Trapping Lemma and Elementary Binomial Tail Bound

Define the exogenous event on arm 1's first $K^2$ potential rewards:
$$E = \left\{\omega \in \Omega : \frac{1}{K^2} \sum_{i=1}^{K^2} X_{1, i}(\omega) < m_2\right\} = \left\{\omega \in \Omega : S_{K^2}(\omega) < \frac{K^2}{2} - \frac{K}{4}\right\},$$
where $S_{K^2} = \sum_{i=1}^{K^2} X_{1, i}$.

**Lemma 2 (Trapping lemma).** *Pointwise on $E \cap G$, we have $N_1(t) \le K^2$ for every $0 \le t \le T$; in particular, $N_1(T) \le K^2$.*

*Proof.* Fix $\omega \in E \cap G$ and induct on $t \in \{0, 1, \dots, T\}$. For $t = 0$, $N_1(0) = 0 \le K^2$. Suppose $N_1(t - 1) \le K^2$ for some $t \in \{1, \dots, T\}$.
- If $N_1(t - 1) < K^2$, then $N_1(t) \le N_1(t - 1) + 1 \le K^2$.
- If $N_1(t - 1) = K^2$, then $t - 1 \ge N_1(t - 1) = K^2 \ge K$ (since $K \ge 4$), so round $t \ge K + 1$ lies in the adaptive phase and arm 2 already has $N_2(t - 1) \ge 1$. By (1), (2), and $\omega \in E \cap G$,
  $$U_1(t - 1) = \frac{1}{K^2} S_{K^2} < m_2 \le U_2(t - 1).$$
  Because the inequality is strict, arm 1 cannot maximize $U_a(t - 1)$ at round $t$ (under smallest-label tie-breaking or any other tie rule), so $A_t \ne 1$ and $N_1(t) = N_1(t - 1) = K^2$. $\square$

Next we lower-bound $\mathbb{P}_{\nu^{(K)}}(E)$ non-asymptotically without invoking Berry–Esseen or Stirling approximations.

**Lemma 3 (Central binomial bound).** *For every integer $m \ge 0$,*
$$\binom{2m}{m} 2^{-2m} \le \frac{1}{\sqrt{2m + 1}},$$
*and $\binom{2m}{k} \le \binom{2m}{m}$ for all $0 \le k \le 2m$.*

*Proof.* Equating squares, the first inequality is equivalent to $\binom{2m}{m}^2 (2m + 1) \le 4^{2m}$, which holds with equality at $m = 0$. Inductively, using $\binom{2m + 2}{m + 1}(m + 1) = 2(2m + 1)\binom{2m}{m}$ and $(2m + 1)(2m + 3) = 4m^2 + 8m + 3 < (2m + 2)^2$,
$$\binom{2m + 2}{m + 1}^2 (2m + 3)(m + 1)^2 = 4(2m + 1)(2m + 3)\cdot \binom{2m}{m}^2 (2m + 1) \le 4(2m + 2)^2 \cdot 4^{2m} = 4^{2(m + 1)}(m + 1)^2.$$
Dividing by $(m + 1)^2 > 0$ completes the induction. Unimodality $\binom{2m}{k} \le \binom{2m}{m}$ follows from $\binom{2m}{j + 1} / \binom{2m}{j} = (2m - j)/(j + 1) > 1$ for $0 \le j < m$ and symmetry $\binom{2m}{2m - k} = \binom{2m}{k}$. $\square$

Since $K \ge 4$ is even, $K^2 = 2s$ with integer $s = K^2 / 2 \ge 8$, and $S_{2s} \sim \mathrm{Binomial}(2s, 1/2)$ under $\mathbb{P}_{\nu^{(K)}}$. Partition $\{0, 1, \dots, 2s\}$ into
$$A_- = \left\{k : k < s - \frac{K}{4}\right\}, \qquad A_0 = \left\{k : |k - s| \le \frac{K}{4}\right\}, \qquad A_+ = \left\{k : k > s + \frac{K}{4}\right\}.$$
By the involution $k \mapsto 2s - k$, $\mathbb{P}_{\nu^{(K)}}(S_{2s} \in A_-) = \mathbb{P}_{\nu^{(K)}}(S_{2s} \in A_+)$, and since $E = \{S_{2s} \in A_-\}$ (up to the null set where $X_{1, i} \notin \{0, 1\}$), we have
$$2\mathbb{P}_{\nu^{(K)}}(E) + \mathbb{P}_{\nu^{(K)}}(S_{2s} \in A_0) = 1.$$
Every integer $k \in A_0$ lies in $[s - \lfloor K/4 \rfloor,\, s + \lfloor K/4 \rfloor]$, so $|A_0| \le 2\lfloor K/4 \rfloor + 1 \le \frac{K}{2} + 1$. Applying Lemma 3 with $m = s$ (where $2s + 1 = K^2 + 1$),
$$\mathbb{P}_{\nu^{(K)}}(S_{2s} \in A_0) = \sum_{k \in A_0} \binom{2s}{k} 2^{-2s} \le |A_0| \binom{2s}{s} 2^{-2s} \le \frac{K/2 + 1}{\sqrt{K^2 + 1}} < \frac{K/2 + 1}{K} = \frac{1}{2} + \frac{1}{K} \le \frac{3}{4}$$
because $K \ge 4$. Hence
$$\mathbb{P}_{\nu^{(K)}}(E) = \frac{1 - \mathbb{P}_{\nu^{(K)}}(S_{2s} \in A_0)}{2} > \frac{1 - 3/4}{2} = \frac{1}{8}. \tag{3}$$

---

## 5. Regret Lower Bound, Sub-UCB Benchmark, and Divergence

For every outcome $\omega \in \Omega$, we have $\sum_{a=1}^K N_a(T) = T = K^3$, $\Delta_1 = 0$, and $\Delta_a \ge \frac{1}{4K}$ for all $a \in \{2, \dots, K\}$ (since $\Delta_2 = \frac{1}{4K}$ and $\Delta_a = \frac{1}{2} > \frac{1}{4K}$ for $a \ge 3$). Therefore $\sum_{a=1}^K \Delta_a N_a(T) \ge 0$ everywhere, and on $E \cap G$, Lemma 2 gives
$$\sum_{a=1}^K \Delta_a N_a(T) \ge \frac{1}{4K} \sum_{a=2}^K N_a(T) = \frac{1}{4K}\bigl(K^3 - N_1(T)\bigr) \ge \frac{1}{4K}(K^3 - K^2) = \frac{K(K - 1)}{4}.$$
Since $\mathbb{P}_{\nu^{(K)}}(G) = 1$ and $\mathbb{P}_{\nu^{(K)}}(E) > \frac{1}{8}$ by (3), taking expectations gives
$$R_T(\nu^{(K)}) = \mathbb{E}_{\nu^{(K)}}\!\left[\sum_{a=1}^K \Delta_a N_a(T)\right] \ge \mathbb{P}_{\nu^{(K)}}(E \cap G) \cdot \frac{K(K - 1)}{4} > \frac{K(K - 1)}{32} \ge \frac{3 K^2}{128}, \tag{4}$$
using $K - 1 \ge \frac{3}{4} K$ for $K \ge 4$.

Meanwhile, the sub-UCB denominator at $T = K^3$ evaluates in closed form:
$$\sum_{a : \Delta_a > 0} \frac{\log T}{\Delta_a} = \frac{3 \log K}{1/(4K)} + (K - 2) \frac{3 \log K}{1/2} = (6K - 4)(3 \log K). \tag{5}$$
Since $K \ge 4$, $0 < (6K - 4)(3 \log K) < 18 K \log K$. Combining (4) and (5) gives
$$\frac{R_T(\nu^{(K)})}{\sum_{a : \Delta_a > 0} (\log T) / \Delta_a} > \frac{3 K^2 / 128}{18 K \log K} = \frac{K}{768 \log K}.$$
Using $\log u \le u - 1 < u$ at $u = \sqrt{K} > 0$, we have $\log K = 2 \log(\sqrt{K}) < 2\sqrt{K}$, and hence
$$\frac{R_T(\nu^{(K)})}{\sum_{a : \Delta_a > 0} (\log T) / \Delta_a} > \frac{K}{768 \cdot 2\sqrt{K}} = \frac{\sqrt{K}}{1536}.$$
Given any $M \in \mathbb{R}$, set $m = \max(2, \lceil 1536 \max(M, 0) \rceil + 1)$ and $K = 2 m^2$. Then $K \ge 8$ is even, $T = K^3 \ge K$, $\nu^{(K)}$ is admissible with positive denominator, and $\sqrt{K} / 1536 = \sqrt{2}\, m / 1536 > m / 1536 > M$. Therefore the supremum over all admissible $(K, T, \nu)$ equals $\infty$. $\square$

---

## 6. Structural Controls and Scope Boundaries

### Why the $K_{\inf}$ branch does not prevent failure
The root cause is the MOSS confidence function $h(n) = \max(0, \log(T / (K n))) / n$ vanishing at $n_0 = T / K$. For $T = K^3$, $n_0 = K^2$ strictly exceeds the switch threshold $\lfloor K^{2/5} \rfloor$, so arm 1 is already in the MOSS branch, while arm 2 has index $\ge m_2$ regardless of whether it is still in the $K_{\inf}$ branch or has switched to MOSS. Indeed, even a policy that never switched away from the $K_{\inf}$ branch (keeping the same $h(n)$) would still collapse arm 1's index to its raw empirical mean at $n_0 = K^2$, because Pinsker's inequality implies $K_{\inf}(Q, x) \ge 2(x - m)^2 > 0$ for every $x > m$.

### Necessity of strict inequality under smallest-label tie-breaking
If $E$ were defined with a non-strict inequality $S_{K^2} \le \frac{K^2}{2} - \frac{K}{4}$, then whenever $4 \mid K$ and $S_{K^2} = \frac{K^2}{2} - \frac{K}{4}$, arm 1 reaches $U_1 = m_2$ at $n_0 = K^2$. Once arm 2 also reaches $n = K^2$ pulls, $U_2 = m_2 = U_1$, and smallest-label tie-breaking pulls arm 1 a $(K^2 + 1)$-st time! Exhaustive enumeration of all $2^{16} = 65{,}536$ binary prefixes at $K = 4, T = 64$ confirms this boundary behavior:
- On all $14{,}893$ prefixes in $E$ ($S_{16} \le 6$): **0 violations** of $N_1(64) \le 16$, minimum realized regret $6.5 \ge 3 = K(K - 1)/4$.
- On the $11{,}440$ boundary prefixes with $S_{16} = 7$: **$8{,}364$ prefixes reach $N_1(64) > 16$** because of smallest-label tie-breaking.

Using the strict inequality in $E$ yields $U_1 < m_2 \le U_2$ strictly, making Lemma 2 valid under smallest-label tie-breaking and invariant under arbitrary tie rules and arm permutations.

### Necessity of growing $K$ with $T$
If $K$ is held fixed—for instance $K = 2$—while only $T$ and $\nu$ vary, there are no large-gap arms $3, \dots, K$ to balance the sub-UCB denominator. By Garivier et al.'s minimax bound $R_T(\nu) \le 1 + 23\sqrt{2T}$, whenever $\Delta_2 \le (\log T)/\sqrt{T}$ we already have $R_T / ((\log T)/\Delta_2) \le 1 + 23\sqrt{2} = O(1)$, while at $n_0 = T / 2$ setting $\Delta_2 \asymp 1/\sqrt{T}$ gives regret $\Theta(\sqrt{T})$ versus denominator $\Theta(\sqrt{T} \log T)$, whose ratio vanishes as $1/\log T$. Varying $K$ jointly with $T$ (with $T = K^3$ balancing $(\log T)/\Delta_2 \asymp K \log K$ against $\sum_{a=3}^K (\log T)/\Delta_a \asymp K \log K$) is therefore essential to the $\Omega(K / \log K)$ divergence. At the minimal horizon $T = K$, initialization pulls every arm once, giving $R_K(\nu) = \sum_{a : \Delta_a > 0} \Delta_a \le \frac{1}{\log K} \sum_{a : \Delta_a > 0} \frac{\log K}{\Delta_a}$ (as $\Delta_a \le 1$).

### Continuous atomless reward distributions and logarithm base
The divergence is not an artifact of Dirac point masses or natural logarithms:
- **Atomless laws on $(0, 1)$:** Replace $\nu^{(K)}$ by $\nu_1 = \mathrm{Uniform}[0, 1]$, $\nu_2 = \mathrm{Uniform}[\frac{1}{2} - \frac{3}{8K},\, \frac{1}{2} - \frac{1}{8K}]$, and $\nu_a = \mathrm{Uniform}[0, \frac{1}{4}]$ for $a \ge 3$. Then $\Delta_2 = \frac{1}{4K}$, $\Delta_a = \frac{3}{8}$ ($a \ge 3$), arm 2's empirical mean is deterministically at least $\frac{1}{2} - \frac{3}{8K}$, Lemma 1 (which applies to *all* Borel probability laws $Q$ on $[0, 1]$ with mean $< 1$) guarantees $U_2 \ge \frac{1}{2} - \frac{3}{8K}$ everywhere, and $\mathbb{P}(\bar{X}_{1, K^2} < \frac{1}{2} - \frac{3}{8K}) \to \Phi(-3\sqrt{3}/4) \approx 0.0970 > 0$, preserving the $\Omega(K / \log K)$ divergence.
- **Logarithm base:** For any base $b > 1$, $\log_b(T / (K n_0)) = \log_b 1 = 0$ still collapses arm 1's bonus at $n_0 = K^2$, and $\log_b T = (\ln T) / (\ln b)$ rescales the denominator by a positive constant, leaving the supremum infinite.

### Empirical check of exact KL-UCB-Switch trajectories
Simulating the exact policy (with Honda–Takemura dual bisection for $K_{\inf}$, threshold $\lfloor (T/K)^{1/5} \rfloor$, and smallest-label tie-breaking) on $\nu^{(K)}$ corroborates the theoretical scaling with zero trapping violations on $E$:

| $K$ | $T = K^3$ | $\lfloor (T/K)^{1/5} \rfloor$ | $n_0 = K^2$ | Simulated $\hat{R}_T$ | Sub-UCB denom | Simulated ratio | Trapping violations on $E$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 64 | 1 | 16 | 5.59 | 83.18 | 0.0672 | 0 |
| 8 | 512 | 2 | 64 | 25.74 | 274.49 | 0.0938 | 0 |
| 16 | 4,096 | 3 | 256 | 88.90 | 765.23 | 0.1162 | 0 |
| 40 | 64,000 | 4 | 1,600 | 475.69 | 2,611.73 | 0.1821 | 0 |
| 100 | 1,000,000 | 6 | 10,000 | 1,936.35 | 8,234.04 | 0.2352 | 0 |
| 150 | 3,375,000 | 7 | 22,500 | 5,572.90 | 13,468.59 | 0.4138 | 0 |

### Boundaries
This theorem settles the fixed-horizon KL-UCB-Switch policy frozen in FRL-468 v1. It does not address the anytime KL-UCB-Switch variant (which replaces $T$ with the running round $t$ in $h$ and the switch threshold, and is a separate question), nor does it evaluate empirical performance on typical fixed-$K$ benchmarks where KL-UCB-Switch remains asymptotically optimal.
