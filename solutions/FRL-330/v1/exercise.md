# Worked Example: Quadratic Product Codes and Stopped-Prefix Reverse KL at $d = 50$, $p = 5$

Fix dimension $d = 50$, prime $p = 5$, block count $m = 2$, per-block subcode cardinality $K_0 = p^3 = 125$, total action-set size
$$K = K_0^m + d = 125^2 + 50 = 15{,}675 \qquad (\text{so } r_{\mathrm{pad}} = K - K_0^m - d = 0),$$
and time horizon $T = d^2 = 2{,}500$. Note that $m p^2 = 2 \cdot 25 = 50 = d$, so $\mathbb{R}^{50} = \mathbb{R}^{25} \times \mathbb{R}^{25}$ decomposes cleanly into two $25$-dimensional polynomial-code blocks with no unused coordinates.

In each block $\mathbb{R}^{25} \cong \mathbb{R}^{\mathbb{F}_5 \times \mathbb{F}_5}$, the quadratic polynomial code $V_5 = \{v_f : f \in \mathbb{F}_5[x]_{\le 2}\}$ consists of all $5^3 = 125$ unit vectors
$$(v_f)_{a, b} = \frac{1}{\sqrt{5}}\,\mathbf{1}[b = f(a)], \qquad a, b \in \mathbb{F}_5.$$
We build the fixed full-rank action set $X = X_{\mathrm{code}} \cup X_{\mathrm{span}} \subset \mathbb{R}^{50}$ where
$$X_{\mathrm{code}} := \bigl\{(v_f, v_g) : v_f, v_g \in V_5\bigr\}, \qquad X_{\mathrm{span}} := \left\{\frac{1}{10} e_k : k \in \{1, \dots, 50\}\right\}.$$
Following Theorem B, set the signal scale and stopping threshold
$$\Delta := \sqrt{\frac{3}{128} \cdot \frac{p^2 \log(K_0 / p^2)}{T}} = \sqrt{\frac{3}{128} \cdot \frac{25 \ln 5}{2{,}500}} = \sqrt{\frac{3 \ln 5}{12{,}800}} \approx 0.019422, \qquad B := \frac{8 T}{p^2} = \frac{8 \cdot 2{,}500}{25} = 800.$$
For each pair $(i_1, i_2) \in \{1, \dots, 125\}^2$, the stationary Rademacher environment $\mathcal{E}(\theta^{(i_1, i_2)})$ uses $\theta^{(i_1, i_2)} = -\Delta (v^{(i_1)}, v^{(i_2)})$, and for block $r = 1$ with fixed block-2 target $i_2$, the null-in-block-1 environment uses $\theta^{(0, i_2)} = -\Delta (0_{25}, v^{(i_2)})$.

## Common Mistake

Two tempting shortcuts derail attempts to prove the intermediate-cardinality lower bound $\Omega(\sqrt{d T \log(K/d)})$:

1. **Using the forward KL direction $\mathrm{KL}(\mathbb{P}_0 \,\|\, \mathbb{P}_i)$ instead of reverse KL $\mathrm{KL}(\mathbb{P}_i \,\|\, \mathbb{P}_0)$:** Under the null-in-block-1 environment $\mathbb{P}_0$, we have the counting bound $\bar{q} = \frac{1}{125}\sum_{i=1}^{125} \mathbb{P}_0(A_i) \le \frac{p^2}{4 K_0} = \frac{1}{20}$. If one compares $\mathbb{P}_0$ to $\mathbb{P}_i$ in the **forward** direction (as in standard Pinsker lower bounds for multi-armed bandits), binary data processing at $\bar{p} = 1/2$ gives only
   $$\mathrm{kl}\!\left(\frac{1}{20} \,\Big\|\, \frac{1}{2}\right) = \frac{1}{20}\ln\!\left(\frac{1}{10}\right) + \frac{19}{20}\ln\!\left(\frac{19}{10}\right) \approx 0.4946 < \ln 2 \approx 0.6931.$$
   Even if we let $K_0 / p^2 = p \to \infty$ so $\bar{q} \to 0$, the forward divergence $\mathrm{kl}(\bar{q} \,\|\, 1/2)$ saturates at $\ln 2$ and can **never** produce a $\log(K_0 / p^2)$ factor. By contrast, the **reverse** divergence $\mathrm{kl}(1/2 \,\|\, \bar{q}) \ge \frac{1}{2}\log(1/\bar{q}) - \log 2$ grows unboundedly as $\frac{1}{2}\log(K_0 / p^2)$.
2. **Stopping at $\tau$ (including $y_\tau$) rather than $\tau - 1$, or forgetting to truncate the reverse KL at all:** Because $\mathbb{P}_i$ concentrates pulls on the true target $v^{(i)}$, the unstopped reverse divergence $\mathrm{KL}(\mathbb{P}_i \,\|\, \mathbb{P}_0)$ can scale as $\Delta^2 T$ rather than $\Delta^2 B = \frac{8 \Delta^2 T}{p^2}$, losing the crucial $1/p^2$ factor! Truncating at the stopping time $\tau_i = \min(\{t \le T : S_t^{(i)} \ge B\} \cup \{T\})$ restores the $B$-cap, **provided** we stop at prefix length $\tau_i - 1$ before observing $y_{\tau_i}$. Because $x_t$ depends only on $(y_1, \dots, y_{t-1})$, both $x_{\tau_i}$ and the event $\{S_{\tau_i} \ge B\}$ are already determined by $(y_1, \dots, y_{\tau_i - 1})$; including $y_{\tau_i}$ is unnecessary for measurability of $A_i$ and would introduce an extra overshoot term $w(x_{\tau_i}) \le 1$ in the chain rule.

## Questions

1. **Geometry, cardinality, and boundedness:** Verify directly for $X = X_{\mathrm{code}} \cup X_{\mathrm{span}} \subset \mathbb{R}^{50}$ that (a) $|X| = 15{,}675$ and $\operatorname{span}(X) = \mathbb{R}^{50}$, (b) every distinct pair $v_f \neq v_g$ in $V_5$ satisfies $0 \le v_f \cdot v_g \le 2/5$, and (c) every arm $x \in X$ and every target $\theta^{(i_1, i_2)}$ satisfies $|x \cdot \theta^{(i_1, i_2)}| < 1/2$.
2. **Coherence-to-counting bound under $\mathbb{P}_0$:** Fix block $r = 1$, target $i_2 \in \{1, \dots, 125\}$, and any trajectory $y \in \{-1, +1\}^{2500}$. Show deterministically that
   $$S_T^{(1, i)}(y) := \sum_{t=1}^{2500} \bigl(u_1(x_t(y)) \cdot v^{(i)}\bigr)^2 \le N_{1, i}(y) + 400,$$
   and deduce that at most $25/4$ (hence at most $6$) indices $i \in \{1, \dots, 125\}$ can simultaneously satisfy $S_T^{(1, i)}(y) \ge B = 800$. Conclude that $\bar{q} := \frac{1}{125}\sum_{i=1}^{125} \mathbb{P}_0(A_i) \le 1/20$.
3. **Stopped-prefix reverse KL contradiction:** Evaluate the stopped-prefix KL upper bound $\frac{4}{3}\Delta^2 B$ from Lemma 6 and compare it with both the exact reverse divergence $\mathrm{kl}(1/2 \,\|\, 1/20)$ and its Lemma 3(a) lower bound $\frac{1}{2}\ln 20 - \ln 2$. Explain why this forces $\bar{p} := \frac{1}{125}\sum_{i=1}^{125} \mathbb{P}_i(A_i) < 1/2$.
4. **Blockwise and total regret bounds:** Using $\bar{p} < 1/2$ and the coherence gap $1 - 2/p = 3/5$, compute the numerical lower bound on the expected block-1 regret from equation (4) of Theorem B, the total two-block regret bound across $r \in \{1, 2\}$, the Theorem B bound $\frac{3}{100}\, m p \sqrt{T \ln 5}$, and compare with the universal Theorem 1 bound $\frac{1}{400}\sqrt{d \ln(K/d) T}$.
5. **Why $p \ge 5$ (and not $p = 2$ or $p = 3$) is needed:** Check what fails in Lemma 5 and Theorem B if we try to run the exact same quadratic polynomial code construction with $p = 2$ or $p = 3$.

## Worked answers

**1.**
- *(a) Cardinality and span:* Every $x = (v_f, v_g) \in X_{\mathrm{code}}$ satisfies $\|x\|_2^2 = \|v_f\|_2^2 + \|v_g\|_2^2 = 1 + 1 = 2$, whereas every $x = \frac{1}{10} e_k \in X_{\mathrm{span}}$ satisfies $\|x\|_2^2 = \frac{1}{100} \neq 2$. Hence $X_{\mathrm{code}} \cap X_{\mathrm{span}} = \emptyset$. Within $X_{\mathrm{span}}$ the $50$ scaled standard basis vectors are pairwise distinct and immediately span $\mathbb{R}^{50}$. Within $X_{\mathrm{code}}$, part (b) shows that distinct coefficient triples in $\mathbb{F}_5^3$ map to distinct unit vectors in $V_5$ (since $2/5 < 1$), so $|X_{\mathrm{code}}| = 125^2 = 15{,}625$ and $|X| = 15{,}625 + 50 = 15{,}675$.
- *(b) Pairwise coherence:* For $f \neq g$ in $\mathbb{F}_5[x]_{\le 2}$, the polynomial $f - g$ is nonzero of degree at most $2$ over the field $\mathbb{F}_5$, so it has at most $2$ roots in $\mathbb{F}_5$. Thus
  $$0 \le v_f \cdot v_g = \sum_{a \in \mathbb{F}_5} \frac{1}{5}\,\mathbf{1}[f(a) = g(a)] \le \frac{2}{5}.$$
- *(c) Bounded loss means:* Every $x \in X$ has block norm $\|u_r(x)\|_2 \le 1$ (equal to $1$ on $X_{\mathrm{code}}$ and $\le 1/10 < 1$ on $X_{\mathrm{span}}$). By Cauchy–Schwarz in each block,
  $$|x \cdot \theta^{(i_1, i_2)}| \le \Delta\bigl(|u_1(x) \cdot v^{(i_1)}| + |u_2(x) \cdot v^{(i_2)}|\bigr) \le 2\Delta \approx 0.038844 < \frac{1}{2}.$$
  Likewise $|x \cdot \theta^{(0, i_2)}| \le \Delta \approx 0.019422 < \frac{1}{2}$.

**2.** For every $x \in X$ and every $i \in \{1, \dots, 125\}$:
- If $u_1(x) = v^{(i)}$, then $(u_1(x) \cdot v^{(i)})^2 = 1 \le 1 + \frac{4}{25}$.
- If $u_1(x) \neq v^{(i)}$, then either $x \in X_{\mathrm{code}}$ (so $u_1(x) = v^{(j)}$ for some $j \neq i$, hence $|u_1(x) \cdot v^{(i)}| \le 2/5$) or $x \in X_{\mathrm{span}}$ (so $\|u_1(x)\|_2 \le 1/10$, hence $|u_1(x) \cdot v^{(i)}| \le 1/10 < 2/5$). In both cases $(u_1(x) \cdot v^{(i)})^2 \le 4/25$.

Summing over $t = 1, \dots, 2{,}500$ gives deterministically
$$S_T^{(1, i)}(y) \le N_{1, i}(y) + \frac{4}{25} \cdot 2{,}500 = N_{1, i}(y) + 400.$$
Therefore, whenever $y \in A_i = \{S_T^{(1, i)} \ge 800\}$, we must have $N_{1, i}(y) \ge 800 - 400 = 400$. Since the $125$ vectors $v^{(1)}, \dots, v^{(125)}$ are pairwise distinct, at most one index $i$ can match $u_1(x_t(y))$ at each round $t$, so $\sum_{i=1}^{125} N_{1, i}(y) \le 2{,}500$. Hence
$$\sum_{i=1}^{125} \mathbf{1}[y \in A_i] \le \sum_{i=1}^{125} \mathbf{1}[N_{1, i}(y) \ge 400] \le \frac{2{,}500}{400} = \frac{25}{4} = 6.25$$
(and since the left-hand side is an integer, at most $6$ events $A_i$ can occur simultaneously on any trajectory!). Taking $\mathbb{E}_0[\cdot]$ and dividing by $K_0 = 125$ yields
$$\bar{q} = \frac{1}{125}\sum_{i=1}^{125} \mathbb{P}_0(A_i) \le \frac{25 / 4}{125} = \frac{1}{20} = 0.05.$$

**3.** Substituting $\Delta^2 = \frac{3 \ln 5}{12{,}800}$ and $B = 800$ into Lemma 6 gives, for every $i \in \{1, \dots, 125\}$,
$$\mathrm{kl}(p_i \,\|\, q_i) \le \frac{4}{3} \Delta^2 B = \frac{4}{3} \cdot \frac{3 \ln 5}{12{,}800} \cdot 800 = \frac{1}{4}\ln 5 \approx 0.402359.$$
If $\bar{q} = 0$, strict positivity of $\mathbb{P}_0$ forces every $A_i = \emptyset$, so $\bar{p} = 0 < 1/2$. Otherwise $\bar{q} \in (0, 1/20]$. Suppose for contradiction that $\bar{p} \ge 1/2$. By joint convexity of $\mathrm{kl}$ (Lemma 2(c)) and Lemma 3(a),
$$\frac{1}{4}\ln 5 \ge \frac{1}{125}\sum_{i=1}^{125}\mathrm{kl}(p_i \,\|\, q_i) \ge \mathrm{kl}(\bar{p} \,\|\, \bar{q}) \ge \bar{p}\ln\!\left(\frac{1}{\bar{q}}\right) - \ln 2 \ge \frac{1}{2}\ln 20 - \ln 2 = \frac{1}{2}\ln 5 \approx 0.804719,$$
contradicting $\frac{1}{2}\ln 5 > \frac{1}{4}\ln 5$ (for reference, the exact binary KL at $(\bar{p}, \bar{q}) = (1/2, 1/20)$ is even larger: $\mathrm{kl}(1/2 \,\|\, 1/20) = \frac{1}{2}\ln 10 + \frac{1}{2}\ln(10/19) \approx 0.830366$). Thus necessarily $\bar{p} < 1/2$.

**4.** On the complement event $A_i^c = \{S_T^{(1, i)} < 800\}$, every pull matching $v^{(i)}$ in block 1 contributes $1$ to $S_T^{(1, i)}$, so $N_{1, i}(y) \le S_T^{(1, i)}(y) < 800$. Every remaining pull incurs block-1 loss gap at least $\Delta(1 - 2/5) = \frac{3}{5}\Delta$, giving pointwise regret on $A_i^c$ strictly larger than
$$\frac{3}{5}\Delta \cdot (2{,}500 - 800) = \frac{3}{5}\Delta \cdot 1{,}700 = 1{,}020\,\Delta = \frac{51}{125}\Delta T.$$
Averaging over $i \in \{1, \dots, 125\}$ with $1 - \bar{p} > 1/2$ gives expected block-1 regret strictly larger than
$$\frac{1}{2} \cdot \frac{51}{125}\Delta T = \frac{51}{250}\Delta T = 510\,\Delta \approx 9.9052.$$
By symmetry across the two blocks ($r \in \{1, 2\}$) and Yao's reduction (Lemma 1), the minimax regret satisfies
$$\inf_\pi \sup_{\mathrm{env}} R_{2500}(\pi, \mathrm{env}) > \frac{51}{250} \cdot 2 \cdot \Delta \cdot 2{,}500 \approx 19.8104 > \frac{3}{100} \cdot 2 \cdot 5 \cdot \sqrt{2{,}500 \ln 5} \approx 19.0295.$$
Meanwhile, $\ln(K/d) = \ln(15{,}675 / 50) = \ln(313.5) \approx 5.7478$, so the universal Theorem 1 bound is
$$\frac{1}{400}\sqrt{d \ln(K/d) T} = \frac{1}{400}\sqrt{50 \cdot 5.7478 \cdot 2{,}500} \approx 2.1191,$$
comfortably below the explicit Theorem B bound $19.0295$.

**5.** Two distinct failures occur for primes $p < 5$:
- *At $p = 2$:* The coherence bound $2/p = 1$ equals $\|v_f\|_2^2 = 1$, so distinct quadratic polynomials over $\mathbb{F}_2$ can agree everywhere (e.g., $x^2$ and $x$ take the exact same values on $\{0, 1\} = \mathbb{F}_2$!), destroying both injectivity ($|V_2| < 2^3$) and the suboptimality gap $1 - 2/p = 0$.
- *At $p = 3$:* Although $2/3 < 1$ preserves injectivity ($|V_3| = 27$), the stopping threshold $B = 8T/p^2 = \frac{8}{9} T$ leaves only $1 - \frac{8}{p^2} = \frac{1}{9}$ of the horizon on $A_i^c$ (giving a much weaker constant $\frac{1}{3}\cdot\frac{1}{9} = \frac{1}{27}$ instead of $\frac{51}{125}$). Requiring $p \ge 5$ simultaneously guarantees $2/p \le 2/5$, $8/p^2 \le 8/25$, and the clean factor $(1 - 2/p)(1 - 8/p^2) \ge \frac{51}{125}$, as well as $\log p_M > 2\log 2$ (from $p_M \ge 5 > 4$) in Subcase 4b of Theorem 1.
