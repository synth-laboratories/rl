# Worked Examples, Crossover Predictions, and Exercises — FRL-437 v1

This companion sheet contrasts four minimal single-action Markov chains ($|A| = 1$, so rows index states $X = \{0, \dots, S-1\}$ and $Q = P$) at discount $\gamma = 1/2$ and step-size scale $c = 0.75$:

- **Model A (2-state absorbing):** $0 \to 1 \circlearrowleft$ (Regime 3: boundary, zero backup variance).
- **Model B (3-state deterministic feeder):** $0 \to 1 \to 2 \circlearrowleft$ (Regime 3: boundary, zero backup variance — contrast with the 4-state chain!).
- **Model C (2-state deterministic 2-cycle):** $0 \leftrightarrow 1$ (Regime 2: strictly interior, nonzero backup variance despite deterministic $P$!).
- **Model D (3-state mixed chain):** $0 \to \frac{1}{2}\{0, 1\}$, $1 \to \frac{1}{2}\{1, 2\}$, $2 \to 2$ (Regime 4: mixed boundary and variance, exhibiting the sharp crossover across $b = 0.6$, $b = 2/3$, and $b = 0.8$).

---

## Summary Comparison Table ($\gamma = 1/2$, $c = 0.75$)

| Model | Target $\mu^*$ | $(\mathrm{Z})$ | $(\mathrm{V})$ | Regime & proven rate of $R_k$ | Heuristic $\|B\|_F^2$ | Heuristic $\operatorname{tr}(V)$ |
| --- | --- | --- | --- | --- | --- | --- |
| **A.** $0 \to 1 \circlearrowleft$ | $\begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ | Yes | No | **Regime 3:** $\Theta(k^{-2(1-b)})$ | $4$ | $0$ |
| **B.** $0 \to 1 \to 2 \circlearrowleft$ | $\begin{pmatrix} 0 & 1/2 & 1/2 \\ 0 & 0 & 1 \\ 0 & 0 & 1 \end{pmatrix}$ | Yes | No | **Regime 3:** $\Theta(k^{-2(1-b)})$ | $22/3 \approx 7.333$ | $0$ |
| **C.** $0 \leftrightarrow 1$ | $\begin{pmatrix} 1/3 & 2/3 \\ 2/3 & 1/3 \end{pmatrix}$ | No | Yes | **Regime 2:** $\Theta(k^{-b})$ | $0$ | $\approx 0.06584$ |
| **D.** Mixed 3-state | $\begin{pmatrix} 1/3 & 4/9 & 2/9 \\ 0 & 1/3 & 2/3 \\ 0 & 0 & 1 \end{pmatrix}$ | Yes | Yes | **Regime 4:** $\Theta(k^{-\min(b, 2(1-b))})$ | $\approx 4.9712$ | $\approx 0.15638$ |

### Falsifiable Crossover Prediction on Model D ($\gamma = 1/2$, $c = 0.75$)

At $K = 8{,}000$ synchronous steps from $\phi_0 = 0$ (60 independent Monte Carlo trials vs. heuristic decomposition $\mathrm{pred}_K = \|B\|_F^2 / \Gamma_K^2 + \alpha_K \operatorname{tr}(V)$):

| Step exponent $b$ | Proven rate of $R_k$ | Proven rate of $R_k^{(Z)}$ | Empirical $R_{8000}$ | Heuristic $\mathrm{pred}_{8000}$ | Ratio | Empirical $R_{8000}^{(Z)}$ | Heuristic $\mathrm{pred}_{8000}^{(Z)}$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $b = 0.6$ | $\Theta(k^{-0.6})$ | $\Theta(k^{-0.8})$ | $1.74 \times 10^{-3}$ | $1.65 \times 10^{-3}$ | $1.06$ | $5.11 \times 10^{-4}$ | $4.76 \times 10^{-4}$ |
| $b = 2/3$ | $\Theta(k^{-2/3})$ | $\Theta(k^{-2/3})$ | $3.33 \times 10^{-3}$ | $2.96 \times 10^{-3}$ | $1.12$ | $1.25 \times 10^{-3}$ | $1.14 \times 10^{-3}$ |
| $b = 0.8$ | $\Theta(k^{-0.4})$ | $\Theta(k^{-0.4})$ | $1.66 \times 10^{-2}$ | $1.34 \times 10^{-2}$ | $1.24$ | $6.43 \times 10^{-3}$ | $5.70 \times 10^{-3}$ |

Even at $b = 0.6$ (where variance $k^{-0.6}$ eventually dominates asymptotically), raising $\gamma$ dramatically delays the crossover step $k_{\mathrm{cross}} = ((1-b)^2 \|B\|_F^2 / (c^3 \operatorname{tr}(V)))^5$:

| Discount $\gamma$ (Model D, $c = 0.75, b = 0.6$) | $\|B\|_F^2$ | $\operatorname{tr}(V)$ | Crossover step $k_{\mathrm{cross}}$ |
| --- | --- | --- | --- |
| $\gamma = 0.50$ | $4.97$ | $0.1564$ | $2.55 \times 10^5$ |
| $\gamma = 0.80$ | $35.39$ | $0.1288$ | $1.23 \times 10^{10}$ |
| $\gamma = 0.90$ | $161.41$ | $0.0751$ | $3.61 \times 10^{14}$ |
| $\gamma = 0.95$ | $709.84$ | $0.0301$ | $5.74 \times 10^{19}$ |

---

## Common Mistakes to Avoid

1. **Mistake 1: Assuming deterministic transitions imply zero backup variance ($\neg(\mathrm{V})$).**
   *Counterexample:* Model C ($0 \leftrightarrow 1$) is completely deterministic, yet $\mu^*(\cdot \mid 1) = (2/3, 1/3)$ is non-degenerate. Because CETD draws $Y \sim \mu_k(\cdot \mid X', A')$ rather than taking an expected backup, $Y$ injects $\Theta(1)$ variance at every step, placing Model C in Regime 2 ($\Theta(k^{-b})$). Similarly, a 4-state deterministic chain $0 \to 1 \to 2 \to 3 \circlearrowleft$ falls in **Regime 4** (not Regime 3!), because from state $0$, $X' = 1$ has non-degenerate target $\mu_1^* = (0, 0, 1-\gamma, \gamma)$!
2. **Mistake 2: Assuming a strictly interior row is immune to boundary slowdown.**
   *Counterexample:* In Model D, row $0$ has strictly interior target $\mu_0^* = (1/3, 4/9, 2/9)$ ($Z_0 = \emptyset$), yet $B_0 = (10/27, -2/27, -8/27) \ne 0$ because row $0$ bootstraps from row $1$ ($Z_1 = \{0\}$). When $b > 2/3$, row $0$ inherits an $O(k^{-2(1-b)})$ squared bias from upstream zero entries.
3. **Mistake 3: Assuming larger $b \in (1/2, 1)$ always accelerates convergence.**
   In strictly interior chains (Regime 2), increasing $b$ toward $1$ indeed improves the rate $k^{-b}$ toward $k^{-1}$. Whenever $(\mathrm{Z})$ holds, increasing $b$ shrinks $\Gamma_k \asymp k^{1-b}$ and *worsens* zero-entry decay $k^{-2(1-b)}$. In Regime 4, $b = 0.8$ gives $R_k = \Theta(k^{-0.4})$, strictly worse than $b = 2/3$ ($\Theta(k^{-2/3})$) and even $b = 0.6$ ($\Theta(k^{-0.6})$).
4. **Mistake 4: Treating $\gamma = 1/2$ as a special cancellation case for $\Sigma_r^* = 0$.**
   One might hope $(1-\gamma)e_{X'} + \gamma e_Y = \frac{1}{2}(e_{X'} + e_Y)$ could stay constant when $X' \in \{x_1, x_2\}$ is random by pairing $x_1$ with $Y = x_2$ and $x_2$ with $Y = x_1$. Lemma 1(2) proves this is impossible: $Y = x_1$ a.s. from $x_2$ forces $x_1$ to be absorbing under $\pi$, which forces $Y = x_1$ from $x_1$ as well, contradicting $Y = x_2 \ne x_1$.

---

## Questions

1. **Model A (2-state absorbing, $\gamma = 1/2$):** From symmetric initialization $\phi_0 = 0$, compute the exact deterministic ODE trajectory of $\epsilon(t) := \mu(0 \mid 0) = \mu(0 \mid 1)$ in cumulative time $t = \Gamma_k$, and verify that $R_k \approx 4 / \Gamma_k^2$.
2. **Model B vs. 4-state chain:** Explain why the 3-state deterministic feeder $0 \to 1 \to 2 \circlearrowleft$ lies in Regime 3 ($\neg(\mathrm{V})$), whereas adding a single upstream state ($0 \to 1 \to 2 \to 3 \circlearrowleft$) moves the chain into Regime 4 ($(\mathrm{V})$).
3. **Model C (2-state 2-cycle, $\gamma = 1/2$):** Verify $\mu^*(\cdot \mid 0) = (1/3, 2/3)$ and compute the exact backup variance $\mathrm{Var}_{\mu^*}((1-\gamma)e_{X'}(0) + \gamma e_Y(0) \mid 0)$. Why does $R_k$ decay as $\Theta(k^{-b})$ rather than $\Theta(k^{-2(1-b)})$?
4. **Model D (3-state mixed, $\gamma = 1/2$):** Compute $\mu^*$, verify $D$ and $B = (I - \gamma Q)^{-1} D$ row by row, and explain why row $0$ has $D_0 = (0, 0, 0)$ yet $B_0 = (10/27, -2/27, -8/27) \ne 0$.
5. **Step-size tuning:** On Model D with $c = 0.75$ and $\gamma = 0.9$, an engineer switches from $b = 0.6$ to $b = 0.8$ hoping to reduce stochastic variance. What happens to both $R_k^{(Z)}$ and $R_k$ asymptotically, and what value of $b$ maximizes the asymptotic exponent of $R_k$?

---

## Worked answers
**1.** By symmetry of $\phi_0 = 0$ and $P(1 \mid 0) = P(1 \mid 1) = 1$, both rows share the same logit gap $\Delta(t) := \phi(1) - \phi(0)$ and zero probability $\epsilon(t) = (1 + e^{\Delta(t)})^{-1}$. In the mean-field ODE, $\dot{\phi}(0) = -(1-\gamma)\epsilon$ and $\dot{\phi}(1) = +(1-\gamma)\epsilon$, so $\dot{\Delta} = 2(1-\gamma)\epsilon = \frac{2(1-\gamma)}{1+e^\Delta}$. Since $\dot{\epsilon} = -\epsilon(1-\epsilon)\dot{\Delta} = -2(1-\gamma)\epsilon^2(1-\epsilon) \sim -2(1-\gamma)\epsilon^2$, integrating gives $\epsilon(t) \sim \frac{1}{2(1-\gamma)t} = \frac{1}{t}$ at $\gamma = 1/2$. Each of the two rows contributes $\|\mu_r - \mu_r^*\|_2^2 = \epsilon^2 + (-\epsilon)^2 = 2\epsilon^2 \sim 2/t^2$, so $R_k \approx 4/\Gamma_k^2$, matching $\|B\|_F^2 = 1^2 + (-1)^2 + 1^2 + (-1)^2 = 4$.

**2.** In Model B ($0 \to 1 \to 2 \circlearrowleft$), starting from state $0$ gives $X_1 = 1$ a.s. and $X_t = 2$ a.s. for all $t \ge 2$ (and starting from $1$ or $2$ gives $X_t = 2$ a.s. for all $t \ge 1$). Thus every row satisfies the Lemma 1(2) criterion (`DetOneStepToAbsorbing`), so $\Sigma_r^* = 0$ for all $r$ and $\neg(\mathrm{V})$ holds. In the 4-state chain $0 \to 1 \to 2 \to 3 \circlearrowleft$, starting from state $0$ visits $X_1 = 1$, $X_2 = 2$, and $X_3 = 3$; because $\mu^*(\cdot \mid 1) = (0, 0, 1-\gamma, \gamma)$ places positive mass on both $2$ and $3$, the bootstrapped sample $Y \sim \mu^*(\cdot \mid 1)$ has variance $\gamma^2 \cdot (1-\gamma)\gamma > 0$ at row $0$, so $(\mathrm{V})$ holds alongside $(\mathrm{Z})$ (Regime 4).

**3.** From state $0$, $X_t = 1$ for odd $t$ and $X_t = 0$ for even $t \ge 2$, so $\mu^*(0 \mid 0) = (1-\gamma)\sum_{m=1}^\infty \gamma^{2m-1} = \frac{\gamma}{1+\gamma} = \frac{1}{3}$ and $\mu^*(1 \mid 0) = \frac{1}{1+\gamma} = \frac{2}{3}$. Starting from row $0$, $X' = 1$ a.s., so $(1-\gamma)e_{X'}(0) + \gamma e_Y(0) = \gamma \mathbf{1}_{\{Y = 0\}}$ where $Y \sim \mu^*(\cdot \mid 1) = (2/3, 1/3)$. Hence its variance is $\gamma^2 \cdot \frac{2}{3}\cdot\frac{1}{3} = \frac{1}{4}\cdot\frac{2}{9} = \frac{1}{18} > 0$. Because every entry of $\mu^*$ is strictly positive ($\neg(\mathrm{Z})$), there is no simplex-boundary logit damping, and the positive backup variance puts Model C in Regime 2: $R_k = \Theta(k^{-b})$.

**4.** Solving $(I - \frac{1}{2} P)\mu^* = \frac{1}{2} P$ from the bottom up:
- Row $2$: $\mu_2^* = (0, 0, 1)$, so $Z_2 = \{0, 1\}$, $K_2 = 2$, $D_2 = (1/3, 1/3, -2/3)$.
- Row $1$: $\frac{3}{4}\mu_1^* = \frac{1}{4}(0, 1, 1) + \frac{1}{4}\mu_2^* = (0, 1/4, 1/2) \implies \mu_1^* = (0, 1/3, 2/3)$, so $Z_1 = \{0\}$, $K_1 = 1$, $D_1 = (2/3, -1/3, -1/3)$.
- Row $0$: $\frac{3}{4}\mu_0^* = \frac{1}{4}(1, 1, 0) + \frac{1}{4}\mu_1^* = (1/4, 1/3, 1/6) \implies \mu_0^* = (1/3, 4/9, 2/9)$, so $Z_0 = \emptyset$, $K_0 = 0$, $D_0 = (0, 0, 0)$.

Now solving $(I - \frac{1}{2}P) B = D$ from the bottom up:
- $\frac{1}{2} B_2 = D_2 \implies B_2 = (2/3, 2/3, -4/3)$.
- $\frac{3}{4} B_1 - \frac{1}{4} B_2 = D_1 \implies B_1 = \frac{4}{3}(D_1 + \frac{1}{4} B_2) = \frac{4}{3}(5/6, -1/6, -2/3) = (10/9, -2/9, -8/9)$.
- $\frac{3}{4} B_0 - \frac{1}{4} B_1 = D_0 = 0 \implies B_0 = \frac{1}{3} B_1 = (10/27, -2/27, -8/27)$.

Even though row $0$ has no zero entries ($D_0 = 0$), its target is coupled to row $1$ via $Q(0, 1) = 1/2$, so row $1$'s $O(\Gamma_k^{-1})$ boundary error leaks directly into row $0$ with attenuation factor $\frac{\gamma Q(0,1)}{1 - \gamma Q(0,0)} = \frac{1}{3}$.

**5.** Switching from $b = 0.6$ to $b = 0.8$ **hurts** both errors asymptotically:
- $R_k^{(Z)}$ degrades from $\Theta(k^{-0.8})$ to $\Theta(k^{-0.4})$.
- Total error $R_k$ degrades from $\Theta(k^{-0.6})$ to $\Theta(k^{-0.4})$ (crossing from the variance-dominated side $b < 2/3$ to the boundary-dominated side $b > 2/3$, where total error is strictly slower despite lower variance!).
- The unique optimal exponent maximizing $\min(b, 2(1-b))$ in Regime 4 is **$b = 2/3$**, attaining $R_k = \Theta(k^{-2/3})$ and $R_k^{(Z)} = \Theta(k^{-2/3})$.
