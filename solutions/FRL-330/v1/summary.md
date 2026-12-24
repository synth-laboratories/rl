# How does minimax regret depend on the number of structured arms?

**Yes.** With the explicit universal constant $c = 1/400$, for every integer dimension $d \ge 2$ and every integer cardinality $K$ satisfying $d \le K \le 2^d$, there exists a fixed action set $X = X(d, K) \subset \mathbb{R}^d$ (independent of the time horizon $T$) consisting of $K$ distinct vectors spanning $\mathbb{R}^d$ such that for every horizon $T \ge d^2$,
$$\inf_{\pi} \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \;\ge\; \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}} \cdot \sqrt{T}.$$
Consequently, letting $\mathcal{R}(d, K, T)$ denote the supremum over all full-rank $K$-element subsets $X \subset \mathbb{R}^d$ of the minimax regret over randomized policies $\pi$ and bounded adaptive loss environments,
$$\liminf_{T \to \infty} \frac{\mathcal{R}(d, K, T)}{\sqrt{T}} \;\ge\; \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}}$$
holds for all integers $d \ge 2$ and $d \le K \le 2^d$. Combined with the matching asymptotic upper bound $O\bigl(\sqrt{d T \max\{1, \log(K/d)\}} + \lambda_0 T^{(1-\beta)/2}\bigr)$ of Shinji Ito (NeurIPS 2024, Corollary 1) for a single fixed context, this pins down the sharp large-horizon minimax rate at
$$\lim_{T \to \infty} \text{scale of } \frac{\mathcal{R}(d, K, T)}{\sqrt{T}} \;=\; \Theta\!\left(\sqrt{d \max\{1, \log(K/d)\}}\right)$$
across the entire cardinality spectrum from the simplex ($K = d$, rate $\Theta(\sqrt{d})$) through polynomial action sets ($K = d^\alpha$, rate $\Theta(\sqrt{d \log d})$) all the way to the binary hypercube ($K = 2^d$, rate $\Theta(d)$).

## Why the sharp $\sqrt{d \max\{1, \log(K/d)\}}$ rate holds

Prior lower bounds settled only the two endpoints: $K = d$ (multi-armed bandits on the standard basis, $\Omega(\sqrt{dT})$) and $K = 2^d$ (Dani, Hayes, and Kakade, NeurIPS 2007, Theorem 4.3, on the binary hypercube, $\Omega(d\sqrt{T})$). Ito's contextual lower bound (NeurIPS 2024, Theorem 4 and Corollary 2) requires $S$ independently presented contexts in the range $K \le 2^d \le K S$, which at $S = 1$ collapses to $K = 2^d$. Bridging the entire intermediate regime $d < K < 2^d$ with a **single fixed** action set requires overcoming two obstacles: geometric interference between more than $d$ arms in $\mathbb{R}^d$, and the asymmetry of KL divergence when only one arm out of $K_0 \gg p^2$ is optimal.

The proof resolves both obstacles using **stationary oblivious Rademacher environments** (fixed loss vector $\theta_t \equiv \theta$ with $\max_{x \in X}|x \cdot \theta| \le 1/2$ and conditionally independent $\{-1, +1\}$ feedback of mean $x_t \cdot \theta$) via four clean ingredients:

1. **Simplex Base Construction (Theorem A):** For small dimensions ($2 \le d < 36$) or linear cardinalities ($d \le K < 3 d$), padding the standard basis $\{e_1, \dots, e_d\}$ with $K - d$ distinct convex combinations of $e_1$ and $e_2$ yields $\inf_\pi \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \ge \frac{\sqrt{6}}{32}\sqrt{dT}$ for all $T \ge d^2$, already exceeding $\frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}}\sqrt{T}$ across both regimes.
2. **Deterministic Quadratic Polynomial Codes and Product Embeddings (Lemma 5 & Theorem B):** For every prime $p \ge 5$, the indicator vectors of graphs of quadratic polynomials $f(a) = c_0 + c_1 a + c_2 a^2$ over the finite field $\mathbb{F}_p$, scaled by $1/\sqrt{p}$, form an explicit set $V_p \subset \mathbb{R}^{p^2}$ of $p^3$ unit vectors whose distinct pairs satisfy $0 \le v_f \cdot v_g \le 2/p$ (since two distinct quadratics agree at most twice). Choosing $m \ge 1$ disjoint blocks of dimension $p^2$ ($m p^2 \le d$) and a subcode $X_0 \subseteq V_p$ of size $K_0 \in (p^2, p^3]$ with $K_0^m + d \le K$, we form $X = X_{\mathrm{code}} \cup X_{\mathrm{span}} \cup X_{\mathrm{pad}}$, where $X_{\mathrm{code}} \cong X_0^m$ has $\ell_2$-norm $\sqrt{m} \ge 1$, $X_{\mathrm{span}} = \{\frac{1}{2p} e_k\}_{k=1}^d$ guarantees full rank $\operatorname{span}(X) = \mathbb{R}^d$, and $X_{\mathrm{pad}}$ supplies the remaining $K - K_0^m - d$ strictly shorter vectors.
3. **Stopped-Prefix Reverse-KL Inequality (Lemma 6):** In a single block $r \in \{1, \dots, m\}$, low coherence ensures deterministically that the cumulative squared projection onto target $v^{(i)}$ obeys $S_T^{(r,i)} \le N_{r,i} + \frac{4T}{p^2}$, where $N_{r,i}$ counts pulls matching $v^{(i)}$ in block $r$. At threshold $B := 8T/p^2$, the high-signal event $A_i = \{S_T^{(r,i)} \ge B\}$ forces $N_{r,i} \ge 4T/p^2$; since $\sum_{i=1}^{K_0} N_{r,i} \le T$, at most $p^2/4$ targets can trigger $A_i$ on any trajectory, giving average null probability $\bar{q} \le p^2/(4 K_0)$. Stopping the observation stream at $\tau_i - 1$—**before** observing $y_{\tau_i}$—bounds the **reverse** KL divergence without overshoot: $\mathrm{kl}(\mathbb{P}_i(A_i) \,\|\, \mathbb{P}_0(A_i)) \le \frac{4}{3}\Delta^2 B = \frac{32}{3}\Delta^2 T / p^2$. Joint convexity of binary KL amplifies this reverse divergence logarithmically in $K_0 / p^2$, forcing average detection probability $\bar{p} < 1/2$ at $\Delta = \sqrt{\frac{3}{128}\frac{p^2 \log(K_0/p^2)}{T}}$. Summing across all $m$ blocks via Yao's reduction (Lemma 1) yields minimax regret strictly exceeding $\frac{3}{100}\, m p \sqrt{T \log(K_0 / p^2)}$.
4. **Bertrand Prime Bracketing (Lemma 7 & Theorem 1):** For $d \ge 36$ and $3 d \le K \le 2^d$, Bertrand's postulate supplies for every $m \in \{1, \dots, \lfloor d/36 \rfloor\}$ a prime $p_m \ge 5$ satisfying $\frac{1}{2}\sqrt{d/m} < p_m \le \sqrt{d/m}$ (so $d/4 < m p_m^2 \le d$). Selecting either a single block with $K_0 = K - d$ (when $K < d + p_1^3$) or the maximal block count $m^*$ with $p_{m^*}^{3 m^*} \le K - d$ guarantees $m^2 p^2 \log(K_0 / p^2) \ge \frac{1}{144} d \log(K/d)$ throughout $[3 d, 2^d]$, combining with $\frac{3}{100} \cdot \frac{1}{12} = \frac{1}{400}$ to yield Theorem 1.

## Quantitative interpolation at $d = 144$

Fixing $d = 144$ (so $M = \lfloor 144/36 \rfloor = 4$, with smallest Bertrand primes $p_1 = 7$, $p_2 = p_3 = p_4 = 5$ and thresholds $N_1 = 7^3 = 343$, $N_2 = 125^2 = 15{,}625$, $N_3 = 125^3 = 1{,}953{,}125$, $N_4 = 125^4 = 244{,}140{,}625$), the four proof regimes interpolate seamlessly from $K = d$ to $K = 2^d$:

| Cardinality $K$ | Active regime | Parameters $(m, p, K_0)$ | $\sqrt{d \log_+(K/d)}$ | Theorem A/B $\sqrt{T}$-coeff | Certified bound ($c = 1/400$) |
| --- | --- | --- | --- | --- | --- |
| $144$ ($= d$) | Case 2 (Theorem A) | Simplex | $12.000$ | $0.9186$ | $0.0300$ |
| $288$ ($= 2d$) | Case 2 (Theorem A) | Simplex | $12.000$ | $0.9186$ | $0.0300$ |
| $450$ | Case 3 (Theorem B) | $(1, 7, 306)$ | $12.809$ | $0.2842$ | $0.0320$ |
| $500$ | Case 4a (Theorem B) | $(1, 7, 343)$ | $13.388$ | $0.2929$ | $0.0335$ |
| $20{,}736$ ($= d^2$) | Case 4a (Theorem B) | $(2, 5, 125)$ | $26.752$ | $0.3806$ | $0.0669$ |
| $10^7$ | Case 4a (Theorem B) | $(3, 5, 125)$ | $40.067$ | $0.5709$ | $0.1002$ |
| $10^{12}$ | Case 4b (Theorem B) | $(4, 5, 125)$ | $57.125$ | $0.7612$ | $0.1428$ |
| $2^{144}$ ($\approx 2.23 \times 10^{43}$) | Case 4b (Theorem B) | $(4, 5, 125)$ | $116.865$ | $0.7612$ | $0.2922$ |

The entire proof—including the adaptive Markov-kernel bandit model, Kuhn/Yao reduction for unified seed-and-behavioral policies, Exp3 coboundedness upper bound, all information-theoretic and stopped-prefix KL lemmas, quadratic polynomial codes, product-code Assouad bound, a self-contained Erdős proof of Bertrand's postulate, and both `ℝ`-valued and `EReal`-valued $\liminf_{T\to\infty}$ theorems—is machine-checked in standalone Lean 4.24.0 (`Solution.lean`, `255,871` bytes, 7 certified targets, standard axioms only).

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
