# Sharp Three-Regime Minimax Risk for Offline Forward-KL Contextual Bandits

**Rate: $\mathcal{R}_n(S, A, \eta, C) = \widetilde{\Theta}\!\left(\min\!\left\{1,\; \sqrt{\frac{C S A}{n}},\; \frac{\eta S A C^2}{n}\right\}\right)$ uniformly for all integers $S \ge 1, A \ge 3, n \ge 1$ and reals $\eta \ge 4, C \ge 4$.** In particular, offline forward-KL learning leaves the fast $1/n$ regime at **exactly** $n \asymp \eta^2 C^3 S A$, enters the slow $1/\sqrt{n}$ regime across $C S A \lesssim n \lesssim \eta^2 C^3 S A$, and saturates at constant order $\widetilde{\Theta}(1)$ for $1 \le n \lesssim C S A$.

This resolves [FRL-500 v1](statement.md), completing the characterization of the small and intermediate sample-size region $1 \le n < \eta^2 S \lfloor (A - 1)/2 \rfloor C^3$ left open by Zhao, Ji, Zhao, and Gu (May/Nov 2026) and Erol and Guo (Dec 2026). Both the simultaneous log-free upper bound (Theorem 1) and the uniform global-simplex lower bound (Theorem 2) are machine-checked end-to-end in [Lean 4.24.0](Solution.lean) ([scope audit](review/scope.md)). The [literature audit](review/literature.md) documents the exact relation to prior forward-KL and reverse-KL bounds.

---

## 1. Model and Main Theorem

Let $S \ge 1$, $A \ge 3$, and $n \ge 1$ be integers, and let $\eta \ge 4$ and $C \ge 4$ be real numbers. An instance $I = (\rho, b, P_R)$ consists of a full-support context distribution $\rho \in \Delta_{>0}([S])$, a full-support logging and reference policy $b = \{b(\cdot \mid s)\}_{s=1}^S$ with $b(\cdot \mid s) \in \Delta_{>0}([A])$, and conditional Borel probability laws $P_R(\cdot \mid s, a)$ supported on $[0, 1]$ with means $r(s, a) := \mathbb{E}_{R \sim P_R(\cdot \mid s, a)}[R] \in [0, 1]$. The offline dataset $D = ((s_1, a_1, R_1), \dots, (s_n, a_n, R_n))$ consists of $n$ i.i.d. draws with $s_i \sim \rho$, $a_i \mid s_i \sim b(\cdot \mid s_i)$, and $R_i \mid (s_i, a_i) \sim P_R(\cdot \mid s_i, a_i)$.

For any stochastic policy $\pi = \{\pi(\cdot \mid s)\}_{s=1}^S$ with $\pi(\cdot \mid s) \in \Delta([A])$, define the forward-KL regularized objective
$$
J_I(\pi) := \sum_{s=1}^S \rho(s)\left[\sum_{a=1}^A \pi(a \mid s)\, r(s, a) - \frac{1}{\eta}\,\mathrm{KL}\big(b(\cdot \mid s) \,\|\, \pi(\cdot \mid s)\big)\right],
$$
using natural logarithms, with $J_I(\pi) = -\infty$ whenever $\pi(a \mid s) = 0$ for some $(s, a)$. Let $\pi^*_I := \arg\max_\pi J_I(\pi)$ be the unique maximizer of $J_I$, and let $\mathcal{I}(S, A, \eta, C)$ be the class of all instances satisfying single-optimal-policy concentrability
$$
C^*_I := \max_{s \in [S],\, a \in [A]} \frac{\pi^*_I(a \mid s)}{b(a \mid s)} \le C.
$$
The minimax expected excess risk over all measurable randomized policy estimators $\hat\pi = \hat\pi(b, D, U)$ (knowing $b, \eta, C$ and the log $D$, with independent randomness $U$, and with no coverage restriction on $\hat\pi$) is
$$
\mathcal{R}_n(S, A, \eta, C) := \inf_{\hat\pi} \sup_{I \in \mathcal{I}(S, A, \eta, C)} \mathbb{E}_I\!\left[ J_I(\pi^*_I) - J_I(\hat\pi) \right].
$$
Define the three-regime benchmark
$$
M(n, S, A, \eta, C) := \min\!\left\{1,\; \sqrt{\frac{C S A}{n}},\; \frac{\eta S A C^2}{n}\right\}.
$$

**Main Theorem (Sharp Minimax Risk Across All Sample Sizes).**
For all integers $S \ge 1$, $A \ge 3$, $n \ge 1$ and all reals $\eta \ge 4$, $C \ge 4$, letting $m := \lfloor (A - 1)/2 \rfloor \ge 1$ and $L_m := \log(8 m)$, we have $L_m < \log(e n S A \eta C)$ and
$$
\frac{1}{2{,}211{,}840\,\big(\log(e n S A \eta C)\big)^2}\, M
\;\le\;
\frac{1}{2{,}211{,}840\, L_m^2}\, M
\;\le\;
\mathcal{R}_n(S, A, \eta, C)
\;\le\;
\min\!\left\{1,\; \sqrt{\frac{C S A}{2(n + 1)}},\; \frac{\eta S A C^2}{8(n + 1)}\right\}
\;\le\;
M.
$$

Because $\eta \ge 4$ and $C \ge 4$ imply $\eta^2 C^2 \ge 256 > 1$, the two crossover points are strictly ordered ($C S A < \eta^2 C^3 S A$) everywhere in the domain, partitioning all positive sample sizes into exactly three regimes: saturation ($1 \le n \le C S A$, rate $\widetilde{\Theta}(1)$), slow rate ($C S A \le n \le \eta^2 C^3 S A$, rate $\widetilde{\Theta}(\sqrt{C S A / n})$), and fast rate ($n \ge \eta^2 C^3 S A$, rate $\widetilde{\Theta}(\eta S A C^2 / n)$).

---

## 2. Exact Structure of Forward-KL Optimization

Define the scalar Bregman generator $\phi : (0, \infty) \to [0, \infty)$ by
$$
\phi(x) := x - 1 - \log x.
$$
By $\log x \le x - 1$ (with equality iff $x = 1$), $\phi(x) \ge 0$ for all $x > 0$ with $\phi(x) = 0 \iff x = 1$.

**Lemma 1 (Optimal policy, exact Bregman excess risk, and strong duality).**
Fix $A \ge 1$, a full-support distribution $b \in \Delta_{>0}([A])$, a reward vector $r \in \mathbb{R}^A$, and $\eta > 0$. Set $J_{b, r}(\pi) := \sum_{a=1}^A \pi_a r_a - \eta^{-1} \mathrm{KL}(b \| \pi)$ for $\pi \in \Delta_{>0}([A])$.

1. *Unique water-filling maximizer:* There exists a unique $\lambda^* > \max_a r_a$ solving $\sum_{a=1}^A \frac{b_a}{\eta(\lambda^* - r_a)} = 1$, and the unique maximizer of $J_{b, r}$ over $\Delta([A])$ is $\pi^*_a = \frac{b_a}{\eta(\lambda^* - r_a)}$ ($a \in [A]$).
2. *Exact Bregman excess-risk identity:* For every $\pi \in \Delta_{>0}([A])$,
   $$
   J_{b, r}(\pi^*) - J_{b, r}(\pi) = \frac{1}{\eta} \sum_{a=1}^A b_a \, \phi\!\left(\frac{\pi_a}{\pi^*_a}\right).
   $$
3. *Strong duality:* Letting $V_b(r) := \max_{\pi \in \Delta_{>0}([A])} J_{b, r}(\pi)$ and $F_b(\lambda; r) := \lambda - \frac{1}{\eta} - \frac{1}{\eta} \sum_{a=1}^A b_a \log\!\big(\eta(\lambda - r_a)\big)$ for $\lambda > \max_a r_a$, we have
   $$
   V_b(r) = \min_{\lambda > \max_a r_a} F_b(\lambda; r) = F_b(\lambda^*; r).
   $$

*Proof.*
For (1), $g(\lambda) := \sum_{a=1}^A \frac{b_a}{\eta(\lambda - r_a)}$ is continuous and strictly decreasing on $(\max_a r_a, \infty)$ with $\lim_{\lambda \downarrow \max_a r_a} g(\lambda) = +\infty$ (as $b_a > 0$) and $\lim_{\lambda \to \infty} g(\lambda) = 0$, giving a unique $\lambda^*$ with $g(\lambda^*) = 1$ and $\pi^* \in \Delta_{>0}([A])$.

For (2), substitute $r_a = \lambda^* - \frac{b_a}{\eta \pi^*_a}$ into $J_{b, r}(\pi^*) - J_{b, r}(\pi)$ and use $\sum_a (\pi^*_a - \pi_a)\lambda^* = 0$:
$$
J_{b, r}(\pi^*) - J_{b, r}(\pi)
= \sum_{a=1}^A (\pi^*_a - \pi_a)\!\left(-\frac{b_a}{\eta \pi^*_a}\right) - \frac{1}{\eta} \sum_{a=1}^A b_a \log\frac{\pi_a}{\pi^*_a}
= \frac{1}{\eta} \sum_{a=1}^A b_a \, \phi\!\left(\frac{\pi_a}{\pi^*_a}\right).
$$
Since $\phi(x) \ge 0$ with equality iff $x = 1$, $\pi^*$ uniquely maximizes $J_{b, r}$ (boundary policies with any $\pi_a = 0$ have objective $-\infty$).

For (3), for any $\pi \in \Delta_{>0}([A])$ and $\lambda > \max_a r_a$, set $y_a := \frac{\pi_a \eta(\lambda - r_a)}{b_a} > 0$. Expanding $\frac{1}{\eta}\sum_a b_a \phi(y_a) \ge 0$ gives
$$
0 \le \frac{1}{\eta}\sum_{a=1}^A b_a (y_a - 1 - \log y_a)
= \sum_{a=1}^A \pi_a(\lambda - r_a) - \frac{1}{\eta} - \frac{1}{\eta}\sum_{a=1}^A b_a \log\!\big(\eta(\lambda - r_a)\big) + \frac{1}{\eta}\sum_{a=1}^A b_a \log\frac{b_a}{\pi_a}
= F_b(\lambda; r) - J_{b, r}(\pi).
$$
Hence $V_b(r) \le F_b(\lambda; r)$ for all $\lambda > \max_a r_a$, and at $(\pi^*, \lambda^*)$ we have $y_a \equiv 1$, yielding $V_b(r) = F_b(\lambda^*; r)$. $\blacksquare$

---

## 3. Log-Free Simultaneous Upper Bound Across All $n \ge 1$

**Theorem 1 (Simultaneous fast/slow/bounded upper bound).**
For all $S \ge 1$, $A \ge 3$, $n \ge 1$, $\eta \ge 4$, and $C \ge 4$,
$$
\mathcal{R}_n(S, A, \eta, C) \le \min\!\left\{1,\; \sqrt{\frac{C S A}{2(n + 1)}},\; \frac{\eta S A C^2}{8(n + 1)}\right\}.
$$

*Proof.*
We define an explicit deterministic measurable estimator $\hat\pi$ using only $(b, \eta, C, S, A, n, D)$.

**Case A ($n + 1 \le \frac{1}{2} C S A$).** Output $\hat\pi := b$. Because $\mathrm{KL}(b \| b) = 0$, $\mathrm{KL}(b(\cdot \mid s) \| \pi^*_I(\cdot \mid s)) \ge 0$, and $r(s, a) \in [0, 1]$, we have $J_I(\pi^*_I) - J_I(b) \le 1$ for every $I$. Since $n + 1 \le \frac{1}{2} C S A$ and $\eta C \ge 16$, both $\sqrt{\frac{CSA}{2(n+1)}} \ge 1$ and $\frac{\eta SAC^2}{8(n+1)} = \frac{\eta C}{4}\cdot\frac{CSA}{2(n+1)} \ge 4 > 1$, so the right-hand side equals $1$.

**Case B ($n + 1 > \frac{1}{2} C S A$).** For each $(s, a)$, let $N(s, a) := \sum_{i=1}^n \mathbf{1}\{s_i = s, a_i = a\}$ and define the Laplace-smoothed mean reward
$$
\hat{r}(s, a) := \frac{\frac{1}{2} + \sum_{i : (s_i, a_i) = (s, a)} R_i}{N(s, a) + 1} \in (0, 1).
$$
For each context $s$, define the coverage-capped water-filling policy
$$
\hat\pi(a \mid s) := \frac{b(a \mid s)}{\max\!\big\{C^{-1},\; \eta(\hat\lambda_s - \hat{r}(s, a))\big\}},
$$
where $\hat\lambda_s \in \mathbb{R}$ is the unique root of $H_s(\lambda) := \sum_{a=1}^A \frac{b(a \mid s)}{\max\{C^{-1}, \eta(\lambda - \hat{r}(s, a))\}} = 1$. Since $H_s(\lambda) = C > 1$ for $\lambda \le \min_a \hat{r}(s, a) + (\eta C)^{-1}$, $H_s$ is strictly decreasing wherever $H_s(\lambda) < C$, and $H_s(\lambda) \to 0$ as $\lambda \to \infty$, the root $\hat\lambda_s$ exists uniquely. Moreover $\hat\lambda_s$ is $1$-Lipschitz in $\hat{r}(s, \cdot)$ (making $\hat\pi$ continuous, hence measurable, in $D$), satisfies $\hat\pi(a \mid s) \in (0, C b(a \mid s)]$, and obeys $\hat\lambda_s \le 1 + \eta^{-1}$ whenever $\hat{r} \le 1$.

Fix $I \in \mathcal{I}(S, A, \eta, C)$ and a context $s$ (suppressing $s$ briefly). Because $\pi^*_a \le C b_a$ for every $a$, checking active ($\eta(\hat\lambda - \hat{r}_a) < C^{-1}$, where $\hat\pi_a = C b_a \ge \pi^*_a$ and $\hat{r}_a + \frac{b_a}{\eta \hat\pi_a} - \hat\lambda \ge 0$) and inactive ($\eta(\hat\lambda - \hat{r}_a) \ge C^{-1}$, where $\hat{r}_a + \frac{b_a}{\eta \hat\pi_a} - \hat\lambda = 0$) coordinates directly yields the KKT variational inequality
$$
\sum_{a=1}^A \left(\hat{r}_a + \frac{b_a}{\eta \hat\pi_a}\right)(\pi^*_a - \hat\pi_a)
= \sum_{a=1}^A \left(\hat{r}_a + \frac{b_a}{\eta \hat\pi_a} - \hat\lambda\right)(\pi^*_a - \hat\pi_a) \le 0.
$$
Combining this with the algebraic identity
$$
\hat{J}(\hat\pi) - \hat{J}(\pi^*) - \frac{1}{\eta}\sum_{a=1}^A b_a\,\phi\!\left(\frac{\pi^*_a}{\hat\pi_a}\right)
= -\sum_{a=1}^A \left(\hat{r}_a + \frac{b_a}{\eta \hat\pi_a}\right)(\pi^*_a - \hat\pi_a) \ge 0
$$
gives $\hat{J}(\hat\pi) - \hat{J}(\pi^*) \ge \frac{1}{\eta}\sum_a b_a \phi(\pi^*_a / \hat\pi_a) \ge 0$. Adding $J(\pi^*) - J(\hat\pi)$ cancels the KL divergence identically:
$$
\big[J(\pi^*) - J(\hat\pi)\big] + \big[\hat{J}(\hat\pi) - \hat{J}(\pi^*)\big] = \sum_{a=1}^A (\pi^*_a - \hat\pi_a)(r_a - \hat{r}_a).
$$

We extract both pointwise rates from this identity:

1. *Fast-rate branch:* For every $x > 0$, $\phi(x) \ge \frac{(x - 1)^2}{2\max(1, x)}$ (on $[1, \infty)$, $\frac{d}{dx}(\phi(x) - \frac{(x-1)^2}{2x}) = \frac{(x-1)^2}{2x^2} \ge 0$; on $(0, 1]$, $\frac{d}{dx}(\phi(x) - \frac{(x-1)^2}{2}) = -\frac{(x-1)^2}{x} \le 0$, both vanishing at $x = 1$). Since $\pi^*_a, \hat\pi_a \le C b_a$, we have $\hat\pi_a \max(\hat\pi_a, \pi^*_a) \le C^2 b_a^2$, hence
   $$
   \hat{J}(\hat\pi) - \hat{J}(\pi^*)
   \ge \frac{1}{2\eta}\sum_{a=1}^A b_a \frac{(\pi^*_a - \hat\pi_a)^2}{\hat\pi_a \max(\hat\pi_a, \pi^*_a)}
   \ge \frac{1}{2\eta C^2}\sum_{a=1}^A \frac{(\pi^*_a - \hat\pi_a)^2}{b_a}.
   $$
   Completing the square ($uv - \frac{v^2}{2c} \le \frac{c}{2} u^2$ with $c = \eta C^2 b_a$) gives
   $$
   J_s(\pi^*_s) - J_s(\hat\pi_s) \le \frac{\eta C^2}{2} \sum_{a=1}^A b_a (r_a - \hat{r}_a)^2.
   $$
2. *Slow-rate branch:* Dropping $\hat{J}(\hat\pi) - \hat{J}(\pi^*) \ge 0$ and noting
   $$
   \sum_{a=1}^A \frac{(\pi^*_a - \hat\pi_a)^2}{b_a}
   \le \sum_{a=1}^A \frac{(\pi^*_a)^2 + (\hat\pi_a)^2}{b_a}
   \le C \sum_{a=1}^A (\pi^*_a + \hat\pi_a) = 2C,
   $$
   weighting by $\rho(s)$, summing over $s$, and applying Cauchy–Schwarz yields
   $$
   J_I(\pi^*_I) - J_I(\hat\pi) \le \sqrt{2C} \sqrt{\sum_{s=1}^S \sum_{a=1}^A \rho(s) b(a \mid s)\big(r(s, a) - \hat{r}(s, a)\big)^2}.
   $$

Finally, we bound the expected weighted MSE for arbitrary $[0, 1]$ conditional reward laws. Conditional on $N(s, a) = k \ge 0$, the variance satisfies $\sigma^2 \le r(1 - r) \le \frac{1}{4}$ and $(\frac{1}{2} - r)^2 \le \frac{1}{4}$, so
$$
\mathbb{E}\!\left[(\hat{r}(s, a) - r(s, a))^2 \,\middle|\, N(s, a) = k\right]
= \frac{(\frac{1}{2} - r)^2 + k \sigma^2}{(k + 1)^2}
\le \frac{\frac{1}{4} + \frac{k}{4}}{(k + 1)^2}
= \frac{1}{4(k + 1)}
$$
uniformly for all $k \ge 0$. Since $N(s, a) \sim \mathrm{Binomial}(n, q)$ with $q = \rho(s) b(a \mid s) > 0$,
$$
\mathbb{E}\!\left[\frac{1}{N(s, a) + 1}\right]
= \frac{1 - (1 - q)^{n + 1}}{(n + 1) q} \le \frac{1}{(n + 1) q}.
$$
Multiplying by $q = \rho(s) b(a \mid s)$ and summing over all $S A$ pairs gives $\mathbb{E}_I[\sum_{s, a} \rho(s) b(a \mid s)(r(s, a) - \hat{r}(s, a))^2] \le \frac{S A}{4(n + 1)}$. Taking expectations of both pointwise bounds (and applying Jensen's inequality $\mathbb{E}[\sqrt{Z}] \le \sqrt{\mathbb{E}[Z]}$) yields
$$
\mathbb{E}_I\!\left[J_I(\pi^*_I) - J_I(\hat\pi)\right]
\le \min\!\left\{\sqrt{\frac{C S A}{2(n + 1)}},\; \frac{\eta S A C^2}{8(n + 1)}\right\}.
$$
In Case B ($n + 1 > \frac{1}{2} C S A$), $\sqrt{\frac{CSA}{2(n+1)}} < 1$, completing the proof. $\blacksquare$

---

## 4. Uniform Global-Simplex Lower Bound Across All $n \ge 1$

**Theorem 2 (Uniform Bayes-posterior lower bound).**
For all $S \ge 1$, $A \ge 3$, $n \ge 1$, $\eta \ge 4$, and $C \ge 4$, let $m := \lfloor (A - 1)/2 \rfloor \ge 1$ and $L_m := \log(8 m)$. Then $L_m < \log(e n S A \eta C)$ and
$$
\mathcal{R}_n(S, A, \eta, C) \ge \frac{1}{2{,}211{,}840\, L_m^2}\, M(n, S, A, \eta, C).
$$

*Proof.*
Set $d := A - 2m \in \{1, 2\}$. Because $A \ge 3$, we have $m \ge 1$, $4m \ge A$, and $8m \le 4A < e n S A \eta C$, so $2 < \log 8 \le L_m < \log(e n S A \eta C)$.

### Step 1: Hard instance family with exact coverage $C^* = C$
Define
$$
\bar\mu := \frac{2 n}{C S m}, \qquad
\bar{K} := 3\bar\mu + 3 L_m, \qquad
\Delta := \frac{1}{12\sqrt{\bar{K} L_m}}.
$$
Since $\bar{K} L_m > 3 L_m^2 > 12$, we have $\Delta \in (0, \frac{1}{36}) \subset (0, \frac{1}{4})$. Set
$$
\alpha := \frac{C}{2} + \frac{1}{2(2\eta\Delta + C^{-1})}, \qquad
\beta := \frac{1}{\eta(\frac{1}{2} + \Delta) + C^{-1}}, \qquad
p := \frac{1 - \beta}{\alpha - \beta}.
$$
Since $\eta \ge 4$, $C \ge 4$, and $\Delta > 0$, we have $\frac{C}{2} < \alpha < C$ and $0 < \beta < \frac{1}{2}$, which implies $\frac{1}{2C} < p < \frac{2}{C} \le \frac{1}{2} < 1$ and $p \alpha + (1 - p)\beta = 1$.

Fix $\rho(s) := \frac{1}{S}$ and the context-independent full-support logging policy $b(a \mid s) := \frac{p}{2m}$ for $a \in \{1, \dots, 2m\}$ and $b(a \mid s) := \frac{1 - p}{d}$ for $a \in \{2m + 1, \dots, A\}$. For each sign matrix $\sigma \in \{-1, +1\}^{S \times m}$, define instance $I_\sigma = (\rho, b, P_{R, \sigma})$ with $\mathrm{Bernoulli}(\frac{1}{2} + \sigma_{s, j}\Delta)$ rewards on action $2j - 1$, $\mathrm{Bernoulli}(\frac{1}{2} - \sigma_{s, j}\Delta)$ rewards on action $2j$ ($j \in [m]$), and deterministic $0$ rewards on dummy actions $a > 2m$.

At $\lambda^* := \frac{1}{2} + \Delta + (\eta C)^{-1} > \max_a r_\sigma(s, a)$, the water-filling probabilities $\pi^*_\sigma(a \mid s) = \frac{b(a \mid s)}{\eta(\lambda^* - r_\sigma(s, a))}$ give total good-arm mass $M_+ := \frac{p C}{2}$ (density ratio $C$), total bad-arm mass $M_- := \frac{p}{2(2\eta\Delta + C^{-1})}$ (density ratio $(2\eta\Delta + C^{-1})^{-1} < C$), and total dummy mass $M_0 := (1 - p)\beta$ (density ratio $\beta < \frac{1}{2} < C$). Their sum is $p\alpha + (1 - p)\beta = 1$, so by Lemma 1(1), $\pi^*_\sigma$ is the unique maximizer of $J_{I_\sigma}$ with exact coverage $C^*_{I_\sigma} = C$. Thus $I_\sigma \in \mathcal{I}(S, A, \eta, C)$ for every $\sigma$.

### Step 2: Zero-integrability Bayes reduction on finite data space
For $u \in [-1, 1]^m$, define $r(u) \in \mathbb{R}^A$ by $r(u)_{2j-1} = \frac{1}{2} + \Delta u_j$, $r(u)_{2j} = \frac{1}{2} - \Delta u_j$, and $r(u)_a = 0$ for $a > 2m$, and set $v(t) := V_b(r(t, \dots, t))$. By pair symmetry, $J_{I_\sigma}(\pi^*_\sigma) = v(1)$ for every $\sigma$.

Under the uniform prior $\sigma \sim \mathrm{Unif}(\{-1, +1\}^{S \times m})$, the log $D$ is supported on the finite set $\mathcal{D} := ([S] \times [A] \times \{0, 1\})^n$ with marginal probabilities $P(d) := 2^{-Sm}\sum_\sigma P_\sigma(d)$ and posterior means $\hat\sigma_{s, j}(d) := \mathbb{E}[\sigma_{s, j} \mid D = d] \in [-1, 1]$ (defined when $P(d) > 0$). Let $\hat\pi$ be any measurable randomized estimator with seed $U$. For every $u$ and every $d \in \mathcal{D}$ with $P(d) > 0$:
- If $\pi = \hat\pi(b, d, u)$ has full support, then linearity of $J_{I_\sigma}(\pi)$ in $r_\sigma$ gives
  $$
  \sum_\sigma 2^{-Sm} P_\sigma(d)\big[v(1) - J_{I_\sigma}(\pi)\big]
  = P(d)\!\left[v(1) - \frac{1}{S}\sum_{s=1}^S J_{b, r(\hat\sigma_s(d))}(\pi(\cdot \mid s))\right]
  \ge P(d)\!\left[v(1) - \frac{1}{S}\sum_{s=1}^S V_b\big(r(\hat\sigma_s(d))\big)\right].
  $$
- If $\pi$ assigns zero mass to any action, then at least one $\sigma_0$ has $P_{\sigma_0}(d) > 0$ and incurs excess risk $+\infty$, so the left-hand side equals $+\infty$ and the inequality holds trivially.

Working in $[0, +\infty]$ via Tonelli/finite linearity over $\sigma$ and $d$ (with zero integrability assumptions on $\log(1/\hat\pi)$) yields
$$
\sup_{I \in \mathcal{I}(S, A, \eta, C)} \mathbb{E}_I\!\left[J_I(\pi^*_I) - J_I(\hat\pi)\right]
\ge \frac{1}{S}\sum_{s=1}^S \mathbb{E}_D\!\Big[v(1) - V_b\big(r(\hat\sigma_s(D))\big)\Big].
$$

### Step 3: Dual monotonicity and convexity
For any $u \in [-1, 1]^m$ and $\lambda > \frac{1}{2} + \Delta \max_j |u_j|$, pairing the two arms of each $j \in [m]$ in Lemma 1(3) gives
$$
F_b(\lambda; r(u)) = \lambda - \frac{1}{\eta} - \frac{1 - p}{\eta}\log(\eta\lambda)
- \frac{p}{2 m \eta}\sum_{j=1}^m \log\!\Big(\eta^2\big((\lambda - \tfrac{1}{2})^2 - \Delta^2 u_j^2\big)\Big).
$$
Whenever $|u_j| \le |w_j|$ for all $j$, the dual minimizer $\lambda_w > \frac{1}{2} + \Delta \max_j |w_j|$ of $F_b(\cdot; r(w))$ is feasible for $r(u)$ and satisfies $V_b(r(u)) \le F_b(\lambda_w; r(u)) \le F_b(\lambda_w; r(w)) = V_b(r(w))$. Hence $v(1) - V_b(r(\hat\sigma_s(D))) \ge 0$ pointwise, and whenever $\max_j |\hat\sigma_{s, j}(D)| \le \frac{1}{2}$, we have $V_b(r(\hat\sigma_s(D))) \le v(\frac{1}{2})$. Moreover, $v(t) = \max_\pi J_{b, r(t, \dots, t)}(\pi)$ is a maximum of affine functions of $t$, hence convex on $[0, 1]$, giving $v(1) - v(\frac{1}{2}) \ge \frac{1}{2}(v(1) - v(0))$. Therefore, for every $s \in [S]$,
$$
\mathbb{E}_D\!\Big[v(1) - V_b\big(r(\hat\sigma_s(D))\big)\Big]
\ge \frac{1}{2}\big(v(1) - v(0)\big) \cdot \mathbb{P}_D\!\left(\max_{j \in [m]} |\hat\sigma_{s, j}(D)| \le \frac{1}{2}\right).
$$

### Step 4: Universal lower bound on $v(1) - v(0)$
Let $\pi^{(0)}$ be the unique optimizer of $J_{b, r(0, \dots, 0)}$ with multiplier $\lambda_0 > \frac{1}{2}$. By symmetry, $\pi^{(0)}$ assigns total active mass $M := \frac{p}{\eta(\lambda_0 - 1/2)}$ evenly over the $2m$ active arms and total dummy mass $1 - M = \frac{1 - p}{\eta \lambda_0} < \frac{1}{4 \cdot (1/2)} = \frac{1}{2}$, so $M > \frac{1}{2}$. Because $\pi^{(0)}$ weights both arms of every pair equally, $J_{b, r(1, \dots, 1)}(\pi^{(0)}) = J_{b, r(0, \dots, 0)}(\pi^{(0)}) = v(0)$. Applying Lemma 1(2) at $r(1, \dots, 1)$ and dropping the nonnegative dummy term $\frac{1 - p}{\eta}\phi(\frac{1 - M}{M_0})$ gives
$$
v(1) - v(0) \ge \frac{p}{2\eta}\left[\phi\!\left(\frac{M}{2 M_+}\right) + \phi\!\left(\frac{M}{2 M_-}\right)\right].
$$
Set $R := M_+ / M_- = 1 + 2\eta C \Delta > 1$.
- *Case 1 ($2\eta C \Delta \le 15$):* For $x := M / 2$, $x^* := \frac{2 M_+ M_-}{M_+ + M_-}$, and $z := x / x^* > 0$, algebraic rearrangement yields $\phi(x / M_+) + \phi(x / M_-) = 2\phi(z) + \log(1 + w) \ge \log(1 + w)$ where $w := \frac{(R - 1)^2}{4 R} = \frac{\eta^2 C^2 \Delta^2}{1 + 2\eta C \Delta} \le \frac{225}{64} < 4$. Using $\log(1 + w) \ge \frac{w}{1 + w} \ge \frac{w}{5}$, $1 + 2\eta C \Delta \le 16$, and $p > \frac{1}{2C}$ gives
  $$
  v(1) - v(0) \ge \frac{1}{4\eta C} \cdot \frac{\eta^2 C^2 \Delta^2}{5 \cdot 16} = \frac{1}{320}\,\eta C \Delta^2.
  $$
- *Case 2 ($2\eta C \Delta > 15$):* Keep only the bad-arm term $\frac{p}{2\eta}\phi(x_-)$ where $x_- := \frac{M}{2 M_-} = \frac{M(2\eta\Delta + C^{-1})}{p}$. Since $M > \frac{1}{2}$ and $p < \frac{2}{C}$, we have $x_- > \frac{2\eta C \Delta + 1}{4} > 4$. For every $x \ge 4$, $\log\sqrt{x} \le \sqrt{x} - 1$ implies $\phi(x) \ge (\sqrt{x} - 1)^2 \ge \frac{x}{4}$. Crucially, both $p$ and $\eta$ cancel identically:
  $$
  v(1) - v(0) \ge \frac{p}{2\eta}\cdot\frac{x_-}{4} = \frac{p}{2\eta}\cdot\frac{M(2\eta\Delta + C^{-1})}{4p} > \frac{M\Delta}{4} > \frac{\Delta}{8} > \frac{1}{320}\Delta.
  $$

Combining both cases yields $v(1) - v(0) \ge \frac{1}{320}\min\{\Delta, \eta C \Delta^2\}$ throughout the entire parameter range—including the intermediate window $\frac{1}{\eta C} \ll \Delta \ll \frac{1}{\eta}$.

### Step 5: Exact posterior formula and concentration
Fix $s \in [S]$. For each $j \in [m]$, let $M_{s, j}$ count visits to $(s, \{2j - 1, 2j\})$ and let $Y_{s, j} := \sum_{i : (s_i, a_i) = (s, 2j - 1)} (2 R_i - 1) - \sum_{i : (s_i, a_i) = (s, 2j)} (2 R_i - 1)$. Under the uniform product prior on $\sigma$, the likelihood factorizes across $(s', j')$, yielding the exact posterior mean (on all positive-marginal logs)
$$
\hat\sigma_{s, j}(D) = \tanh\!\left(\frac{1}{2}\log\frac{1 + 2\Delta}{1 - 2\Delta}\cdot Y_{s, j}\right).
$$
Since $|\tanh(x)| \le |x|$ and $\frac{1}{2}\log\frac{1 + 2\Delta}{1 - 2\Delta} \le 3\Delta$ for $\Delta \in (0, 1/4]$, we have $|\hat\sigma_{s, j}(D)| \le 3\Delta |Y_{s, j}|$.

Now bound two bad events per $j \in [m]$ under the joint law of $(\sigma, D)$:
1. $M_{s, j} \sim \mathrm{Binomial}(n, q)$ with $q = \frac{p}{S m}$ and mean $n q \le \bar\mu$. By Chernoff at $t = \log 2$ (using $3\log 2 = \log 8 > 2$),
   $$
   \mathbb{P}(M_{s, j} > \bar{K}) \le e^{\bar\mu - (3\bar\mu + 3 L_m)\log 2} < e^{-L_m} = \frac{1}{8 m}.
   $$
2. Conditional on $(\sigma, (s_i, a_i)_{i=1}^n)$, $Y_{s, j} - 2\sigma_{s, j}\Delta M_{s, j}$ is a sum of $M_{s, j}$ independent mean-zero variables in $[-1 - 2\sigma_{s, j}\Delta,\, 1 - 2\sigma_{s, j}\Delta]$ (width $2$). By Hoeffding's inequality,
   $$
   \mathbb{P}\!\left(|Y_{s, j} - 2\sigma_{s, j}\Delta M_{s, j}| > \sqrt{2 M_{s, j} L_m}\right) \le 2 e^{-L_m} = \frac{1}{4 m}.
   $$

Union-bounding both events over $j \in [m]$ (requiring no independence across $j$) leaves probability at least $1 - \frac{1}{8} - \frac{1}{4} = \frac{5}{8}$ on which every $j \in [m]$ satisfies $|Y_{s, j}| \le 2\Delta\bar{K} + \sqrt{2\bar{K} L_m}$, hence (using $L_m > 2$ and $\sqrt{2} < \frac{3}{2}$)
$$
|\hat\sigma_{s, j}(D)| \le 3\Delta\big(2\Delta\bar{K} + \sqrt{2\bar{K} L_m}\big)
= \frac{1}{24 L_m} + \frac{\sqrt{2}}{4} < \frac{1}{48} + \frac{3}{8} = \frac{19}{48} < \frac{1}{2}.
$$

### Step 6: Algebraic assembly
Using $4m \ge A$ and $L_m > 2$ ($24 L_m < 12 L_m^2$),
$$
\bar{K} L_m = \frac{6 n L_m}{C S m} + 3 L_m^2 \le \frac{24 n L_m}{C S A} + 3 L_m^2 \le 15 L_m^2 \max\!\left\{1,\; \frac{n}{C S A}\right\}.
$$
Because $12\sqrt{15} < 48$, $144 \cdot 15 = 2160$, $\eta C \ge 16$, and $L_m > 2$, both $\Delta = (12\sqrt{\bar{K} L_m})^{-1}$ and $\eta C \Delta^2 = \eta C / (144\bar{K} L_m)$ are bounded below by $\frac{1}{2160 L_m^2} M(n, S, A, \eta, C)$. Combining Steps 2–5 yields
$$
\mathcal{R}_n(S, A, \eta, C)
\ge \frac{1}{2}\cdot\frac{5}{8}\cdot\frac{1}{320}\cdot\frac{1}{2160 L_m^2}\, M(n, S, A, \eta, C)
= \frac{1}{2{,}211{,}840\, L_m^2}\, M(n, S, A, \eta, C). \qquad \blacksquare
$$

---

## 5. Structural Remarks

### Remark 1: Why coordinate-wise Assouad breaks down below $n \asymp \eta^2 C^3 S A$
In the fast-rate regime ($2\eta C \Delta \le 1$), minimizing $\phi(x / M_+) + \phi(x / M_-)$ over *unconstrained* $x > 0$ attains its minimum at the harmonic mean $x^* = \frac{2 M_+ M_-}{M_+ + M_-} \approx M_+ \approx M_-$, giving pair separation $\frac{p}{2\eta}\log(1 + \frac{\eta^2 C^2 \Delta^2}{1 + 2\eta C \Delta}) \asymp \eta C \Delta^2$ per context. Because this matches the true separation, the problem decouples additively across all $S m$ action pairs and standard Assouad recovers the log-free lower bound $\Omega(\eta S A C^2 / n)$ of Erol and Guo (2026) for $n \ge \eta^2 C^3 S m$.

Once $n \ll \eta^2 C^3 S A$ (so $2\eta C \Delta \gg 1$), however, the unconstrained harmonic mean shrinks to $x^* \approx 2 M_- \ll M_+$, dumping almost all active-pair mass onto the reward-$0$ dummy action and collapsing the decoupled pair separation to $\frac{1}{\eta C}\log(1 + \eta C \Delta) \ll \Delta$. Preserving the true $\Omega(\Delta)$ separation requires enforcing the **global simplex constraint** $\sum_a \hat\pi(a \mid s) = 1$, which forces the Bayes-optimal policy $\pi^{(0)}$ to keep active mass $M > \frac{1}{2}$ on the $2m$ active arms and forces $\frac{p}{2\eta}\phi(\frac{M}{2 M_-}) \ge \frac{M\Delta}{4}$ with exact cancellation of $p$ and $\eta$.

### Remark 2: Why the $\mathrm{polylog}(A)$ factor at $n \asymp C A$ is structurally real
The $L_m^{-2} = (\log(8m))^{-2}$ factor in Theorem 2 is not merely an artifact of union-bounding over $m$ pairs. For any instance $I \in \mathcal{I}(1, A, \eta, C)$, the good-action set $G := \{a \in [A] : \pi^*_I(a) \ge \frac{1}{2} b(a)\}$ satisfies $b(G) \ge \frac{1}{2C}$ and $r(a) \ge \lambda^* - \frac{2}{\eta}$ for all $a \in G$. When $S = 1$, $C = 4$, $n = 2 A$, and $A, \eta \to \infty$, a balls-into-bins / birthday-paradox maximum-load effect guarantees that $\Theta(\mathrm{polylog}(A))$ actions in the same $b$-probability bucket are visited $k = \Theta(\frac{\log A}{\log\log A})$ times. A learner that subsamples $\widetilde{O}(C)$ such high-count actions *using counts alone* (before inspecting rewards), picks the LCB winner $\hat{a}$, and outputs $(1 - \frac{1}{\eta})\delta_{\hat{a}} + \frac{1}{\eta} b$ attains excess risk $O(\frac{\log\log A}{\sqrt{\log A}} + \frac{\log\eta}{\eta}) = o(1)$ even at $n = C A / 2$. Consequently, a $\mathrm{polylog}(A)$ gap between the log-free saturation ceiling $1$ and the true minimax risk at $n \asymp C A$ is genuinely unavoidable, matching the $\mathrm{polylog}(e n S A \eta C)$ tolerance of FRL-500 v1. (This remark is prose commentary outside the Lean certificate.)
